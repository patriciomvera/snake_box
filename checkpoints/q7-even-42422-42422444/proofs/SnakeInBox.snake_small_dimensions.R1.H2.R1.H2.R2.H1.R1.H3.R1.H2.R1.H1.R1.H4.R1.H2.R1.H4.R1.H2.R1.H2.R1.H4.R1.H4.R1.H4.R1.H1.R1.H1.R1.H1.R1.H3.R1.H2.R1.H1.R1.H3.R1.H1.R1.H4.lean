import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s38972 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3482023) (lf 8191327221019652587528) (lf 286725)) (node (lf 11208532131) (lf 8855256896282189807644) (lf 11208532131) (lf 11208532131)) (node (lf 14027366537) (lf 1035940071326974004) (lf 14027366537) (lf 14027366537)) (node (lf 16040911015) (lf 16643981418) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269899) (lf 954857688062918700) (lf 828750302298767380) (lf 1269899)) (node (lf 1417261) (lf 837764092583575592) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 8855392018564662329398) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 1130534358286712852) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 1026922978950807610) (lf 972891874627551254) (lf 1812127763)) (node (lf 105015777091751) (lf 14362001448) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 8265096213702441074752) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 1130512369127571492) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 1035953267681312868) (lf 7969885243834116915238) (lf 18143888236565)) (node (lf 1597507) (lf 8855392013067104190508) (lf 1597507) (lf 1597507)) (node (lf 12913148743045081579550) (lf 9150548947436481200212) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162439) (lf 1130534363252768862) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 3383707) (lf 8781316788803793485836) (lf 1335431)) (node (lf 55528894341157) (lf 864776896402423836) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 1035945568885194804) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545428901930) (lf 1103486371437723656) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 6346382602072256233604) (lf 116553870114827) (lf 8191102047635353419796) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 123151745187880) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 9150593966940080570422) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 138002668584982) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 105560230330379) (lf 6125057710773940551712) (lf 46732801187861)) (node (lf 4228341803) (lf 16643981352) (lf 4228341803) (lf 4228341803)) (node (lf 1108007568621101254) (lf 1116998268757950528) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3522841) (lf 1130534359494672422) (lf 3522841) (lf 3522841))) (node (node (lf 121506572181645) (lf 16644104312) (lf 999917876880851032) (lf 121506572181645)) (node (lf 55530505150531) (lf 8855464070661142249516) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401054597152) (lf 1117009263874359380) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244369) (lf 693629111150755848) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 1026906483658555403) (lf 7305631306099873546252) (lf 4630683653)) (node (lf 56628003282983) (lf 954848890023739420) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388872717) (lf 1080990361923141684) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666798638) (lf 137998104707084) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1433745) (lf 425991) (lf 101165807435798) (lf 1433745)) (node (lf 16174669997) (lf 918839882200645672) (lf 16174669997) (lf 16174669997)) (node (lf 5704933443) (lf 8412580091001303466042) (lf 5704933443) (lf 5704933443)) (node (lf 16712130777) (lf 1130522264061280282) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214780949) (lf 116554273030155) (lf 972878685319921696) (lf 2214780949)) (node (lf 532509) (lf 7527091331768779194412) (lf 532509) (lf 532509)) (node (lf 136903762043093) (lf 9150666030031676768320) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309863) (lf 138002266783818) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 7084324429206577840156) (lf 6375858207) (lf 6375858207)) (node (lf 15369674949) (lf 1026920777309929524) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 131955757547606) (lf 7181475939) (lf 7181475939)) (node (lf 3473755) (lf 6051252706886319079432) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 123151745089547) (lf 7969903243938975268876) (lf 319495)) (node (lf 1333088032240467976) (lf 8486511165991677591580) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707854107422429315212) (lf 7896071254737473241142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194321) (lf 137998641578004) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214731785) (lf 1026920779659116598) (lf 972868784883023894) (lf 2214731785)) (node (lf 3691405331) (lf 112157300195368) (lf 3691405331) (lf 3691405331)) (node (lf 12544182333624451366932) (lf 1008908577555562554) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3252619) (lf 1103496268653133856) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442067) (lf 14362001419) (lf 8191327236412815376420) (lf 50029725442067)) (node (lf 106115691372703) (lf 9150422824656682041388) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 8486511192379956658252) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 1130512371275055172) (lf 3359031) (lf 3359031))) (node (node (lf 106113677910173) (lf 1008892084880834588) (lf 106113677910173) (lf 106113677910173)) (node (lf 14430036163) (lf 12482723892) (lf 14430036163) (lf 14430036163)) (node (lf 195719848542244) (lf 1035951066711900256) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359079) (lf 8191102041038283653128) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 5903624713299868942348) (lf 548875)) (node (lf 11476983971) (lf 7822257242551085383708) (lf 11476983971) (lf 11476983971)) (node (lf 1777873) (lf 963886874261880884) (lf 1777873) (lf 1777873)) (node (lf 16175128805) (lf 1130484879457419272) (lf 16175128805) (lf 16175128805))) (node (node (lf 24740152582149) (lf 94567328989228) (lf 7969714097152671875092) (lf 24740152582149)) (node (lf 11611234469) (lf 1008900880973791272) (lf 11611234469) (lf 11611234469)) (node (lf 14966972615) (lf 8412679167994082541622) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 134701180551190) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 102261695397899) (lf 6051252716781923729434) (lf 12013756563)) (node (lf 1107989974287311026) (lf 1035951066443415592) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 103367511432038939215151174) (lf 8855392024062220468288) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 1130525563267301412) (lf 3162383) (lf 3162383))) (node (node (lf 1946378261) (lf 15301640203) (lf 891817192172601406) (lf 1946378261)) (node (lf 13356277955) (lf 8412679162496524402732) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926440472734) (lf 8412724220483030745172) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293511) (lf 828739306377019400) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 774704906874748956) (lf 936825693675896844) (lf 1597579)) (node (lf 125905692565667) (lf 864776897476165660) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 131948912263220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 1103490769484300296) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046286980775231620) (lf 117653515960331) (lf 972878684514615316) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 136347495333928) (lf 7449600047) (lf 7449600047)) (node (lf 15101206733) (lf 125356540198966) (lf 15101206733) (lf 15101206733)) (node (lf 16712130791) (lf 134706147213334) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 954875280248963148) (lf 7453223284083444187168) (lf 85771907383428)) (node (lf 105015911276699) (lf 918828887084269612) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 1008911876761583680) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 1130512369530224682) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 837755296490520604) (lf 8191327260602071187536) (lf 990878240020267148)) (node (lf 55531042021381) (lf 1080958476085968940) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179345) (lf 1035945568885227606) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424597) (lf 765686706262425608) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 9060122664) (lf 6272631652368769122316) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 963856088204754972) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920055308) (lf 868404) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131957436235982) (lf 1130493675819008012) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695883) (lf 837769590141796359) (lf 1071944679626637334) (lf 1695883)) (node (lf 16174653585) (lf 1008911876090232872) (lf 16174653585) (lf 16174653585)) (node (lf 5839151123) (lf 9150449853951027707962) (lf 5839151123) (lf 5839151123)) (node (lf 1121531563521802424) (lf 1130493677161185312) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972959255) (lf 1080980467862077524) (lf 8191327234213792120864) (lf 5972959255)) (node (lf 11658630516849915559964) (lf 8412535047308448284716) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15101272277) (lf 8412670172889455689804) (lf 15101272277) (lf 15101272277)) (node (lf 3522857) (lf 138003206307928) (lf 3522857) (lf 3522857))) (node (node (lf 12819095707) (lf 8486276978811053899804) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 12214255668) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024067) (lf 15033172058) (lf 6913024067) (lf 6913024067)) (node (lf 3318163) (lf 7231844327605877866504) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 126453166161960) (lf 101165002047508) (lf 1630343)) (node (lf 58827831877675) (lf 123155772080156) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 864791191127326774) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 1103472078591655956) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 100064887128118) (lf 108863999754262) (lf 10805715085)) (node (lf 12550824099) (lf 116554273030184) (lf 12550824099) (lf 12550824099)) (node (lf 121510330785989) (lf 123157785346106) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326211) (lf 1130525562998865952) (lf 3326211) (lf 3326211))) (node (node (lf 85231410240267290920763402) (lf 7114276875) (lf 855785095410728998) (lf 85231410240267290920763402)) (node (lf 864796144299327662) (lf 864785692495446060) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832738461) (lf 125358016593996) (lf 14832738461) (lf 14832738461)) (node (lf 3309885) (lf 1130517868967493702) (lf 3309885) (lf 3309885))) (node (node (lf 123705863938193) (lf 1080949679992504348) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466157489704943750) (lf 105559156588596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676901) (lf 15033253984) (lf 15906676901) (lf 15906676901)) (node (lf 3359083) (lf 891813890416492552) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 828743704692031500) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8412553052910864777244) (lf 15235113123) (lf 15235113123)) (node (lf 972891882010476680) (lf 1035944469373550644) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2040039) (lf 1103469878763061256) (lf 2040039) (lf 2040039))) (node (node (lf 81000834017446539126980612) (lf 11543863340) (lf 7674584206371291693076) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 1080958476085461032) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 117659958689846) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 16443179030) (lf 1728691) (lf 1728691))) (node (node (lf 3556941843) (lf 12483387450) (lf 7674566195271317061658) (lf 3556941843)) (node (lf 136902151184567) (lf 1035953265466703912) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610110881991) (lf 8412679173491640680512) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 134702523793446) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 15436144742) (lf 972886383511928902) (lf 88521223397517)) (node (lf 13624729795) (lf 1080958476085837868) (lf 13624729795) (lf 13624729795)) (node (lf 122609909481630) (lf 123159530176596) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293515) (lf 666607513118081032) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7158066364012550996100) (lf 837755301658050588) (lf 7305604284502109274124) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 8412634117704157593628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 1035951066443415604) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080994217999302828) (lf 1130517864806744072) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 385035) (lf 123154362794036) (lf 8191246162823429537812) (lf 385035)) (node (lf 1958063) (lf 963870381587218472) (lf 1958063) (lf 1958063)) (node (lf 123709085556881) (lf 126456051843126) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 1130494776270176282) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 112159514902604) (lf 7231871362397781671968) (lf 954848892909928580)) (node (lf 1126004372998013082) (lf 1008900880973856812) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120901719) (lf 1026926275271098432) (lf 8120901719) (lf 8120901719)) (node (lf 3326241) (lf 1130525563669954602) (lf 3326241) (lf 3326241))) (node (node (lf 2214846487) (lf 1008892084880736284) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 136350985551916) (lf 13758931139) (lf 13758931139)) (node (lf 123709622460577) (lf 9150593984532266614870) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359063) (lf 891787497707847688) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 105557411561479) (lf 8191093036038052151308) (lf 13221601413)) (node (lf 127005875298467) (lf 963856089278496796) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 7527109351664846848054) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317645164718) (lf 1130507969470382092) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433759) (lf 918834388870463542) (lf 909817289648668694) (lf 1433759)) (node (lf 131953073684624) (lf 1080969471201902632) (lf 131953073684624) (lf 131953073684624)) (node (lf 14295916691) (lf 918836585679126586) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 138001058627616) (lf 2007277) (lf 2007277))) (node (node (lf 5972860937) (lf 14227767307) (lf 909828290805055524) (lf 5972860937)) (node (lf 96111964126363120197550110) (lf 7084387488397454164012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1117015867454570708) (lf 116561923440716) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260715) (lf 138004682702958) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 94568469331996) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 963872580610506804) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 15435874394) (lf 15504023779) (lf 15504023779)) (node (lf 3490145) (lf 7969714090555602108424) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740061023700435124228) (lf 136348770959400) (lf 6125012668180596998164) (lf 9740061023700435124228)) (node (lf 90068884532267570048622602) (lf 1035913683316555804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 8412634131997808754742) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 138001058529300) (lf 679987) (lf 679987))) (node (node (lf 1187977) (lf 1116992772475125814) (lf 122058139484182) (lf 1187977)) (node (lf 3557072917) (lf 116555346772008) (lf 3557072917) (lf 3557072917)) (node (lf 119311307415701) (lf 126456320278586) (lf 119311307415701) (lf 119311307415701)) (node (lf 3514795) (lf 1130494776941264932) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 737291) (lf 936849888703545382) (lf 102815008792731)) (node (lf 860289795624386718) (lf 8855301941074556616748) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034767) (lf 13691076684) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309887) (lf 1103500669518282826) (lf 3309887) (lf 3309887))) (node (node (lf 1008894837821505680) (lf 7527091322972686172188) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13356277897) (lf 105560230330420) (lf 13356277897) (lf 13356277897)) (node (lf 56631493189671) (lf 8855473108646722584676) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506539) (lf 999900281473581064) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 7453151215494289850380) (lf 1335429)) (node (lf 55528894275619) (lf 9150422815860589019164) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 14227767348) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355549855972) (lf 1130494775062216712) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 95118293049477) (lf 102263909990452) (lf 7231871355800711905300) (lf 95118293049477)) (node (lf 130303739076749) (lf 105557411659816) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 8412724203990356328502) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007253) (lf 138001863180310) (lf 2007253) (lf 2007253))) (node (node (lf 3557007381) (lf 105559156588555) (lf 7305658335394219212826) (lf 3557007381)) (node (lf 16644513974) (lf 15435874344) (lf 16644513974) (lf 16644513974)) (node (lf 9076798002144061571270) (lf 117660629778496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293463) (lf 1130514568285077542) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230797) (lf 136348770959466) (lf 972888582535184458) (lf 121506572230797)) (node (lf 15235375299) (lf 9150593961442522431532) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 8855473099850629562452) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457357) (lf 6124985639985762959368) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630585349) (lf 954848892238331932) (lf 6051252709085342334988) (lf 4630585349)) (node (lf 1368103) (lf 7896161312436369653788) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1035953265466703924) (lf 1679437) (lf 1679437)) (node (lf 62129856929839) (lf 1103512759717183496) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81605370723245044590002182) (lf 126453166161972) (lf 747682203089190934) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 864793387331960872) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 136351656640566) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 206716307161176) (lf 1130511268944838682) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3691241495) (lf 1117004866834595916) (lf 882806692772347936) (lf 3691241495)) (node (lf 483373) (lf 1080958476085526572) (lf 483373) (lf 483373)) (node (lf 8120967257) (lf 1035933474525855808) (lf 8120967257) (lf 8120967257)) (node (lf 3162407) (lf 134703329247300) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 10469310492) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 954863182198259764) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976446263456) (lf 1035945569153761366) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178841) (lf 5903651732698609958920) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7231862348606289805445) (lf 112155286634507) (lf 882806691430170636) (lf 7231862348606289805445)) (node (lf 1035927981531652230) (lf 85769021243420) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132676) (lf 8486340043499488362550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 24696987758) (lf 1130517865075179532) (lf 24696987758) (lf 24696987758))) (node (node (lf 1187857) (lf 100064618561590) (lf 101166210138134) (lf 1187857)) (node (lf 1466419) (lf 112156226453544) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8265105217603160948794) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 1130511269347491872) (lf 3162371) (lf 3162371))) (node (node (lf 1261056276323008520) (lf 1035945571099918422) (lf 8191237164420267802660) (lf 1261056276323008520)) (node (lf 106115691405495) (lf 8412553061706957799468) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224275482) (lf 1035940071327088716) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391797) (lf 1130517868430622782) (lf 3391797) (lf 3391797))) (node (node (lf 4362346513) (lf 918820090991247388) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 1035930175722176564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007331) (lf 8486529217773582450784) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 7969732104954111623176) (lf 3424613) (lf 3424613)))) (node (node (node (lf 221195) (lf 94567328546860) (lf 7674539170375017906196) (lf 221195)) (node (lf 783720904639398026) (lf 10469851164) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 9150503894947532996662) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 1130514567077117972) (lf 2007267) (lf 2007267))) (node (node (lf 1712273) (lf 954865381221548043) (lf 936856480001851414) (lf 1712273)) (node (lf 11437512784544503578662) (lf 1026938369496236072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9002984002601856041108) (lf 136351925076026) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 1103486373316771876) (lf 3260681) (lf 3260681))) (node (node (lf 837756402579759242) (lf 1035951068658057312) (lf 7305766428382346068006) (lf 837756402579759242)) (node (lf 106115691389089) (lf 9150503889449974857772) (lf 106115691389089) (lf 106115691389089)) (node (lf 52232909938767) (lf 8265105231896812109908) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178821) (lf 1130525566220091472) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 8264961085922410414108) (lf 1335331) (lf 1335331)) (node (lf 1777863) (lf 954875276826345524) (lf 1777863) (lf 1777863)) (node (lf 13208400238163494748198) (lf 136354743648356) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342703) (lf 7969885227341442498568) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 8781623031379431981064) (lf 548869)) (node (lf 11476967587) (lf 100066027552796) (lf 11476967587) (lf 11476967587)) (node (lf 1777861) (lf 1080976068271767604) (lf 1777861) (lf 1777861)) (node (lf 15503777959) (lf 136355548954736) (lf 15503777959) (lf 15503777959))) (node (node (lf 1400971) (lf 1026915282100977708) (lf 7231844334202947633172) (lf 1400971)) (node (lf 3020251173) (lf 864785690750451752) (lf 3020251173) (lf 3020251173)) (node (lf 13893198023) (lf 9150539923744552026166) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 137999044263958) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1035930178205564986) (lf 999913472794427414) (lf 10403094675)) (node (lf 135802102669479) (lf 123151745499176) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 8412670166292385923136) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 1130514568150859812) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 125351439925259) (lf 7969930279830390702118) (lf 18143888236557)) (node (lf 4765294659) (lf 9150539918246993887276) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 117661971955796) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211591) (lf 5460866824533992112136) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 9060024331) (lf 101164465176588) (lf 1597575)) (node (lf 55528894275589) (lf 8265006121918684200988) (lf 55528894275589) (lf 55528894275589)) (node (lf 99739700883462732043010058) (lf 1080981565829988404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 1130507969201946632) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7526974222789667537028) (lf 116557561364532) (lf 891813891221798932) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 125351036878888) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595533) (lf 123157516910646) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986798679) (lf 134704670638102) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122309) (lf 12886007872) (lf 828752502127362080) (lf 46732801122309)) (node (lf 4228341787) (lf 819749693805723692) (lf 4228341787) (lf 4228341787)) (node (lf 1108007568553951430) (lf 12885639232) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162395) (lf 138001058709546) (lf 3162395) (lf 3162395))) (node (node (lf 720662262378037388) (lf 16643981323) (lf 1071975470918910040) (lf 720662262378037388)) (node (lf 55531042021443) (lf 9150611975841031946284) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212121) (lf 14227947604) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342673) (lf 720650709317632008) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 85769020735499) (lf 7453205258689818394636) (lf 4630814725)) (node (lf 56628540153895) (lf 8855392004271011168284) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104516) (lf 15435874356) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503521126143398363182) (lf 1130488178260787212) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695889) (lf 1105972) (lf 855771894291628054) (lf 1695889)) (node (lf 16174817455) (lf 954868679756480552) (lf 16174817455) (lf 16174817455)) (node (lf 5704933395) (lf 8486367067296275890234) (lf 5704933395) (lf 5704933395)) (node (lf 16712130745) (lf 1130525562596212762) (lf 16712130745) (lf 16712130745))) (node (node (lf 1543675913) (lf 1026937269984591883) (lf 999900283084193824) (lf 1543675913)) (node (lf 434221) (lf 7822239236948668891180) (lf 434221) (lf 434221)) (node (lf 15101272279) (lf 131954281152576) (lf 15101272279) (lf 15101272279)) (node (lf 3375401) (lf 134704134553680) (lf 3375401) (lf 3375401))) (node (node (lf 10805829787) (lf 7822194192156302082076) (lf 10805829787) (lf 10805829787)) (node (lf 14295801989) (lf 1035927976698888244) (lf 14295801989) (lf 14295801989)) (node (lf 6778806339) (lf 136353804124246) (lf 6778806339) (lf 6778806339)) (node (lf 3490139) (lf 6125039683181291503624) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 125353386082344) (lf 720657306387398676) (lf 581639)) (node (lf 162730472685576) (lf 1008892085552283676) (lf 162730472685576) (lf 162730472685576)) (node (lf 8707854109071898083468) (lf 8265006136212335362102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974509) (lf 1130488178797658132) (lf 1974509) (lf 1974509))) (node (node (lf 5435957257) (lf 1035927978913873974) (lf 999890383049900054) (lf 5435957257)) (node (lf 12550856883) (lf 1117004865827602472) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 1035930175722438714) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 1130517866417356832) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 14362435670) (lf 8781623046772594769956) (lf 50031738724379)) (node (lf 105015911309487) (lf 102266124582956) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304989) (lf 1008918473831350348) (lf 15101304989) (lf 15101304989)) (node (lf 3408183) (lf 1130525565414785092) (lf 3408183) (lf 3408183))) (node (node (lf 123705863954589) (lf 1026906483658752028) (lf 123705863954589) (lf 123705863954589)) (node (lf 14430101703) (lf 918839882200645684) (lf 14430101703) (lf 14430101703)) (node (lf 1603336999258325028) (lf 8855473106447699329120) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 8781397851398063046664) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 6051198665889813790732) (lf 286739)) (node (lf 12013854883) (lf 7896044218846057807900) (lf 12013854883) (lf 12013854883)) (node (lf 14564335753) (lf 116554273030196) (lf 14564335753) (lf 14564335753)) (node (lf 1892581) (lf 134699301388296) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 1080958476085461003) (lf 7231862348601457147924) (lf 42334217805837)) (node (lf 11611234445) (lf 1026915279751708712) (lf 11611234445) (lf 11611234445)) (node (lf 16040714439) (lf 8486466144289054965814) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 137999715434518) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 102263910383674) (lf 828750302701420570) (lf 14161240211)) (node (lf 1107986675685277862) (lf 123152416636968) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 103367511432038939215151126) (lf 9150539929242110165056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 1103512761596231716) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 1080990363466727526) (lf 909831590682116158) (lf 18143888187405)) (node (lf 13624713411) (lf 963864885371519020) (lf 13624713411) (lf 13624713411)) (node (lf 123160269340830) (lf 8486511196778003169364) (lf 123160269340830) (lf 123160269340830)) (node (lf 3342663) (lf 7231754255613330292744) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 85770967089180) (lf 972854491231731724) (lf 1335443)) (node (lf 125905692565637) (lf 8855301932278463594524) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 136347495645236) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 1130512367248523272) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 117657073008692) (lf 999900282278887444) (lf 253969)) (node (lf 1433771) (lf 426024) (lf 1433771) (lf 1433771)) (node (lf 16174948557) (lf 1035927976967716918) (lf 16174948557) (lf 16174948557)) (node (lf 16712130775) (lf 138004682096662) (lf 16712130775) (lf 16712130775))) (node (node (lf 954848892909928580) (lf 954875276826345483) (lf 7674584212968361459744) (lf 954848892909928580)) (node (lf 105015911211163) (lf 954857684640104492) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401685) (lf 9150593972437638709312) (lf 5973401685) (lf 5973401685)) (node (lf 3293467) (lf 1130514568553513002) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489035404) (lf 864776894657396764) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953868503918561476612) (lf 1116987273641803820) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025179297) (lf 117654858448982) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473749) (lf 101164196741128) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 9328558120) (lf 828752500785184780) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 8265105201110486532124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 1117024657037197364) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436235950) (lf 1130494775330652172) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302663) (lf 837769595577647158) (lf 747687700647411734) (lf 1302663)) (node (lf 16174817425) (lf 1026926274868150312) (lf 16174817425) (lf 16174817425)) (node (lf 6107586579) (lf 105565599039546) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 1130494776672829472) (lf 2056379) (lf 2056379))) (node (node (lf 5972877321) (lf 1117009264881107028) (lf 8781623044573571514400) (lf 5972877321)) (node (lf 1564735) (lf 8486322023603420708908) (lf 1564735) (lf 1564735)) (node (lf 136904298930389) (lf 8486457149184428113996) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162411) (lf 134705074077790) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 774704904928591900) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 864793387331960884) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024035) (lf 1035953265466703962) (lf 6913024035) (lf 6913024035)) (node (lf 3375457) (lf 7305631303900850290696) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 9329000488) (lf 972858889278242836) (lf 1122313)) (node (lf 58827831894059) (lf 8486529180390187106332) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 8855301946572114755638) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 1103473178103300116) (lf 974899) (lf 974899))) (node (node (lf 1187981) (lf 1080963975187660854) (lf 111063023042582) (lf 1187981)) (node (lf 12550824083) (lf 1008922871206674472) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 125356808634426) (lf 121510330785941) (lf 121510330785941)) (node (lf 3350935) (lf 1103512761327796256) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 9329000538) (lf 882806693175001126) (lf 85232590831888008332066826)) (node (lf 864796144299327646) (lf 8265006130714777223212) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008927826794610844) (lf 1035940071595622476) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211583) (lf 1130525565549002822) (lf 3211583) (lf 3211583))) (node (node (lf 123708011454621) (lf 1116978477548339228) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027382981) (lf 1008911876090232884) (lf 14027382981) (lf 14027382981)) (node (lf 15369543845) (lf 131956428636256) (lf 15369543845) (lf 15369543845)) (node (lf 3391851) (lf 909828288926007304) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 7010429357724455305228) (lf 1106053)) (node (lf 8338730055520019054755) (lf 8486340029205837201436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 116555346772020) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 1130491476527284232) (lf 1974501) (lf 1974501))) (node (node (lf 81000834017453136398098442) (lf 100064618266676) (lf 7969732111551181389844) (lf 81000834017453136398098442)) (node (lf 11611185293) (lf 1116987273641295912) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192783) (lf 1008906378532306998) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056518695862450) (lf 16845832214) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5704425491) (lf 954868679756480523) (lf 7969714100451206758426) (lf 5704425491)) (node (lf 12886417590) (lf 1117018059967332392) (lf 12886417590) (lf 12886417590)) (node (lf 135804250415303) (lf 8486466149786613104704) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326223) (lf 138001058676774) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682651) (lf 15435874315) (lf 999907981276201030) (lf 121506840682651)) (node (lf 14161600707) (lf 1116987273641672748) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 8855464092651374805076) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 5682263782215928414216) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 837755301926486044) (lf 7453178237092054122508) (lf 1089541)) (node (lf 125355399856260) (lf 8486421093999130017820) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263389532298) (lf 1080987063388209204) (lf 113263389532298) (lf 113263389532298)) (node (lf 1957999) (lf 1103500665089097736) (lf 1957999) (lf 1957999))) (node (node (lf 385031) (lf 125353386082356) (lf 7674755343157132083220) (lf 385031)) (node (lf 11745452199) (lf 1008906378532012072) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 1080963973644107830) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577650871) (lf 1130496975293464602) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747780) (lf 1026932871938015243) (lf 7453232291282698944544) (lf 116558702747780)) (node (lf 1126002723126591642) (lf 1026915279751774252) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526963769429) (lf 8855464081656258527296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178789) (lf 1130534359763107882) (lf 3178789) (lf 3178789))) (node (node (lf 4228128799) (lf 1026906483658653724) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 837769590141796404) (lf 14295802051) (lf 14295802051)) (node (lf 1013431976714764496) (lf 123159664394326) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408215) (lf 972852292208476168) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 105557411561483) (lf 828753600296828940) (lf 11074183301)) (node (lf 819750800901554310) (lf 9150548916650155622428) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323589) (lf 7896044233139708969014) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407076245678) (lf 1130511268005314572) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 954863185621057590) (lf 936838887815544854) (lf 1695903)) (node (lf 1080969475363537040) (lf 12885426216) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 14430134467) (lf 112162668904506) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 1103486373048336416) (lf 2007261) (lf 2007261))) (node (node (lf 5972959241) (lf 117653784674315) (lf 972878685588357156) (lf 5972959241)) (node (lf 11732417495893935505438) (lf 7527109346167288709164) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909840411) (lf 963882476483821644) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 1130511271360757822) (lf 3309867) (lf 3309867))) (node (node (lf 6509830175) (lf 819740897712701468) (lf 6509830175) (lf 6509830175)) (node (lf 56630687883331) (lf 102260621656116) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789635) (lf 868442) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 8781370829800298774536) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 1105960) (lf 828747003763834900) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 8855473069064303984668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 8486421108292781178934) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 1130507970007253012) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940553) (lf 12214919222) (lf 891817184522125334) (lf 14026940553)) (node (lf 1387137825643986964) (lf 1117009263874179112) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 1080966172667363386) (lf 121510330671253) (lf 121510330671253)) (node (lf 3547567) (lf 1130496975964553252) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 1138778) (lf 972878685722574886) (lf 102814874558611)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 53332690034719) (lf 9150666036628746534988) (lf 53332690034719) (lf 53332690034719)) (node (lf 3350935) (lf 1130522267282505802) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079196) (lf 7822239228152575868956) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564335815) (lf 1080969471201902644) (lf 14564335815) (lf 14564335815)) (node (lf 61029808136231) (lf 126459138850916) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211631) (lf 7969849198544423469064) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7674512144379207122956) (lf 1597573)) (node (lf 29140078370853) (lf 102265050841116) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829040083011) (lf 117653784674356) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076604459) (lf 1130496974085505032) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 105557411659783) (lf 7305658332095684329492) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 112155286732840) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540220432) (lf 8486511180285328752694) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 134703462531094) (lf 2023543) (lf 2023543))) (node (node (lf 5704491029) (lf 1008911876090232843) (lf 7969741122048971030554) (lf 5704491029)) (node (lf 136352328261814) (lf 136347495776296) (lf 136352328261814) (lf 136352328261814)) (node (lf 999917878962176198) (lf 1026926274868363328) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3326231) (lf 1130517866820010022) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 868363) (lf 1071967774337515594) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 123156845821996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 9150621005030519259220) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490125) (lf 828743704423596040) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 963856091224653852) (lf 6125039685380314759180) (lf 1409392645)) (node (lf 30239321546787) (lf 954848888949997596) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921925) (lf 1080989262411497524) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 1130534357481406472) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187979) (lf 7113965579) (lf 972862187813158934) (lf 1187979)) (node (lf 16040452263) (lf 954865381221548072) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7527136375461634375738) (lf 1728595) (lf 1728595)) (node (lf 25233924214) (lf 1130512368456482842) (lf 25233924214) (lf 25233924214))) (node (node (lf 5838725143) (lf 13691347020) (lf 891813892027105312) (lf 5838725143)) (node (lf 483357) (lf 1116987273641361452) (lf 483357) (lf 483357)) (node (lf 12691900407449987498068) (lf 126456722931776) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3211559) (lf 138001864130628) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 774704901304713244) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 963870381587218484) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013430876934635680) (lf 9150621006130030886998) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3359067) (lf 6051225685288554807304) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 116557292929064) (lf 909828289194442764) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1080949679992815644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 837769593363054646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 24696987728) (lf 1130525561656688652) (lf 24696987728) (lf 24696987728))) (node (node (lf 1140957193) (lf 100061598367755) (lf 855775192826560534) (lf 1140957193)) (node (lf 3691421747) (lf 1008918473160097832) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 8412679170193105797178) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 1103490771094913056) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 117657073172566) (lf 8191246171619522560036) (lf 1269787)) (node (lf 106115691405487) (lf 8486340038001930223660) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224209946) (lf 112157300310092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473717) (lf 1130522266477199422) (lf 3473717) (lf 3473717))) (node (node (lf 6509830161) (lf 954848888547082268) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504854511622) (lf 102261695397940) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1035953273856082082) (lf 8855464099248444571744) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457381) (lf 8191093033839028895752) (lf 3457381) (lf 3457381)))) (node (node (node (lf 352267) (lf 819749699241558060) (lf 7969687075554907602964) (lf 352267)) (node (lf 837765199746654346) (lf 131951865233436) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448523) (lf 112162400469046) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 1130517865612050452) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 102260621656075) (lf 972885277557686294) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1035945568885194792) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 8486421113790339317824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 1130507971080994852) (lf 3293449) (lf 3293449))) (node (node (lf 837755303000948874) (lf 123152416636939) (lf 7969849215037097885734) (lf 837755303000948874)) (node (lf 12953575585) (lf 112161729380396) (lf 12953575585) (lf 12953575585)) (node (lf 105784551419033653416149022) (lf 8486466160781729382484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195205) (lf 1130534362313244752) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 8412535038512355262492) (lf 2617548835) (lf 2617548835)) (node (lf 14564253833) (lf 963882476215304244) (lf 14564253833) (lf 14564253833)) (node (lf 15504007367) (lf 1080990361923174502) (lf 15504007367) (lf 15504007367)) (node (lf 3408241) (lf 8191246156226359771144) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155659) (lf 3391859) (lf 666609712141336588) (lf 155659)) (node (lf 12013838499) (lf 7084387479601361141788) (lf 12013838499) (lf 12013838499)) (node (lf 14564237449) (lf 1117004865827602484) (lf 14564237449) (lf 14564237449)) (node (lf 131407143297191) (lf 1130480481410842632) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 1026915279751708683) (lf 7305631310497920057364) (lf 1663115)) (node (lf 24741897609229) (lf 954857684640038952) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 116560447045686) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 134700912082966) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 102261695397895) (lf 999917870841004054) (lf 12013707411)) (node (lf 855785096552530086) (lf 737320) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48934106488855) (lf 8486457142587358347328) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 1103496268921569316) (lf 3293453) (lf 3293453))) (node (node (lf 2214830107) (lf 1080989262411497483) (lf 8191327237512327004198) (lf 2214830107)) (node (lf 5033730115) (lf 116559775957036) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 1117009263874228308) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227975) (lf 5903588682303826657288) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 100064618266635) (lf 882782497342144524) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 8412580074508629049372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 1117010363385823284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 1103489669972656136) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046280383705464964) (lf 117653515960327) (lf 909828289731313684) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 126450682724392) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 8486529194683838267446) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 138003205521430) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 12885426187) (lf 7010501426313609642016) (lf 117108525670547)) (node (lf 3959775259) (lf 837764092583641132) (lf 3959775259) (lf 3959775259)) (node (lf 1777753) (lf 8412724209487914467392) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 1130507971483648042) (lf 3195163) (lf 3195163))) (node (node (lf 990879889489084564) (lf 774704900767809564) (lf 1071978769453793374) (lf 990879889489084564)) (node (lf 55531042086981) (lf 125355869110316) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 131955623329876) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375445) (lf 738665108095549448) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 10469212171) (lf 7674566187574735667212) (lf 9463472261)) (node (lf 56628540137507) (lf 9150539909450900865052) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104460) (lf 131948912394292) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503516619794991923246) (lf 1130491476795719692) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 425995) (lf 882793492458504214) (lf 1302667)) (node (lf 12953428113) (lf 963875879145439272) (lf 12953428113) (lf 12953428113)) (node (lf 6107619411) (lf 864793390150582330) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 1130534358689366042) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972877333) (lf 1035944471588290644) (lf 7969849211738563002400) (lf 5972877333)) (node (lf 434205) (lf 7896026213243641315372) (lf 434205) (lf 434205)) (node (lf 136904298930391) (lf 136352327729216) (lf 136904298930391) (lf 136904298930391)) (node (lf 3408169) (lf 138002669437008) (lf 3408169) (lf 3408169))) (node (node (lf 12819112095) (lf 8264916049926136627228) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 100062672109620) (lf 15369543813) (lf 15369543813)) (node (lf 6778806307) (lf 1035951066443415642) (lf 6778806307) (lf 6778806307)) (node (lf 3244383) (lf 828750301493461000) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122439) (lf 125351036780555) (lf 738671705165316116) (lf 1122439)) (node (lf 162730472669192) (lf 8855446047466539712540) (lf 162730472669192) (lf 162730472669192)) (node (lf 1695823) (lf 8412580088802280210486) (lf 1695823) (lf 1695823)) (node (lf 1974481) (lf 1103469879568367636) (lf 1974481) (lf 1974481))) (node (node (lf 5436088337) (lf 1035927979182309430) (lf 972870983906312214) (lf 5436088337)) (node (lf 12282388643) (lf 13690830888) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522401300) (lf 102261695660090) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293443) (lf 1103500666699710496) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 125351037190155) (lf 828755801064947750) (lf 50031738740763)) (node (lf 105015911309471) (lf 7822284272944942678060) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 123158993305676) (lf 14832804045) (lf 14832804045)) (node (lf 3473719) (lf 1130534361507938372) (lf 3473719) (lf 3473719))) (node (node (lf 123708011454623) (lf 1035913683047710748) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503843527) (lf 954868679756480564) (lf 15503843527) (lf 15503843527)) (node (lf 195719848296484) (lf 126458870415456) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424615) (lf 7969759126551875895304) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 6124985642184786214924) (lf 548883)) (node (lf 15235080355) (lf 837755298638151708) (lf 15235080355) (lf 15235080355)) (node (lf 1712265) (lf 1008922871206674484) (lf 1712265) (lf 1712265)) (node (lf 16712081639) (lf 137997836271624) (lf 16712081639) (lf 16712081639))) (node (node (lf 80999653353768227677749252) (lf 11543085063) (lf 7305649324896429572116) (lf 80999653353768227677749252)) (node (lf 15906218155) (lf 1035922479140667432) (lf 15906218155) (lf 15906218155)) (node (lf 16040845519) (lf 8855401025763917086774) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 137999849668630) (lf 1859795) (lf 1859795))) (node (node (lf 945853788618653843) (lf 12483354682) (lf 7231844337501482516506) (lf 945853788618653843)) (node (lf 1107989974287311014) (lf 1117015860944044072) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511405016791359471638) (lf 116561118134336) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244303) (lf 1130534359360454692) (lf 3244303) (lf 3244303))) (node (node (lf 2214830101) (lf 1080990363735162982) (lf 909834889216999492) (lf 2214830101)) (node (lf 14161584323) (lf 9150548925446248644652) (lf 14161584323) (lf 14161584323)) (node (lf 123160269275294) (lf 8855446078252865290324) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195211) (lf 7453115184498247565320) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 85771235524636) (lf 6051225687487578062860) (lf 1597587)) (node (lf 94569074278532) (lf 9150449837458353291292) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263389532354) (lf 737332) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906676909) (lf 1130514566271811592) (lf 15906676909) (lf 15906676909))) (node (node (lf 385041) (lf 9060433972) (lf 7453367392674450538516) (lf 385041)) (node (lf 1433767) (lf 864791188308672552) (lf 1433767) (lf 1433767)) (node (lf 14027432081) (lf 8855473083357955145782) (lf 14027432081) (lf 14027432081)) (node (lf 16712130743) (lf 1130491477735243802) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558702747794) (lf 963882479503720524) (lf 7969732118148251156512) (lf 116558702747794)) (node (lf 1126004372998078634) (lf 963864884029063212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526963769431) (lf 123158187999296) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326235) (lf 1130517867088445482) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 954848888546983964) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 11543593004) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025113761) (lf 14362034262) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490133) (lf 855758700152012808) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 100064618266664) (lf 7453223273088327909388) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8412679153700431380508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 16107044916) (lf 121510062301387) (lf 121510062301387)) (node (lf 1080995317645164718) (lf 1130496974353940492) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433735) (lf 864791188308672523) (lf 101166075904022) (lf 1433735)) (node (lf 105564794618000) (lf 1035933474257109032) (lf 105564794618000) (lf 105564794618000)) (node (lf 14430150867) (lf 7896125300132025040954) (lf 14430150867) (lf 14430150867)) (node (lf 2056429) (lf 1130496975696117792) (lf 2056429) (lf 2056429))) (node (node (lf 2214764553) (lf 14227767303) (lf 828753601907441700) (lf 2214764553)) (node (lf 35738356244535) (lf 8855256905078282829868) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885013) (lf 954875278302806092) (lf 16711885013) (lf 16711885013)) (node (lf 3195179) (lf 138003608961118) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 8855211860285916020764) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 918836583665713204) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181459523) (lf 15301640282) (lf 7181459523) (lf 7181459523)) (node (lf 3408225) (lf 7453205256490795139080) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2751537157) (lf 131950455947304) (lf 999880487445118996) (lf 2751537157)) (node (lf 90067113590792198824411146) (lf 1026906484061798428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 105565330604086) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 1130496974890811412) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 1080963975456096310) (lf 114361557975062) (lf 14026940557)) (node (lf 3557187621) (lf 1026937269984591912) (lf 3557187621) (lf 3557187621)) (node (lf 117112149942421) (lf 1035930175990972474) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 1130534359092019232) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897477251082) (lf 136348502523994) (lf 891813892429758502) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 8412580083304722071596) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 8855473095452583051340) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 1130534361642156102) (lf 3244351) (lf 3244351))) (node (node (lf 123708011454609) (lf 10469408796) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564253893) (lf 1026926274868150324) (lf 14564253893) (lf 14564253893)) (node (lf 9003074083391570215076) (lf 136354475212896) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3441003) (lf 936849886690279432) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 7231790286609372577804) (lf 1138821)) (node (lf 1351717) (lf 837755299711893532) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1080980466318344244) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040037) (lf 1103472077786349576) (lf 2040037) (lf 2040037))) (node (node (lf 95118293082253) (lf 100064886702132) (lf 8191093040436098662420) (lf 95118293082253)) (node (lf 15906218149) (lf 11543085096) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192781) (lf 1035927976699183158) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 134702925594646) (lf 2040053) (lf 2040053))) (node (node (lf 46731190509587) (lf 963875882433953856) (lf 7969732114849716273178) (lf 46731190509587)) (node (lf 136352328261814) (lf 15301640232) (lf 136352328261814) (lf 136352328261814)) (node (lf 122609976631495) (lf 963875880487796800) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227927) (lf 1130507971215212582) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 131948912394251) (lf 1071965575314260038) (lf 86322065875085)) (node (lf 15235342531) (lf 11543461932) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 9150611997831264501844) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391821) (lf 5903624711100845686792) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 918820094950866972) (lf 7674539165976971395084) (lf 872488965)) (node (lf 1026915284114751620) (lf 918820093004709916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112163810721930) (lf 1117015860944044084) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856929895) (lf 1130522262853320712) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 125351036878859) (lf 7969930269934786052116) (lf 647199)) (node (lf 12819226795) (lf 1035927976698888232) (lf 12819226795) (lf 12819226795)) (node (lf 16175079633) (lf 12214681654) (lf 16175079633) (lf 16175079633)) (node (lf 1117028512710705334) (lf 138001058578458) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 3691175955) (lf 112157300195335) (lf 7969741125347505913888) (lf 3691175955)) (node (lf 532539) (lf 1035922479140732972) (lf 532539) (lf 532539)) (node (lf 6510288981) (lf 9150611986836148224064) (lf 6510288981) (lf 6510288981)) (node (lf 3227941) (lf 134702926594110) (lf 3227941) (lf 3227941))) (node (node (lf 6375612447) (lf 85769020833820) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 864791188308672564) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976714764448) (lf 8486529212276024311894) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424599) (lf 999873890375352328) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 112155286634503) (lf 7969741114352389636108) (lf 13221666949)) (node (lf 1035923583015338118) (lf 117658213859356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 837769592289312822) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 1130512367516958732) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 954863182198259723) (lf 972867685371379734) (lf 1695919)) (node (lf 131954281660560) (lf 954875276826345512) (lf 131954281660560) (lf 131954281660560)) (node (lf 14430134419) (lf 116560715481146) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 1130507970812559392) (lf 1941725) (lf 1941725))) (node (node (lf 1261056276323024916) (lf 1008923970718318603) (lf 999900283352629284) (lf 1261056276323024916)) (node (lf 11732417495893667069982) (lf 7896044227642150830124) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 50033349713947) (lf 8486466156383682871372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326251) (lf 1130512370872401982) (lf 3326251) (lf 3326251))) (node (node (lf 4362346525) (lf 837755296490618908) (lf 4362346525) (lf 4362346525)) (node (lf 56630687948871) (lf 1008908577555300404) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369789603) (lf 16107044954) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 6125057697579801018376) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138699) (lf 327691) (lf 7231817312605183361044) (lf 1138699)) (node (lf 102815948431523) (lf 126454307012636) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 918834386655871030) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 1130511268542185492) (lf 2023669) (lf 2023669))) (node (node (lf 1319057) (lf 12214255627) (lf 972881979022753814) (lf 1319057)) (node (lf 1499191) (lf 14227767336) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 12483117114) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 134702523777060) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 1026943869403299936) (lf 999900283486847014) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 105564659515436) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690001999) (lf 131955086458956) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522881) (lf 1130525565817438282) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453079184) (lf 7896026204447548293148) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1712327) (lf 1116998268757737524) (lf 1712327) (lf 1712327)) (node (lf 13208400242012121219142) (lf 15301689444) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3285391) (lf 7453367386077380771848) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 7969660049559096819724) (lf 1138823)) (node (lf 55528357437477) (lf 7822284264148849655836) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 1008923970718318644) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 134702523547656) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552835717) (lf 112159246352436) (lf 7674593213570546450452) (lf 112711552835717)) (node (lf 1433647) (lf 116553870114856) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771728) (lf 1008906379203444790) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147495) (lf 138001997414422) (lf 8121147495) (lf 8121147495))) (node (node (lf 3556941829) (lf 1026926274868150283) (lf 936849887898239002) (lf 3556941829)) (node (lf 16644571321) (lf 868392) (lf 16644571321) (lf 16644571321)) (node (lf 1108007568621101266) (lf 105560230543424) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3408153) (lf 1130522264866586662) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682645) (lf 1138794) (lf 972891881070067792) (lf 121506840682645)) (node (lf 1613893) (lf 8486529189186280128556) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 126458065109076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178833) (lf 7969660047360073564168) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 85767946993675) (lf 828750301761896460) (lf 2483134469)) (node (lf 56627600613411) (lf 8412670146501176623132) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388921869) (lf 1117018059967332404) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833839) (lf 1103463281961631756) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 131950724382772) (lf 738678302235164694) (lf 1187975)) (node (lf 16040583343) (lf 963872580610506792) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 7822284280641524072506) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 1130514567479771162) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5838921751) (lf 963886877550231636) (lf 909828290536620064) (lf 5838921751)) (node (lf 532533) (lf 11543150636) (lf 532533) (lf 532533)) (node (lf 123709622509781) (lf 1116998268758081600) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227943) (lf 134703463465030) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 6715389547731715719196) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 100061598367796) (lf 14295867589) (lf 14295867589)) (node (lf 1859683) (lf 126458199326806) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 828747002958528520) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 117656804573224) (lf 936849886958714892) (lf 73735)) (node (lf 22542605918217) (lf 10469720092) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 102266795671606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194321) (lf 1130534357749841932) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214731789) (lf 100064886997046) (lf 891803990382395414) (lf 2214731789)) (node (lf 3959873587) (lf 1026932871938015272) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 963872581952913466) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 1130512368859136032) (lf 3195139) (lf 3195139))) (node (node (lf 50029859676187) (lf 1117010364392734806) (lf 7969930278730879074340) (lf 50029859676187)) (node (lf 106115691405471) (lf 837764095804915756) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558295504352788506) (lf 13690945612) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 1130525565012131902) (lf 3506485) (lf 3506485))) (node (node (lf 6510092321) (lf 963856087936040988) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 1080966172666970164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 9150612004428334268512) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 828753600028393480) (lf 3506533) (lf 3506533)))) (node (node (node (lf 614411) (lf 837764098019508268) (lf 6051252713483388846100) (lf 614411)) (node (lf 837764100167843978) (lf 136349911810076) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448519) (lf 8412670160794827784246) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 1103500665894404116) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 102263910252602) (lf 936859778536783894) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 117654858416168) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834291348) (lf 9150503900445091135552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 1103489671851704356) (lf 3326217) (lf 3326217))) (node (node (lf 837756402512576650) (lf 15033491552) (lf 8781505954281794551846) (lf 837756402512576650)) (node (lf 12953526433) (lf 8412670155297269645356) (lf 12953526433) (lf 12953526433)) (node (lf 12913153249393756454942) (lf 963886875604074580) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227973) (lf 1130525566756962392) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 8486322014807327686684) (lf 2885984291) (lf 2885984291)) (node (lf 1630345) (lf 1008918473160097844) (lf 1630345) (lf 1630345)) (node (lf 15504007335) (lf 136354877866086) (lf 15504007335) (lf 15504007335)) (node (lf 3441009) (lf 7674755336560062316552) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286731) (lf 3424627) (lf 5682263784414951669772) (lf 286731)) (node (lf 15235063971) (lf 7527109337371195686940) (lf 15235063971) (lf 15235063971)) (node (lf 1613961) (lf 13690830900) (lf 1613961) (lf 1613961)) (node (lf 9076870067985174806694) (lf 1103463281693196296) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 94565113888779) (lf 7674566191972782178324) (lf 1155085)) (node (lf 3020201997) (lf 963864884028997672) (lf 3020201997) (lf 3020201997)) (node (lf 16040714443) (lf 963870381855916086) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 137999446966294) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 102263641948218) (lf 1071975465952673814) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1026943867054456872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 954868681233039424) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 1130517866685792292) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 15301640199) (lf 8781623047872106397734) (lf 15944730714125)) (node (lf 5033746499) (lf 8265105209906579554348) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340878) (lf 14227816532) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260743) (lf 6051162634893771505672) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 102263909990407) (lf 909804095509020684) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 8486367050803601473564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385855918090) (lf 14362001460) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177933) (lf 1130511267736879112) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980976582794) (lf 117656804573236) (lf 936849887495585812) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 131948911951912) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 8855464076158700388406) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986667575) (lf 138003608223766) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 954875276826345479) (lf 7231862355198526914592) (lf 117108525670533)) (node (lf 34638576050203) (lf 864785690750517292) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 8486511185782886891584) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 1130511270018580522) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489084556) (lf 85765396955164) (lf 7969930296323065118788) (lf 990879889489084556)) (node (lf 46734412128261) (lf 126455380754476) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025212065) (lf 136353669906516) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391829) (lf 747672307484508168) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 94560953106443) (lf 7969714092754625363980) (lf 10000343173)) (node (lf 56628540203047) (lf 116558702215196) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 136347495776308) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058063) (lf 1103472078054785036) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433739) (lf 1138740) (lf 972865486348091414) (lf 1433739)) (node (lf 16174817453) (lf 105559156588584) (lf 16174817453) (lf 16174817453)) (node (lf 5839151171) (lf 8855301948771138011194) (lf 5839151171) (lf 5839151171)) (node (lf 16711884985) (lf 1103472079396962336) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214780937) (lf 116555346771979) (lf 7969876233336327274528) (lf 2214780937)) (node (lf 368669) (lf 8264961094718503436332) (lf 368669) (lf 368669)) (node (lf 16711885015) (lf 8265096220299510841420) (lf 16711885015) (lf 16711885015)) (node (lf 3457321) (lf 134704671424600) (lf 3457321) (lf 3457321))) (node (node (lf 14966595743) (lf 8412490002516081475612) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1080963973643681844) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 123152416637018) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 7010483398720960593928) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 126452897726504) (lf 747678904554274836) (lf 1368199)) (node (lf 1400875) (lf 9150593952646429409308) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8486367065097252634678) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 1130491477332590612) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 100064618692662) (lf 107764488110102) (lf 9731940489)) (node (lf 12282388627) (lf 963886874261880872) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 12482986042) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 1130522264463933472) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 7114276871) (lf 8781415882289246978086) (lf 50031738707987)) (node (lf 7084410014100092207262) (lf 7896071249239915102252) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832803997) (lf 8486529206778466173004) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 1130514570432561222) (lf 3522871) (lf 3522871))) (node (node (lf 106113677893777) (lf 85769020932124) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503909063) (lf 963875879145439284) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 1080987063388291168) (lf 15906676933) (lf 15906676933)) (node (lf 3457383) (lf 882806691161735176) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 6272559594774731063308) (lf 548899)) (node (lf 12013887651) (lf 8264979100320919928860) (lf 12013887651) (lf 12013887651)) (node (lf 1777801) (lf 1026937269984591924) (lf 1777801) (lf 1777801)) (node (lf 1974503) (lf 1130488177992351752) (lf 1974503) (lf 1974503))) (node (node (lf 81000833945388945089052676) (lf 11543085067) (lf 7453223277486374420500) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 94565113888808) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 9150548930943806783542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 138000118136854) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 12482723851) (lf 7305631313796454940698) (lf 1220629)) (node (lf 1107989974220161190) (lf 15033172008) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441748167) (lf 8265105220901695832128) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 1130496976098770982) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 1117019160754192486) (lf 936856486981271620) (lf 88521223397525)) (node (lf 15235326147) (lf 117659287601196) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 9150593983432754987092) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244363) (lf 7674476113383164837896) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 819740903148535836) (lf 7231817308207136849932) (lf 1597603)) (node (lf 125355869642914) (lf 105563585773596) (lf 125355869642914) (lf 125355869642914)) (node (lf 927853687049044106) (lf 1026943867054456884) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 1103496267042521096) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 6040223755) (lf 7674728321559367811092) (lf 647185)) (node (lf 1564847) (lf 918834384642424872) (lf 1564847) (lf 1564847)) (node (lf 132506252353741) (lf 9150620988537844842550) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781975) (lf 1130493676758532122) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558232961156) (lf 112156226453515) (lf 828753601639006240) (lf 116558232961156)) (node (lf 1126004372998078618) (lf 94564040212524) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288983) (lf 8486529200181396406336) (lf 6510288983) (lf 6510288983)) (node (lf 3277089) (lf 1130522265135022122) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 963856087935942684) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565910645915652) (lf 131952938975276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123709890896033) (lf 8412724221582542372950) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539285) (lf 882780298318888968) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 102263909990440) (lf 7969732107153134878732) (lf 11074117765)) (node (lf 100617059360931) (lf 8486466129995403804700) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082829) (lf 16643981364) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436039342) (lf 134702523580428) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695879) (lf 918834388602028086) (lf 882795691481792534) (lf 1695879)) (node (lf 131954281660588) (lf 105560230330408) (lf 131954281660588) (lf 131954281660588)) (node (lf 14295916739) (lf 8486421110491804434490) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 134702523744288) (lf 2056413) (lf 2056413))) (node (node (lf 5972959253) (lf 14228185172) (lf 855785095276511268) (lf 5972959253)) (node (lf 35738356211743) (lf 100067101294636) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711950553) (lf 9150539935839179931724) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 134706147819630) (lf 3244331) (lf 3244331))) (node (node (lf 999903581619609754) (lf 9150359765465805717532) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8412670172895966150788) (lf 954865381221548084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459491) (lf 126450951569498) (lf 7181459491) (lf 7181459491)) (node (lf 3440993) (lf 7674566185375712411656) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2751602697) (lf 131950724382760) (lf 6051225691885624573972) (lf 2751602697)) (node (lf 90068884478223274941366282) (lf 125354795368476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 8265060179407863906358) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 134702523645972) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 1116992772206690358) (lf 118759604551702) (lf 10805715081)) (node (lf 3557187605) (lf 1035944469373550632) (lf 3557187605) (lf 3557187605)) (node (lf 121510599237781) (lf 8855473085556978401338) (lf 121510599237781) (lf 121510599237781)) (node (lf 3482023) (lf 1103473179177041956) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 1106010) (lf 909828290939273254) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 864785693569187884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 126457528238156) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 1130517869235929162) (lf 3277119) (lf 3277119))) (node (node (lf 864779649745649808) (lf 6863008536317934354460) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630405) (lf 1035933474257109044) (lf 1630405) (lf 1630405)) (node (lf 1892455) (lf 1035953265735155812) (lf 1892455) (lf 1892455)) (node (lf 3457387) (lf 972878683709308936) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 7305577262904345001996) (lf 1204357)) (node (lf 55528088969251) (lf 8855274910680699322396) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829174317131) (lf 1117009263874179124) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040049) (lf 1130493675550572552) (lf 2040049) (lf 2040049))) (node (node (lf 112710479126669) (lf 102263641554996) (lf 828753600833699860) (lf 112710479126669)) (node (lf 15906218125) (lf 102258474123304) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192721) (lf 12214550582) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007269) (lf 138001460477974) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 105562176700480) (lf 828753601236353050) (lf 46732801122323)) (node (lf 136352328261814) (lf 126450951569448) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804653068487) (lf 8855401031261475225664) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277079) (lf 1130512369261789222) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230805) (lf 131950724382826) (lf 936859785516154954) (lf 121506572230805)) (node (lf 14161633475) (lf 8412724198492798189612) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 125358553464916) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440973) (lf 6051198663690790535176) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2483101701) (lf 954848891969896476) (lf 7969687071156861091852) (lf 2483101701)) (node (lf 125355869642884) (lf 112160655638556) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263322349706) (lf 15033172020) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856929871) (lf 1130525561388253192) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647215) (lf 126452897726516) (lf 8191327227616722354196) (lf 647215)) (node (lf 16040452267) (lf 12214255656) (lf 16040452267) (lf 16040452267)) (node (lf 15101206673) (lf 131953610063926) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 1130507970409906202) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 112157300195339) (lf 8781397864592202580000) (lf 5838659603)) (node (lf 483381) (lf 94565113954348) (lf 483381) (lf 483381)) (node (lf 8120901717) (lf 125357211287616) (lf 8120901717) (lf 8120901717)) (node (lf 3309861) (lf 138001461477438) (lf 3309861) (lf 3309861))) (node (node (lf 2080595991) (lf 1080949679992406044) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 918834384642424884) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714698912) (lf 125358687682646) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490135) (lf 1071931485487022088) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 112159246352424) (lf 7453250294686092181516) (lf 13221798021)) (node (lf 1035927981061849222) (lf 1035913683048022044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 8264979114614571089974) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317723713616) (lf 1130514566540247052) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7600842271574581133446) (lf 963870384875814966) (lf 999889283538255894) (lf 7600842271574581133446)) (node (lf 131954281644176) (lf 963882476215304232) (lf 131954281644176) (lf 131954281644176)) (node (lf 963886882651390098) (lf 963872580879171642) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 137455329968348) (lf 1103489671583268896) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1261056275651919880) (lf 1026938371845161046) (lf 7969876235535350530084) (lf 1261056275651919880)) (node (lf 11732412989545260630046) (lf 8264979109117012951084) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275530) (lf 117661435084876) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375413) (lf 1130514569895690302) (lf 3375413) (lf 3375413))) (node (node (lf 6509830173) (lf 864776894657495068) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 1026922976333217844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007363) (lf 16643981402) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 828752500516749320) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106507) (lf 94567060111404) (lf 7305604288900155785236) (lf 106507)) (node (lf 102816082649251) (lf 1080949679992946716) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731143) (lf 8855355989767643299894) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 1130512368053829652) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 918836587893719098) (lf 909834881834975254) (lf 14027071633)) (node (lf 34638307581975) (lf 117653784674344) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 131953878499386) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 138001058660388) (lf 3227913) (lf 3227913))) (node (node (lf 711654513434574986) (lf 1026943867054456843) (lf 1071957877524906022) (lf 711654513434574986)) (node (lf 12953575609) (lf 8855355984270085161004) (lf 12953575609) (lf 12953575609)) (node (lf 53332690001951) (lf 136353133035596) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 1130534361910591562) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 819740900128636956) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027382921) (lf 12885426228) (lf 14027382921) (lf 14027382921)) (node (lf 13208400242012121219110) (lf 131956697071716) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309935) (lf 7674728314962298044424) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 8191020978444014092300) (lf 1204359)) (node (lf 55528894308389) (lf 7896071240443822080028) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979639883) (lf 1026938369496236084) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 138001058430984) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552966797) (lf 116557292929076) (lf 7969741118750436147220) (lf 112711552966797)) (node (lf 3154468903) (lf 117653515960360) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 8855446061760190873654) (lf 14027448525) (lf 14027448525)) (node (lf 8121147479) (lf 138002265882646) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704687637) (lf 105560230330375) (lf 972878684917268506) (lf 5704687637)) (node (lf 1531963) (lf 16107044904) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068102) (lf 1080969471202115648) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3490073) (lf 1130525563401519142) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682637) (lf 16107044875) (lf 999913478834339920) (lf 121506840682637)) (node (lf 46734412128323) (lf 1026915280154820652) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401457315872) (lf 1080980466318524500) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211601) (lf 8191020976244990836744) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 85771235835932) (lf 7231844329804901122060) (lf 4630618117)) (node (lf 30239724216359) (lf 8486457122796149047324) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 15301640244) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 1130484879725854732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 136348502523956) (lf 747685501624123414) (lf 1302673)) (node (lf 12953444525) (lf 12482723880) (lf 12953444525) (lf 12953444525)) (node (lf 6107603027) (lf 8265006138411358617658) (lf 6107603027) (lf 6107603027)) (node (lf 25233924184) (lf 1130517866014703642) (lf 25233924184) (lf 25233924184))) (node (node (lf 84023517546408279781031942) (lf 963886874261880843) (lf 936849888300892192) (lf 84023517546408279781031942)) (node (lf 532525) (lf 6863008545114027376684) (lf 532525) (lf 532525)) (node (lf 14564384981) (lf 12885770304) (lf 14564384981) (lf 14564384981)) (node (lf 3260711) (lf 138001998348358) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 6862963500321660567580) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 1008906378532012084) (lf 15369609413) (lf 15369609413)) (node (lf 6913040483) (lf 14362165334) (lf 6913040483) (lf 6913040483)) (node (lf 3440987) (lf 7969687068957837836296) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 123154362794024) (lf 972878683977744396) (lf 188423)) (node (lf 162730472685604) (lf 8412724189696705167388) (lf 162730472685604) (lf 162730472685604)) (node (lf 8707854109071898132620) (lf 7822284278442500816950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974511) (lf 134700106694676) (lf 1974511) (lf 1974511))) (node (node (lf 5435957261) (lf 1008906381149601846) (lf 936839987327189014) (lf 5435957261)) (node (lf 3691405347) (lf 1035940071326973992) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522515988) (lf 117660227125306) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 1130514567882424352) (lf 3227907) (lf 3227907))) (node (node (lf 32437539397651) (lf 14362402902) (lf 8191291207615796346916) (lf 32437539397651)) (node (lf 106115691372719) (lf 8855274919476792344620) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 8412724216084984234060) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 1130534361105285182) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919820304) (lf 85767947190300) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13893165251) (lf 1116994970222805044) (lf 13893165251) (lf 13893165251)) (node (lf 195719848542276) (lf 125359358771296) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539301) (lf 7969741112153366380552) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155211) (lf 918828887084204043) (lf 6125039689778361270292) (lf 1155211)) (node (lf 837765199679471754) (lf 94561490010152) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966989007) (lf 8486457137089800208438) (lf 14966989007) (lf 14966989007)) (node (lf 2056439) (lf 1130525562193559572) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 1026922976333217803) (lf 972888576092618774) (lf 1812111379)) (node (lf 101717107957927) (lf 1117010363385823272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 112163071557696) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 1103490771363348516) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 15033171979) (lf 7969876236634862157862) (lf 1286173)) (node (lf 106115624272032) (lf 954857686116761644) (lf 106115624272032) (lf 106115624272032)) (node (lf 12913153249393488019486) (lf 8855401042256591503444) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342661) (lf 1130534362850115672) (lf 3342661) (lf 3342661))) (node (node (lf 2886000675) (lf 819740901202378780) (lf 2886000675) (lf 2886000675)) (node (lf 1712325) (lf 1026932871938015284) (lf 1712325) (lf 1712325)) (node (lf 16040911047) (lf 16107044970) (lf 16040911047) (lf 16040911047)) (node (lf 3457393) (lf 7969930263337716285448) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p38972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4be67338ead030e391297bc6530c1e193a96ad2d51d0606bc74352f59d9a06c474752f384de4bc605c927d0e991d2e40d874aa5df0cdc59e52ed8b52147a975d1f125d3051c74e52e79e5647c479452e58866113c21c8035011d4b8e0ff85f304994b86405873c8def202c37b52df9c5a47c471552dd8c363c6296dc47308ee3c648f88f16a533017c05c9299027d4b661c58462a5af034c1b8444f810a47c42198e55089e3da296ac1b1036e3ab2969c5031b554b46365868b0cfe0714938830b06e14b3e78c85f31ecd4b3640e8700a5973c6c92f8e4aa5933ac475e85f323e23aea932c67324ca1f52963c6351ba54b1602780a0a58720743a652a980c24aa2960c1af030602e404792bf8e12206c37f52bd80a2029295dc07f008a028295cc6cb19e14a563678045008e06a236dc0350dce01c412586f5001e1b6c3c083d8a4bf11ec92f473988e611dc7b346eb8f1602e437587128dcf1ce43a086db0dce1bd43c492948dc31b8495bc70d01714ad605c87090e1a1b6c37086f50f0a4a5694a8070a56702e41ec870d2563202c3c252af8e821f243c452ad80c2018c78b52ab83f209fa954c1ff0495497e03f925ea54f0e1c28383dca54b17cc1ec52a3805609fa950d1f11ed54a7e07d810124da3aca94ec04700e54a6e4058714a5331c54405870ca52f06dc0dd8ea6a52b000c1ec52938c363a7a948c07900f63aca947c04f04594a3603f819b24994a2e022928980ce01ca941c507027d494615c80670602094a394c7f50e513d4692892571ea149d60fe807b08aa113c7b28f7700860e1400852638bde0f7292bc6cb06ee0c041b45251a5123c3492892831e42495c12e928aa4af495c9448f0d1e4207ec030925100fe4a0c93a86cb055e0a2c799807b053e4a34931837106da0bd41bb82490e7a202c923870d01ae119405c5263a4ea49441458f33053e01ec03086cb039a3e0492580b90e1a1b8439e925305ea498a946d25124aa3bb494180e1251738ec02291daa4c7498c1b45289a4a20a4c93a5287832249ea928d251018a4a1a928d27524aa3bb4366925105363aac0a3814125114a1e15786cb250d4a267408e3b00a647da943d26306d94a1640e8724a4a3397493a92551dda037492882af00ee0a04365828904fe3c34015802f007a49b47628183011a1bfc36d872324c60db406981cd086e3e047558f770202154c0b55283a4ea1b2c05f80c1058a0db28e9c43923e211442278f6d1eca3dec0318469070649fc7c084850b1a16442c984ff23a54a0640d8780a4ff11a403181bb01721c2438686db0dc21e743c284990ade0f5a93ec81d0e1549560e29254a4eb49d47a8527b8d9649e60408178a49f493c0c1807f1cb949de1578370a48f1a2c33f80670616491a93ac6cb055e0ddc1b69273817e0b32938c6cb038a0de41b6526f81ce01ca936c1c9247949ae38b92698fea1cfa933c2af06d949964108802a4c70ddc7a842378d96020c11b526181ca3dea92fc44f0865478604291e0a4bb1b9c3a0525b808a01ca3f5c81f0fd549663a080b90dce1c4211bc2b504f508be1178019046d495e9288eed035a495636582af06f60db2929c1ff049149460d88eaaa49f05fc0c081831d023974926c04d0141492e23a847124933db48f88f76a48f1b2c06580cd06e1491610082528fff019c15c820104a91bbe37787fe8ddb204437687fd0cb1490e00d802f045948fe36786890cee48fa920c0ef00e548fe1e084f4a47b1b2c91dc08102f90dae244859086d30dac06883688ecf1a641de856509e91bce3798766a4731a642a086c8a46f082c1068692a41b15a4906523584864382919c4df24631eb435e86f18de2205a917c09708c548b64078759903e1d62915c6ad0d2a0c443645229a3ca00c2913c59f097a1f3c3d484de8ec320843b052258f4e207c3e65223867a2cca910c4bf09bd487e09e82fa900f201c33947a990261ea238fc6f10e3d48763d287bb90421eea90dc0f5059948660f585baa42f1e943d8c8210f614856365832f06620ba413c5213a41e1a4a908c2cb0586035a907c02b005a176a906c1e7012e069a905c6a70a5e04f428552098d0e19e48e25207856609e2902c5650c560f1c22c5203875600443bc881b0db1480635c859d23ff204440987cea3fb12f426e51fb840a080c19951f9865e0ccc0418203056a09e28fbc06523eb03c403951f3820a04a2217c391085d47c60428483072210da8f7c129005608ca199c6cb066547b606180d303e147ae3c391e98fea1c5a8f3c0c9019e00c28f2c205040e1a4a8f1c0851c6e47862428436a3bf158422f50b188fe477a836d0b720da141485851df838e16228eec0ef23b7019403941f78ac2118a0f9c1f7017e07ca8ecc62f0dad475e3658cf4a3ab03d41be82d4a3a70f5c24c91d18f02194640d879c8a430ac4328442f810a120c217451b8a421a0c28d45af8b5e1b5a8e7ce2d0aa638da2d3c1c703e2169c36b458b87d6146a2c3c58b01a6161a8e6c1c70b5a11fc2c651cb8d4214e435e51c98c5e471e344867b238b15a436b4621883a18828e1c6bb0bc2470640787d7903e1f5a8dfc6890cf618bc8dec5610dad46ee20e855ca373129425b80d6a36f1a7c29886bca36b042c0bb51b38d421af28d8c4cf09a200c28d7c2090566096a8d6c56f098a155a8d5c24304bd) (ReplayFast.packedGroup 6 0x1f243fb870f0fea1dbc384881b0f3a034c06880cb272e3a2c10082550bde4e84755864f0caa198475093a38b3212729d0c1ad017e0344321939f86aa19549ccc37305a94e5e0e58ea72736072474b82391d1a4d9474782a103863a1c07081ad00ba01ec05c870f0fea1dbc99180d3017e034406286cd0d9608549558eab0c360d5474f8373086610dc166802d0536027c0bd52ab81a6034439fc6010ca508e699181c3039607240d680d1018a0174345867f0d9608e418793990e7e3a1c74b8ea701c20a949cd939f274202e472087090e161c3401a881b103a202c37f86dd0e7a4aac12e8e8b04fa3a3c0ff93a302f605fc046826918b94aae06880c50d96494c12492ab1d1d4e2e06880c50d96494c12492ab1d994b6623c924a8e7f1cfc9cc81c90d1619fc11c830f156d1cfe99181c904ba1cfc96c93ab1df54b6606880bf0e7e0b540e1825d27524e640e4868b0cfe08e4187932303964e2c03d81ff2766186c96c939726763c229d9c1c3028e4ec632f8eeca5b3070c12e93a92646034406981cb27320724345867f04720c3c05f873f05aa4e2c0ff807b018a1b3c366861b272e3dd421984370cca4b629cbc2a52732070c0d6805d08f202e4386880b0e7a09342f98147271b3b7c8f88edca7171b3c9d6938b04fa4ecc798538b8d9e3c2433293b11e0d1cfe0e1825d27524e640e4868b0cfe08e418781cb035a034c06880c500ba1b2c1b99397054a1cfc9d6938b1de63c249b9827f1c9207e403b938ca717070c0e586cf04fa3cc49c593b38cca3cb49d8c5b70b32328a9c5c27d035a034c05f80d105a2193c1498f331c9a11e403b938aa75f1fd43b753ad9d9a09f476453a9817e034407080db01c63b247228ee305264e2633282d08e7f0a949cc9323039606b406980d100ba4e2439f5399a7324ea29d5c27d1e4a034c05f80d1018a1b3c36682d52676197c3328f5f0c363d5c21992d9086d4ea60e58ea72736072474b82a503863a1c0709323035a034c06880c500ba1b2c9cf80b90e12206c37f93a11c8200d49a48e61020605ec0bf808f011a10e4140843326163a7c747843d0c363a8432e8eaaa74f0dcc9d2c28105994e8e0e18e8701a6031401680fb020610dc0088e611d3e106c0c5808ea743070c7439307029a39829cfc07b00ee3a3c9ced3731c814e6e23884751d3e47c474e53998386072417b937ea72f07240e1937f828e3b5239fc29f03fe01ec387873f017209342f7863b0ca64dfa9cac0d901c2036c0718ead1c863afc1be82930cca0b5a9bfd24b1f014d0e36582af26193cee037806d26fe09749a18ef704fa3c8c14f81ff00ba4ddc76892551e6e3a4c0a1814b1ce23d2479d8eb50386063c93d4f3b837a01ec080840308120fe479d8f451e7e0e0c234927d802202e493e86dca7271f243a95377828e3a4a9b4c65f0c954d0e35b936926ee4e440a3806b26523a5c1bb9342a7233b541bb831ca6ef1adc9bb538f83fe4e361aa876d0ee2202c3e4873d0e22093405c85ef08f2492c1588652a71702e438793898fea1dbc1aa5385a70a3b1213ec20304f94e1e3c283d6a70b0c9c799537786964dda3bec80b0ef94dfe35b8f1326fe4dda9c1c2ab1e1d4e0632f91d4a6ff3a340a3937da4aa3b2a9bdc32706ad4de63b9878aa6ef1a2c33f830f06314dd632f82d4a6e701fc365828b04f54dc615892f6a6df4afc05c428f809e0a3c101822ca6db20749b5c70b0171194605c865109314da61be831ca6cf02e424e86518ca21c229b2c083266909f63658083051209f29a4c14326914cae1bb830ea4a308049285329a6564ca29b1c32702d14d86193826ca6bf0cdc66f535d898a15bc2ac535b8ade377a6e5c6cb1b954d6603392449b9707249334d679b9610746b35357897e1372679c07b04d93116622833719e505e604086cf0d960ab416680bf01d605e49aad23d020606aa9a9c0810d9e1b2c00b8053009e05ec0be81c303554d4619b8cf4a69f0aac13f534d8d964d2e19b833d19894cd63659334a60b020436581790d9e48f408181ab010e4c147309349829a3a1a304c60904654d1e032804724814d16032804723e94d0e363831ca6831e8c99fc7730e0d4cf6757933b81d60a4c1665339866e2852962c07f01d60a4c962533780ca1b3c0d4929524dd4cd610482b304fd4cce9998c130236279a999c119023e2902372c75300221f243725331855a094a3a3c8010e8d4cbe00b8045265b06ac0bd532ba6563a1c0a98e0ca657052c0a48e12a6533a9477381471c694a7605f80cb25394c9e1589302a64b12fc29b92328de31bc43d65245855a49128ffd1ff0b3d4c8e98e91d6a6431b2c1bb8368a63f180c12c47bd903e1ef298ec33718914c6e2cf91ff0d7920464098810a6331c4405c47a7903e1e9a98bc4371ead4c5613f8f24a6230dcc98891d6a6270184365925304924aac7595311996a0d3469f530f9eae11cc7af530b81021b2c985530d83920dc2985c27d04f600ac068923ca613070c943530781021b2c081819502f54a36074928ca60b051c0a18e67250e38fa981c4810cbb197432753019d66186c75e51cfa39e383a97fc10125314a7e24080d6a507017c7988f29253e06fc94152fd870e004295dc0e725754bee081926c937f0cdc4df52f9817e03149264e63a5f2398c71f81811c85398e0c581831cc5)) (q (ReplayFast.packedGroup 6 0xa9406880c500ba1b2c9e583271d5a09240fc81fb04fe3bcc72692c503c231b2756c1ad1d593bde17b88cd24a60a941a58239035a01749c681cf1dee07ec7568248a71b06b417b82a5119a494c02e81c727161d0439e87c910161bec3b68351064e4eb401b8070a62711cc23b938ca4a70a9411c81ad01a203149898ead8e7a202c3b68354919b0bdc1528239035a034c02e825d24a63ab42bc8eb51d5e0df413e9395119a4e3c759525384ba0bdc3659253275a0c9c62e525384ba0bdc77bd3cb064e3b9c1be8c6c9dcf3c8c13e8ef68c0b4f1c0a3823901a24e443028ee71daa3adc03c925304ba3cdc1be93aaa4a73b9c0a38ed5278e03449c886050ae23cdc1be92531ebe4ea606980d125ed494e11c8eb700f24c540d680d100ba0a9c23c925304961d043e487110f1202e49e980db1eae39442a993731a3a49a630d8f24a4a717cc7aa91f11eae154c5634ee781a2051c9c88605278e08e49688ead1dce494c1bb8ed09dcf08e4756810100f206b405f80d104ba3b449d6932106ee3b9a2b8c147047203442b8939124d23adc9688eaca723071c0e68ed4a4d3040403c857106e64f1c0a381ad017e0344365860524d209749d592d106d23b449d68ee785ea0b549d4829f276211e494c85031dce1b1c9c853ab835a02fc068805d262a3bec16682d504fa4cec32f93ab05023c947288f5f053e036c23c92f2a4d303440a385710c0a0dcc9e380d3018a1b3c36686cb24a649a414f82a71e4a3d7c13f93730c9e00bc7288661086e3d6422f8f57087a154c56c5269a62a040403c81ad01a6034402e92691eb2038c23580b90e121c2c386881b103a202c37a86dd0e4a1e3439e824b0bde194c7af85f31eaa47c47ab855302d605fc9e8800300e14f4605f80c500ba00442118033006a10e40518e50a4d34c54080805d27a2092c3a087c90f124f4c7ab855324d14f4e06980c523e210dc7aa83810a0e11d41ee53d181a603442f786531ebe17cc1fa8f54a4d301e40d6872b068205aa402c81f100a19ca929c101278e051c06980d100ba1b3c36686cb25a20da417a92531dbe154c934829f054e3b3477693730c9e39143308ee308be10f456c526980ba04049298edf08e201e40d6806b27161d043e487110e3202e409f80e32652141c77183f31db9494e0d680d301a2031436591f1086e3b74017850704fe04fc7668717053e49a492946059eba4b44774457186e64f1c0a382390d1619fc1a582f7061e325c98885710af2181455b8079054a06b405f80d100ba097478482cd05aa09f499d865f050219947988e5b1f023de40ff832701b611b4978826c8c0b0bdc152806b038e181499453cf83fe0c9c328c28104d918160e3810100f202fc06886051dba194477193cd8cca0b52328c1ad017e034402e80e308d202e494c870909fe206c2c3879d0b26127432a82d48c0b071c03c81ad00ba47c42888edf0b0e107c20e85930b523b8c07186508af33b0c0e38eac8ae34c4417b8c97054a0d2c1b982390ada073c2b88239035a0344062805d0d9a23d49e785030a0e15bc2bc8ec11d76328c8f893cd0b623af405c841d0e1a31ec40591df0e7a181498953cf91ea15b411c81ad00ba1b3c33f86cd0d12324428e852323e23af4238841d18f64f3405c92990e1a002c405873d0492181423083eb08bd4f3611c80e307e63afa2b8c34b047215b40e78c97035a19fc34480790202154c9e581631406078c651856f0ae2324494c851d0a46038c8f883f31edd4f2e3658c5ca78f051c11c80d301a20314345867f0d961a247588ecb25a2071c1878f151e3e4f1c9e485531e3247c421b8f170a4600bc283827f1e1e0c9c66f53c98d96325c1a68ce6a78f051c76581c71e3e03449688f150d1619fc18782391d621b2c34493c71e1e0c9c62e8ce70aa63c6409e91f10a46337a9e3c1471d96071c78f80d104723ac406980c50d9609fc01784371e32154c69193bf86fa3c4a9dcc32706a14c5606880c50d9607e40ff9314a72f13fc2c98586a67b00d499e53498bde194a99ec1830119492e799827d1e19181611c80d104ba4cf211cc1c304724e5c9df93970386072c06980d1018a4d949e38955269211c423c846b08ea492c329864f0c0a3da47b384ab08652556367867f0d1201ec03b807d1d9a393479592e723e2497c28385230b6e3cb42cc8954a6934d949cb81c32692051c7665349a72e070c0e481ad018a017436593b92692051c76a93cb1cce0a8401a8103017205ec384817f10361bfc0468281050a4f2476453b981b64ee29e5ce45260e399a9dcd3230386034c06880e101c63b8c722925f27723b7a9e4c20126a608b29e3d3970386072c9e2c1471dd14f0e06980d108de11cc7b58f812783181432953bf828e3b2a9dec6530c9e18143308f68a7770aa479953b98c36197477653b781a6031402e8f0323e210dc78083810a0e0f5a931c0d301a2032c0628f5723e210dc7aa802f0702141c931825aa76b051c76f53a18a0e337a9cbc2392646070c0e581c9035a01747468e871d2e3a9c9b280e127363a3c03d82a101721c344058785272e0bd49da8e9f0c364e829dac0d301a2032c062805d23e210dc74e802f0702096c2f783d8a76717bc12a53a1a5563aaa9cbc1cb1d4e4e6c0e48e9704723a349b28e8f0542070c74380e1035a017403d80b90e22) (q (ReplayFast.packedGroup 6 0x8e42b8936525224f640d6805d27364eec05c8e7506a21c3c3fa876f03e60dcc1a953db8d1219fc1e885230d963a3c9d08f308c1b1a2c33f8201248a0954184837d23aa183418e4e75a7b24e6c2b880d301a2032c06293ed1cc74f6c21b43518ae24d947318351047215c49b2929127b206b402e939b277602e4385881d0e9a1c9419393f902d1398e9f18ecc86a308e42b8936525224f640d6805d27364eec05c870b103a1d3439280bf01a2032c062817f06a24ffc7319401064e4e9c0b7800b01fe09b473a828100a20282a00cecd030239b29ffc351047215c49b2929127b206b402e939b277602e4385881d0e9a1c949ff832702de4fe6006800b04da0a049fc53ff82fe4e6411c857126ca4a449ec81ad00ba4e6c9dd80b90e12206c3ce80bf018a3cb476681831c9a0134051843903ae1262733c43909310d462b8936504724a449cd93bb27b206b402e80b90e1620743a681630e1e1fd43b7835127fe05fca0094051d0e050c73354058302051c7305401847215c49b292912806051c7228ecd28023b22a01ce8f1c823a2ca00d2f90ca307f432853ff83063b3476481fd050a09b29fec59919d14fee06980bf018a10cc0518e570aa6396a9eec57126ca4e6c9dd93d904724a440d680bf01a2032c02a804d1c9a4e9c7294609871610da1a8c17f0ae24d949dd8239035a02fc06880cb04024b1412a82531cc60bd4029835106e6182416a5399847215c49b2929127b206b402e939b277602e438787f50f8e4f749f693991e564f7c9f35399a7364f749f682390ae24d9494893d9035a01749dd80b90e1620743a68327273209b414093faa7334e6c9ee93ed064e08e42b8936525224f640d6805d277602e438787f50ede02fc06880cb03f24d949dd825305ea19949cc8350a7f702fc0689388a7f308e42b8936525224f640d6805d27364eec05c870f0fea1dbc386880b0f0a02fc06880cb07b24fde2f793f584b20b3417a837306a14e9e02e80b90e1e1fd43b7870d10161e14385881d0e9a0e0c1ec85ef04aa09640fc82f504da4e9c1a853f3803209529f8cea71cfe396c080818702d14fbe344856d0cfe0f4429186cb19ce337c2a985071d3d4fb62b8936504724fae99193011d894fa630d8428a7c715c49b293e2a7cf15c49b293e59d9a4f8e0a38e8ea7c3154c52e53df835a071c7478f310a0e154c2c053bb85424eea9eed3d9273608e42b89365252206b406980d10196031402e843727be3ccc15493dca7bf4f6411c857126ca4a440d680d10196017415093dd81724f6e386880b0f0a0e04017805d27660f629ecd39b08ee11d47c081c727af3bb40a38eaaa7ab10dc79553678b324d9a9e9d3911eba071477453d1a4ae3a4a9e5c61b04e609c4005834702d14f1e1508327001a003c0b7842104e54ee60178252a56b017495a531388e64c4c23c8477038e4a829c6d1f11ee9498e0d6938d01721c3440587851eae498c8f882f51eaa4ec62839298a62f15c49b28f2504724a4406980c500ba00dc0fe801104de0e0430d93168e731ce47b6846f1eed4eae38480b8a73b497c7ab539ba55615c29cac0e30cc23b8a9c7c32719c14e3623884751eae4e2e8f88f54a67b4cf415382a91e294cf679082a51ebd4a869508f74a5d71c2440d86f500e14b4679783f31e593bde1918ce68e0b3cac2a98dd08c0b186c67245718c0a15c411c81ad01a2031402e86cb1d063a3475380791d5a4e6c3828e8f04fe00bc1018e8b04ba3bdc75582a725a2494c06d939ca5a3034c065867f0d1217bc2f98e9d07d20fe428e4ef78ae208e474186051d4e031406986cb01a21c14747827f005e10dc74f85531d1a080c745825d27363ab403c81ad00ba1b3c329864f0bde3bdc92982a51d2e4b443308e871d4216dc2cc8b02a4a7496412547058ae21c149d48eaa9def038c3308ea08e0b15c4746829f0c0a3a9c9cd82391d061b2c3828e9f0aa63a6630d832519c91c1675682391d0601e40d680d3018a01748f88433086e3a7421c802d00360e041c585f31d3200e41ec87810f061e1440d881d10161de436e870d0756004405c84d901fe038406d8e611d0e39040cd812a8c0b15c411c868b0cfe1b2c0e6830f1d2e3a0c746860504ba3a2c13e8e8f064e1c141218c5c8e0b15c47468605275208e474181cd1d2e0974745827d1d1e0c9c7568079054a071c74380e1035a017436588cd0e0a33c2466ceab0d0e19fc365827319da1d34303881d23e21c2c74f847301711c16343867f1d56181c30d91f11d3d18162b88e8d039a3a5c0e38e870d1619fc18780d301a2181498893c9119a3ab411c8e8300f20a9407081ad00ba1c143a087c90e2202e420f847725d63a7a382c2a50d9609241a68abe8c0b15c47468ead04723a0c03c81cd1d2e0a940e38e8701c206b406980d100ba1c1412585ef0ca63aac2f98e9d23e23a7c23980b90e121c2c40d881d0dfe1d343028e8f064e186c1394ead81a2031436581f903fe09fc74747058ae208e47418e8d039a3a5c15281ad0e821f2439e880b0eda1c143028e8f064e0d4a466d2f71d55181611c8e8300f2071c74380e101a20314365827b26e60a0499e8e408ae306b4068805d0d1619fc0a393c70ae218141a582a505ee0c3c46692531dee036c75681c72716391439e937310163b343b693b89d5b0d2c11c81cf05ee) (ReplayFast.packedGroup 6 0x3aec8f893c127d902de0af82390ae24d9494881ad01a6034402e80b7084e07140e3818524c602e4385881d0e4a1d343c693b727824dfc0b593a726ed4dfe9db91f127c64dfc9ef92d0a6ff3aac9bf8f5ea7c73a3c9efc101067605ba9dbce9d1e523d549bfc1010ca30c9c0b74427816e057c11c857126ca4a440d680d301a201743658427039a06149cd8651276e47c49f393a70e4a2074385937f01714e9e0b5816d02020c9c74b4651a736109c0e680b702be034c36593e70ca2493c8f8937fa7b64c3a927cf6d1dba1ce42368183089d19469f3939b01a2034c2b8815f084e07340c280b704724d9494881ad017e017405c870b103a1c943a6878d249e19448f892d1020205bc193937ea5a33a5c74f93c727d119467aa83270ca1109e2b89365084e4e9c06880d302be06147a882a30b2f495c7914427a74e15c40af9263016e08e49b29291035a017405c860d0e1e1fd43e3870b103a1e343a68725252206b4213816d02d600342cb83271eaa3d7c8f893e91ead165e38787f50f8e3ca47668f310afa16642cb92d0a4eb0fcc7974427835a02fc062817f24ea493c9ee8f551daa47c40c081831eae39cc728861b009a109c21c80a2a7bb1b2c9edc32719cd493e7768f5f249e0c9c140816f001609b293acecd1e62075c2be47138e2602e205bc15f047215c49b29291035a034c06880cb018a017405b81c5038e39d40c2835124c60c9c05c870b0e1e20743fa87250ede49d48f893c327b604040b453db864e0d041a953c5864e186c1a38270a7873a9c2a98e9ea7733e042a99248a4eb4d941a883271ed6154c7b38357086e0bd49dc40b782be15c406980d1278a07340c280b7276e47c49e09363028e49d29b1ceab08e63a7a989d3651e524f049c84185830a0a841518f5527823d7a0c2d3651e4a3ca49e093ba816f02dc9e281cd02be08e42b89365252206b406980d100ba02e4385881d0e4a1d340c291f127824f9c98981690016040413992931d554c4e9e293e7039a0c9c9cc8ed4830b3a747948f5502024d8a05bc185273602dc93ad3131dd902de2b8936502be4e4411c929101a602fc02e8183016e11b4239844f278502de0c180b702c2058c3659249249e3974233841f082a0a041498f7b19a209c478692750e9e4f6640586dea7234b9c2398f32830b4f140e6857126ca4e6c0c292f9a7764f720c2d3c52736058c0bf815f047215c49b29291035a02fc062805d01721c2c40e87250e9a1e349f3865123e2061477693911dbe4f1c30d842504e210e40458281014e3912328c17f1dba06040c18e771caa4b1497c86511e014f169ec93c51d4d4f662a993b723e24f4676f93c3828e3a7a9dbc15f25d34ba476e53a78ae208e40e7925702be034c06893c11e7d498e06980d124c64b647b593c32719498e32793c10cc23dac2358f689ceb3d547ae91f10aa63d5a1a8d2e70aa63cc20afc2390ae24d9494881ad00ba4e6c9ec815f1d8a3acc73a82a30171079630d8f5682bf0d440af86cb19ce07949d3835127b24e6c11c857126ca4a440d6805d24c64f6c05c537782023a3a931d26306a307949cd83d10ae24d9433f868903a207140e393d31e4a3d7c1a88e970a46141c7ab861b0aa636aa0afc15f03ca4f649cd82390ae24d9494881ad00ba4edc9e880b927be0f4433f86890a46073c9bb8f50a7a3079411c857126ca4a440d6870b103a1c940b5810127a23a5a9dbc1e527b24e6c11c857126ca4a440d6805d276e02e49ed93df839a4f7679282a31ebd4f6e2b893650472073c7a882a327c94ede0f29263274f07349c89399828e3a5a931c5710472073c92b8ed1028e4f642b880d301a2032c0628ea70aa6398c74f4351847215c49b2929127b206b402e81e527363d7c79282a30172034c06880cb018a398a0afc1e527360f4411c857126ca4a4402e867f0d12058c0af835103a207140e393d31d2e148c7928f5f0a0e0a8c6d5861b24c54dde15193179d1e3cc4730c5071b590d461a885710c1b495c9bb8ed086a305fc0f293d9273608e42b89365252206b402e8f251ebe3b541518181030602e47398e510e164b1497c881d1df60a0436e874d262d07969ec939b047215c49b29291035a0344065805d06964eec05c870b0e1a1c3c40e880b0fea1c943a687850f8e39d41a881c70c1207949cc816927b6002c07f810104da3984140860d251a3a2c1428e40a733071c2b8936501a6031402e832727be3a3c7988f2b0a0e10dc1c083d68c131b2c67383271d1e3cc4283858083cb05fc11c857126ca4a449ec81ad00ba4e6c9dd80b91cea0d440e393990e1e1fd43b7870d10161e14385881d0e9a1c94065816327b6079430493a727ba4f8c140826d276e07f474553e381a602fc06286cf0d9a0284053801b00a210dc22c53dd8d1219fc1e885230d964fc49d08e40a74f4d949dd92451ca70bd41ab46098d1219fc1e885230d96021c0c393f1274239820f2c0cb01a202fc0d6857104724d9494893d927364eec02e80b91cea0d440e393db274e4e64386880b0f0a1c2c40e874d0696034c06286cf0d9a18340f293dd28064fec9db828125f2394c304845ea76f08e42b89365252209b413881fd1e1a3c2430d93b683cb032c068857127360d2c11c936525224f640d6805d277602e473a83510c1a02fc366808705364f8c0f282cca7c7)))) (q (q (ReplayFast.packedGroup 6 0x395a7b1c2390aa64b640dd807900ba3dbc0718f63053a02e438787f50ede0aac79592fd27c70abc7ab52fd855a154c97e8f76a76f181c9678cf09ec7154c7b780e304723ddc96c81bb00f202b402e8f6302be3cac15180b90e161c3c40e87f50e9a1dbc9db806727c64ed67ab9255276a4f0a9f1c6cb064e244406b80f527bf3dbc36786cb0b6e4ff476f53b7815a1b2c9db93a7a74e3d5a9dbcf1903fe0a8c0dd8079064e4c7e136833f06a5057e02e86cb01064cd413f8f1904060a9c0af4f638aa63dbc07182391eee4b640dd8079015a017436580cf091e0f447b18f2b054602e438787f50ede4c7c73a93a786da0ddc7a0531f8aa63ddc15181bb064e0d5c17a931f25fb0c9c0dd82a306ae154c78c929785ee4f0a7b1c0c90472154c7bb92d9037601e4056805d0d964cd413f8f1903f2080c1538f0301720974386880b0e7a092417a837127860bdc7ab4239815a4bf411c808523e2121c21984371ed610e41c08f631ef20ac4259c085090e10dc01184b30c9d3d8e158846901c6193c32986550bde126c8e893b284730ac498182b125fa3de411c93a71e624a5c97e8f75276e3d8c7ae53d588ce01741c383d8a76f194c2f7846701c601e402e82a101721c2c386881d10161c943a68785278e4ecc2ff8f6aa76701741ec53a78c9e02b4365808304f609fc01093a18592035a11cd2fd1eea3de411c8f5d0d9602b41b692fd257b0ddc7a64f63a4aa3ba40a393c284734bf42458f6b070e030c064846701c608e403c805d037202dc79882a101721c24385870d10362074405879d0e9a1e141ec85ef0c96195424d8439083a10ec21e82711ec6396c14092bc816f0174365933504fe3c7c10182a5016e3c2297ec2b125f93b66219843708720e0476c539d837601e402e80e308d64e6e05c870910364e563ce849aa5fb4bdc11c85530916121c9f78f66a5d7021421b8023096702142598432a5a711ac071805d093a15bc1ed527180ba07e400781ff07b24ecc78c524d82fe030c0648181030639e49268e56847305940b3823924e20af49698f5ca4e33a9c9698f5d028e3ba49388f4c84730ac411c45718046035a11cc5710472154c9e18f57057a051c76f92711e8108e62a986cb064e08e4010801d00460334067827f27a94b4e03c86cb064e3cc40419335056e49fc13f8f1f1eea07e410182a51e12097401b92d326063de2969c05d01c6119c92980b90bde1c2c329881d09161b7497e8f6a8ae3121c97b44b38966035a11cc55302ca01e4365832704720d440419335056e09fc0fc820324fe3d9c2b8847d0cb949fe3658083056e09fc0178487086d15c602e8f671ede3c64781848b01c611ac152825d0ca617bc9294239864e154c0b1816500f202b402e8475047215c424880f7090249d47958ed1010a10cc06d803501ae10e4047829d26dd15c623a855300f202b436786cd03ca02142438433086e10e41c0838b08c615c40748ed901ae0adc79641e580ba1b2c7958f6f01064cd415b80e303c908e623a855300f2017411c8491090249d47958ecd1da2021421980e1006a10e4960829d0dca193a93ac481056e197211cc4750aa601e405686cf0d9a1b2c11c8085090e10cc21b8439005e0e041c58463010e15c476c8ed1056e09fa76cc07901c649fa2b8c29d01d6035a11cc05d0d963b7c79580e101064cd415b81e584fe3c6410182a502bf3c0c05bc0b904ba00dc97540ad81a2034c11c80b701b6038c0568e431d7e497c32e93ec815b02dc07180db0ae2034c06886cb02be07140e380ad089e07949de8ed924ea3d747ba8f81064e181293ac1e50d96339c76c80d101a615c405b80e3015a4ef40f280db089e057c0e381c50cfe1a241938e971ebe3d5c30d92750a3a4b4c7ad527582be071405b80e3015a3b641938f5907e63d5276cc571016e038c05681e502be071c9b28f291d1e3cc47968ed91b5a140c93a4ed98ae202dc07180ad26ca057c0e38f2d1e5219fc34483f30a39079605b80db01c6034c056844f02be071c0e2857126ca19fc36586891cea0d4476c832703ca3dd49ca851d1ee6140c66f5395815a034c05b80db01c6113c0f28f6f07e63d9a0f2c0ad02be071c05b80db01c63b642a98f6b03ca052c7be41e5816e038c0e383f31ef102b60af81c7038a02dc07180db0ae24d94365939b015a4c5c9ed81e4a6ef3e042838eaa83cb1a2433f83d10a463d7474b8f5f1eb23944283925f03ca36aa98bc6890cfe0f442919316815b1a240af81c70cfe0f4429181c5016e038c06d857126ca3b4476c9263064e4ddc0568426a6ef4ddc9bfce5b24be3de29bbc6cb27414a3e72e925f1ef5109e9f78f74815b15c49b280b701b6038c0af81c71da2071493183271db204049cd80ad04724a4406883870aa63e0472d861b084e3c2496281e12675498e7ae8f591ca2154c9ce4ed9a786390492f8ea09da33cc47268f2d0aa6497c79546e58cc23cb20afc0b701c215c40af92571da1057e05b80e101b639140718ee324be3b7c2b893651d9a057c776861b0d963b543728327070a339476c841908aa3342372c0b701c2036c72280e31dc6497c76f857126ca3b340af8eed0c3602b411c92911daa0c9c7438101084e3b241008293251d109e02e803703fa1b94139415f816e038406980d1272a193a05bc5710472034c068815f016e) (q (ReplayFast.packedGroup 6 0x394c9318f5c9ca73b4403c81b9064e394a768c0db01c64dfa729d1f11f023dac23b82a300ba02e4384881b0e1a202c3c2873d1da2019c38787f50ede1e7405682ad0ae23de49b993b30bde394c12c5373855a02141c0843701864c7a768cf8105463dac02e8f1f03fe17cc12682f71d4d1d0611c83571f021db48f88f6b08ee01e47988ed10e823d740dc93729da30d5c798876d05563b429b9c085055602da3b6c23906ae3e047ba876d01c2036c0718ee91cb63de492a8f5d257a3cc430d832726e60ab433291d51e994dce0718f7907ea3c7c7c086870cfe1b2c7b592d38c0e4b2e2f98ceca57b0aac9b9476d86ae3dd43b68f5d06ae498e05686cb055e4af41b6474180f202b402e86cb01064cd415a8f1f04fe0dc415381f904060bd4784825d04921d043e48711017206bc92a8ee88edb08e41ab8f8108e601e402e81b9055202e4385881d0e4a1d343b693651e62186c19393c504e6002c0b4476d84720d5c7c0847300f206e402e82a901721c2c40e874d1e3e1db4798861b064e07fc139476d86ae08e47c0847300f206e402e82a90172020c385881d0dba1c2440d86ff06ae01e402e86cb05564dcc13d827f1cb60a040fc80350dc34bf40468419084f05840084357847202b421386e10eda0d5c96580e101b6038c93182b926f94b2e11c92d900f206ec37084270eda0d5c76c82a300ba02e4386880b0f0a1c2440d879d015a0ab42b88325254a02b42b891f10d9e1b2c67a93e7251f021402e8e670c6a4a3a733c08500ba399a952cf5924ae3d12947c49d093615bc21c83d7070210d21abc1bb00f20c9c15683570d9601bc55f43578542099c1ab5245895a035a733d3b307b60e042b78e6708690d5e96c805d01721c443e487f70e1e1fd43b78067254a0d5c1a982f506e64a3c03386cd0c86195416a80eb248a0a6c16752a5815a15c496c805d01721c3c3fa876f00ce47c47b68f7b06ae0d4c17a83731ebe4a3e2f782589ebf017405c870d10161e14384881b0f3a02149d992d30702195421b8f0d81860b523b6c6e1084e08e43b68f0d1ebe036c07182af24c53d7e11c84270dc21db4786808501aa10dc1c0829d25b206ec03c805d01721c344058785055e08e476c805d1cea4a9478a4f0d810a03542198439053a19fc8f886870c0e4b640dd807900ba1b2c1938f0d0172036c071844f251e33c42f992ca9e1b0a7433f86870c0e06ec365870f0fea1dbc786835719e233d431a8cf7273a2afc12186651e353c3638787f50ede19fc34386071ebe3c823b6c427015a1db478680e101b6038c931937d8ae249547714f0d84724b6403c81bb0dc21db476c82a300ba02e4386880b0e7a1c2440d879d0cfe109c8f886870c0e02b436786cb0ae23c341928cf119ea18d49be93e79eaa495476e85b727f94df62f993a326fa3c5279fcf5506da0ddc79f4f0d9e1a3da2975c0ad0d96474e8e98f14a5070bd41b84571810a15c2786c2a3015a01743658f1b1eb207fc2f9837105ea09323b6c2390cfe109c8f886870c0e1b840dd8079015a1b2c19382a1250633c467a863519ee4bac3b680e31e191db696c805d01721c24387881b0fea1e743b7835706a60dcc3b652eb88f64baa3b6c6cb19ea19fc8f886870c0e33c431a8cf7121a021405686cf0d9a1db4219843701ae4bac9f1c38b01d6118a3b6c6cb0cfe47c4343860719e24b64061847b0eda17cc9f18f1a8edb1b2c3b68f16a7c71b2c67a8635015a17cc24e93a30b2607d47655283a506036c071928ea5073c84150867f23e21a1c30392d900ba02e438787f50ede3d7a2b8c47b01f215c421b4f5f8d9633c41ab876d84862afa370c76d0dc24d94792925527c91b8637082ab0dc208e43b68ed9084e02b43658ed11ebe4cf415391d386da0ddc7894f5f810a1b2c13f802f086a10e4101827b050247c496c81bb00f2017405c870910361bfc8e94f0d9e3617cc7b44ed99ea23d7a370c76d084e47c411c92d9037601e402e8f331e1e3c941538f0d1da21b8476c4f0d8eda0abc7924ed98e2a02b4365837105ea4a0c747476d8eda0ab43b682ab04723c34799476d884e021411c92d9037601e402e8ed10eda019c9b28351277602e476c847b1cc53b669b293bb010a3cb49da80c31db14ed69b28f2d25b201e40dd805d277602e438787f50ede1c2440d879d06464c7e9b293bb06a60dcc16a860f00ce021412c825505ea00bc1aa843506e610e416a865509353b4604280ad0d96036406d80e31da209fc01080d708f64dcc72c476d84720d2c99e842723e2021496c81bb00f2017436580b90e12206c37f876d1e1a09ec13f8281005e080c21a843923a74dcc8e992fd806a024294bc63514e9474e7258e551c9217cc7b1c25d25693c3611c867f084e47c434386070d960d4478785f3064633c23b6c08500f202b43658f3304f609fc140802f040610d4786843923a600dc0488e5c884f154c21393e3084e0ab411c85531ec63cac1938427053a4b640dd807900ba3c640ff92fd01724a5c02e83570eda202c39e806f04914bf62a98f1903fe0c9c0dd80790e161c3c40e87f50e9a1dbc98f4f638556109e7b18553015a4bf421393b51e561b2c1938911121a03e406b44278aa64bf47958f63276a11f47b38327084d4ede7bb86870cfe1b2c9db52fd8472154c7bb92d9037601e40af80db26e6) (ReplayFast.packedGroup 6 0x109e2278239091a3b6424284651c9a109c7254701889e08e42468ed9090a11947958f19084f0a9c21344b3806a0e1c21e808f0e061c04405881d0f0a1e7c99a444f847202b4345867f0d960d2c25980d901c2036c0719391064e4fdc03f92d327fe4ff42279401239a3b7c7659371061e3a1c776940585ee500e30d8c5aa8034ffc1a5868b0cfe1b2c7b78ea11e360c3c17b937118b6186c7bd53ff88fe12247b452d3847212cc07080db01c64fdc03f9391064e0364056806b07a24b4c2c693fd276e497c2198ee308a216ac20853fd80ce4ff2969c239090a4b4a9fbce59239a39129dbc3d10d0e19fc36593710c0e4edc8e68edf1dda3b2c30d92caa76f3dbc7bd861b0dc14e4698191cd1d9a4af472253039cb24af479652e59e664af472e52d38966038c06d82390d9611fc9cb8f6f1cb24af47968327249f186c67a49078e4a1d3498146e187a21a1c33f86cb25a63c6a259c4b3064e1b8448392e5047212149b8848523e2104c0ad86cf0d964924236844f1ed2021c8e6924f034e286a972c90704721b8423b846925ca12149b852e5810a08e424280ad0b1a10cc2548f7a920f08e405686e1090a16342c884ff010a10dc1c084b3054206e403c805d01721c3440587852722241c9f68f73810a10dc1c5802308661b34156857101ae03ac0fb49078dc2021411c8485086e0e2c8f880ad0b1a10cc21c83810b2213fc25982a100f206e402e80b90e12206c3ce870d10161e149c88f6100721c2c40e86dd0dfe164c0ff801102c2126497246e1847202b437084650b224edc4838f670a223dcc74f53c185764f029f9c2f718b9241e11c84b30dc24edc05684650b1a0c9c365847308ce105420f8cd1120e242c9fb93f31ef612c49fec2ad01ad4fce15d93f2a7ef1b2c232834b0d1619fc9b88eab1e420bdc1878c5aa7e7193c32984af0bfe3da29dbc3d108de11a439c93271edd1b8625982a1037208e403c80ad00ba02e4385881d0e4a1d3437093b726063d9c2448e9f0b2214447b9c14b1ee54ede370823924e24fbc39f93b6a7df02b493885911eda3aac288814b1efd4f2e15693bd0c9e195424e53b7847202b4938859109fe12cc150832727da1d0475582b1276d1d060dc80790e814ede938834b015a1a2c33f86cb25ee3db403493e7061e3aac17b88caa4e312242468f6c8dc312cc15080790372017405c870d10161e14385881d064e08e405686e10b2213fc1eb874d0e4a01e4006800f02d249361a3826c8dc312cc15080790372017405c870b103a1c943a686e126064edc033870d10161e14193823901aa11fc7b7927104da0a0406180d500ce01e40dc805d01721c3c3fa876f0e1a202c3c2870b103a1c94384881b0f3a49349fb93b2a49b030c06a8079001a05a40bf924d05a23b7c32a93f323d94ede370863307a212cc15080790372017405c870b103a1d343928327276e4c0e19382a1037201e49e5473f85761cfa370c4b3054201e40dc805d01721c2440d879d047202b49f782ad0dc23ddc246864f2606163432a8f6f27e7164c24e46e180ce12cc15080790372017405c870d10161e14385881d0e9a1c94384881b0f3a0c9c11c80ad0d964f1c37093d5266a0f5c2f78439083a10f427f93f3121609c42c88281018612340528e5ca7df08e49f7876d1eed4fbe25982a100f206e402e80b90e1a202c3c2870b103a1d34392870910361e741938239278e1b84056805d266a0f5c20e84ff04e616440ff848d1e411b86056805d0dc24e5e23f848d1ef54cd602e83d7272e1262259c1b9047201e43659335010a121421b802f09664d3c0428485015a1634219841325ce11a42548f2c896712140428437005e1b2c9a784b2a72301741eb44b3815a12142c68593010a10dc1c084330872104c02e92e727e21e043c2881b10161e74386849901723cb414e84b327754cd611c80ad0eda4cd49f784770e724e44034808305564f9a9f7d335055206e411c8079015a017405c87090e1a1c3c40d880b0fea1e743c2876f27de4d94795939f1e52122474785910a224fee0a58f2ea73f0e1c9cf93f0a7f312749cb83d6a7e302b402e86e0a73f0ab41c3936500ce0aa402e80c308fe3cb49ea83d70bde13fc2c3859304b2127417a939e86ab0dcc1aa53efa66a0aa40dc8239084e4dca9f6c0ad1e2e122474685910a22052c78e46e18b2213fc1eb4427810601e402e80b9047202b436582ab04fa4af413d827f050200840fc842727ce1b847b353e78d9e12242c8858d01ae144407c8e4981ea16ea370c70b103a1b74384881b0dfe01e402e8f011caa00dc370442780f2017405c870b103a1b74384881b0dfe392401b93c51e32392c1c38426a78b01742f9825d24a53926385881d0dba1c2440d86ff00f201747818e49070e00d4213c42701194dce15480790372017405c870d10161e140568f2b1e1e4e74794848926e63a3a9cec0ad00ba0e1c2f983dd27aa13fc796937f88fe164299ac2390eda3ddc99a84671ef63aac8e681471dd94cd67998083266a0d2c99e81b900f2017493a80b8a6e7164408082f709fe4a6293ac70d10161cf47998083266a3c841a5933d00ba492c12e81fb04920bdc7554ed19da23d9c794846724ea3da2768c46f08d23cac93a8f6e83cb3cac93a81e48edb12349b8474182020d5e17b9298847308e41ab876d0e82))) (q (ReplayFast.packedGroup 6 0xe141f78f529def06bc77b51d79eea3cc421192bd087a396a77bc6cb1ded3d961be81ee9ec3124436785b7275a075c6e44f01835e1b2c78b8ce7064e3ca413e8f0104ba2c12304c2a50186032403c8439087610f47b08e55257a014479493cf014910a60dc807900ba000c9e380711e52097413e8f00816f06bc343867f07a202dc9b8860708523c547248ed8885302dc9b8933d08d206bc03c80ad00ba06e405c870d0e1e202c3fa87850f8e1e2c21480f51eca021421b802301ae0aac3044f658e1a202c3c2870b103a1e3433f83d10d0e181c23481af00f2475c9d98f65259e17cc2119283a7d210f47bfcf0f257a392a7b2c469035e19fc1e886870c0e475c385881d0f1a01e47c08f770a02108c7bf843b08063d928ebc3d31ba110a602e846907a24dc4386880b0f0a1e2c385881d0f1a1c94384881b0f3a06e433f86870c0e06bc9418429010a10cc21b84390702126c96393b28853124436785b708d20f440d7807923ae4ecc96785f308523c7c765863527454a0e24886cf0b6e06bc3658f811dda49d42cc938ea3af06bc03c800d070e0f4c0b58edf03ae37123c5c3d107ae0f6c1c083871e7e4b3c7bb40b787a206bc343867f016e3d7478a81bb0f163b64745c6071c9317cc6e8478b81aa11a40d7807900ba121c7ab8387089e0c949ea444f8f061e1440e880b0f1a1c3421180b9087a0a7c0f2ce51257a3c9205bc46907a2124403c805d0372079499e848f0172113c03c81b900ba02e438787f50f8e035406481af0d9618249bb80b704fa09fc2838e8b03f24f14746444f8e1a202c3c2870b103a1c94384881b0f3a06e406180c908d206bc03c80ad00ba0f5c1ed8381001a10d40b7816b08720c9c0bf849924ea164c0eb85f303e23b2a0f2c1b908d201e402e81e5089e02e41528f1f0a0e3a320f2c48703720354064846900f2017436584b301720a8415281e51e1e0e1c95e827b07ae392c140878b087a4cfc97e44b380ba1c2c386881d10161c943c2823907ad113e24380d508d21c2c386881d10161c943c2823927660c962f79368847306e40d78079001a0e1c0b7832703c906be05686cb0472113c0d780d901c2036c071842727ee0abc92a836d00fe3b8c1bb847f096506be72481af047202b4192858d0b22113c0358a1523ae491e2d49328a3af1b3c7b485110b75474e05691d29c93113c1928239015a16442c681af23ae1cfc76c846d26ca124427f80790d9e1b2c1568e4906e2495417a87810b7614447948e9d05464bfa8ebc0ad1c92474e345867f0d964746157836d06e23d061bb830a9c9306bc11c80ad064a16442278e459eaa144474b814b1eb51c0625484328cc30e041c38f3f1edd109e7ac91cd1da906be1e88239015a0c942c68591089e01e402e867f0d12109c7b981af142a198476c87390dc20a8c3c080b90e024bb47b7478182b64b52380c38709fe0174386880b270d1b869b2858d0b2219fc34492ed1e591986156864f0cc24a920d7c427055a02b411c83250b1a3dcc9b285930b2213fc227807900ba1b2c23486e11db21c047ab8f2b24aa0dc41518edf05ea06bc97f8e9e8e03113c02e8325047202b42c884ff0b1a164c21382ad0dc23b64234849100f21b3c365838707ae1e043c2881b10161e743868499087a107438080b902ca242c9fe85431c911c069b282a31c9a267407593fc8dc311a432786530caa17bc3804427864a113c11c8079015a01749b88ed908ee109c722842d0f0a202c38680b9035e1b8450a8edf1daa0abc9be4a15a39a49547ac46e1889e0c949b88ed908ee01e405684271c8a017411c842d0f0a202c38680b902ba05940d7878110361bfc0ad86cf0d96104c9db9391010e00d4047841d0dc228548e681a6885b11dc1e880ad0b2213fc02e842d07020e1c79f92cf07b53cfe04284369c8b1b2c14e82a3054e4cf41b68f0f1e360ddc04180f90967491c06b442d88ee4fc2213c44f064a4dc476c8477047202b42c685930b2213fc03c805d096610b421385f31c8a3c541519255017206bc765442780ba0c9411c80ad0b2213fc2c68593089e0f449b88ed9096610b423b867f0d0e181c03c8427257139161e886cb259e17cc04284371e1e00bc9a7470187b6474424e442d88ee0f44384870d1036202c3ce878509320f5c1ed8439070210b496744b3889e0c949b88ed908ee08e4056858d0b26164427f807900ba0e1c1eb87810f0a206c405879d0e1a126420e91d7084f059405c829d054e4baa192c0ad01aa1b2c227823909123cfc05680d50d96113c11c847f064a3d641b683771e890c962278239090a12cc1928f5724ae3d02192c325089e08e42468ed9084e165e365924e864b0c9421344b3889e08e4213848501aa02b436584b3274e08e4246867f09121a1c303844f1db2035405686cb0c3633b42f991d28967113c11c848d1db2109c151848508ca035403c80ad00ba1b2c0b280b90e1a202c3c2873d25d607fc2f993d5049a4a0c7ab4427889e109c9b285971e49109e2278239091a3b64242848908fe119403c805d0d0e19fc30384b325a61c0421392bd1e4a3c3c92a82a7273a4bd43754427889e39442139255035e3912380c6cf0d9a021c21e845f0e014b4e96792b88e031b2c66944b3889e08e423280d500f202b4365816502c61c042598427257a3c941b683771e45) (q (ReplayFast.packedGroup 6 0x12147ab8387258d3a2e001936504724be403c805d01721c3c3fa876f0e1a202c3c2870b103a1d34392873301860ab403381af1d160c9c0b7800d00164ecc13685ef05024fd2745d3651e6212143c5c70f0fea1dbc386880b0f0a1c2440d879d26ca49d49cf8f2a8e6708e40d787330ada0f4433f86890a46398474b473389220f442b6848f018606bc36593db0922000c15693b48473000c9b281af00f20174246848b0cba08e47aa8f2902db0c9c15080b90e162074392874d02da05bc005924c8cbb06e40dd8f5c8967124436781d10b3216dc6e442398472000c9b28f231e6e06bc9ee4239890e12340618003055a4d9403c805d0cba08e405c84b306fa4dd2259ced505423b3211cc65d00060ab405687090472206c2f7879d0c96195424e859309660df40fa44b39daa3ba4743850709651976248800326ca06bc03c805d0d9e07442db865d017237242cc8f5d05423cc232ec003055a1c2440d879d047217bc32586552746051c75342398e1a202c3c2870b103a1c949ea93b304723d5a001c0ad0d1619fc36591d10005109e30d8f2282bf10b47a240b78b323722001c1af016e000c7ac815f08ca10b4987865d2715057e05b800302be3d749cc842682bf02dc0018f5901f206bc05686cb0376057c2168ed90cba3d5403491f11eae1c0406b82ab1d323c92380c08324d225aa32eced925423c52216c2b10cb9057e05b80031eb23c5403c805d08f611f42408f571eaa4cf476c83870be64aca001c0b7035e02b4345867f000611940af9371085a10a48f8830f26c64fbc96d860985ee325a214c465015a163439c84291ed110b623280ad0b1a0f4423b87391ef610a6042870082bf11940af92d91f0211dc239938d25e9057e2329370800706e405b807900ba000c0af9371267a02e4386880b0f0a10a421693ed000602dc0af80ad26e24cf42c6859109fe01ac3a08ea1239a491a214c0ad0b2213fc02e878b27dd057e0d786870cfe11fc244848d272e4ffc7458f1a800702dc0d780ad0d9610a40018f1b01f2339c4b7897301ae0c9c9c14003837201e402e80b708524dc499e80b90e1e1fd43e3870b103a1e34384881b0dea06bc365860907a21ccc9ed91f107a201a40dc8079015a3c0400192e70556057a780cf791e62160607c8f64800701a40dc81af015a16044b9857d1e02035c1558f2d0b2613fc0d780790006108c21c83f309723cbc30b852d1bad3c060ad86cf01f203ac07a93031dc6069c722c18327c1000e034805d0702000c1f480710c223cec6eb4733837201e402e80b90e1620743c6874d0e4a06bc3658f7b24ea492407c832703fe4f1c21188fd02da09b421c808b02fe0a040538e5c8c134cf40d780ad0d0e19fc30392f51c921c2c40e874d0e4a06e40d780790c1110a60dc80b7035e01e402e86cb01920354214933d01721c2440d86ff0e663914780847d1e36339c1938f2d260609f413f827b006a3c1c00c802b03f20a0412e8225011a04640bf81291cf539160dc807900ba02e438787f50f8e06bc343867f07a2181c7228f1f1e36160428084091e3939160d78e49037201e402e80b90e1620743a68725035e182693a832703fe49340b6442981aa06e405b807900ba121c240848b1ede3c6c7b48387054a02e4386880b0f0a0c941ec40b78c1210a478a80b7035e02b4941859126e23b6472292a18d0e19fc1e88e8aa50706bc03c8489091a12147aa8ed91eae17cc1c393d5258e1e0c8ebc81d0f1910a6214860988ca11a4236846726e24922214c1b9016e12440d78079015a017436786090b22163427f9371267a02e4385870d103a202c392874d0f1a1e14671842927de4fb403491f10a221d0496885bb26e603d47b2c0830556035a214c0ad0b2213fc9b880790372017405c870d10161e14671870b103a1e343a687250e12206c3ce86f50b1a164c78b8f6d093210e42148f671dcf02142194429835e01e4214843d27d2395495e8f2899c701743c54609837202dc0d7807900ba12242468485267a02e4384870b0e1a206c40e880b0f3a1e343c286091e2e3c64790838725064cd2304c0790372017405c870b103a1e343a687250e12206c37a867f091a1a1c2448607090a06bc6718f670c1210a42114ce380f206e402e80b90e16207439281af0d963b9c193816f19c604042f98eaa9dcf01e40dc805d01721c34405878524ea4dcc2f9827d256a4f5412e8f02816f06bc03c805d016e4b4c7b08ee71eba3d540dd91f11eae4dc499e8ed901721c2c40e878d254a4b1a7b0c46b08ce4a82773c1b925a602dc0d78079015a01743659371267a02e438787f50f8e4bd40348ee71e3e339c4b9857d064e16647878ecb05563c9e07a80d69dcf01e40dc805d017206bc3658ee727b647c4034870f0fea1f1c385881d0f1a06e40d78079015a49d48eb857d0b2a3c9c155815f25da108c24a8dd49e4f4b9c797842307da10ec7934ee78e162074392870910361bd40dc81af00f202b402e8003001a01c40b7816b04ba0c9c0bf8ee71ec203d47b252f58d0e19fc3658f6d0c0e37446738dd312de18d41938dd51e520aac976c6cb01064e8413d52eb81ea07c2969c0b7035e01e402e84651dee3d747aa81bb23e2122c7ab933d1db202e4385881d0e4a1e34963800d02de0cec0b552c7a7d2108c792843d257a3942952d1f11eae) (ReplayFast.packedGroup 6 0x206c405879d0f0a1264947856f1d560d5c7904e619e6617cc787470187a219fc34386072776038c02e8e5300f61c02729cf0f1d1e285617b8cb08db7038c23280c301aa000c991805d1d8a0aa436d936525223acc98084850dc202e4384870f10361fd43ce876f06424c7a36dc0031d8a0aa41e880e308ca4c8c343867f0c0e3ac42f986db2602121450a8dd08db7000c02e827d257a3abc721825d0db528560018ec51d6217cc1e8867f0d0e181c15480e30922119402e86e1091e3b0c4c9870181721c24386881b10161e743c28e668cc33984158866125ed1b9636786cd010201fc0428e4308be24c475e46618cc24c9c33f8689091a122c50a87010ca21b947504a158006122c0648e528e03123424584870cc219fc34487011eea1b9474f47018e024d9424686e108ca033c06493270e7e0ac405686cb142a05f4015810304aa17bc2be82a10f171e2c7474a158e024d94001848d0dc21194993873f05623acc1508e628e03000c24686e1090e119406493270e7e0ac405686cb1cda3c643808ebd1eea0a9403d8a149cdb1234370846501920ac405686cb1cda05f4015827f1ce60a8473bc2a51e1d39ce993873f0562398a736c003091a1b8423293270e7e0ac475882a51cc70c942be46618cc239860018e971d6e1b2c04080ad1cb305f408181431ce525ae040927b02fa007c081896b01ad1986993873f0cc24dc239fc003015a038406d80e31dc639649438ebe8cc3000c24686e10916121c23280c90e7e0a8499382b1015a1b2c73086611d7e05f47508103028639ea730c0031ca702b43658ebb02fa3a740818dcf828639da330c003015a1b2c3308ebd02fa3a7c0818dab828639e250ac17d1d3e03ec41fc2f727611cfe993873f26ca20fa4b5c0eb01ea06aa41fc0031d663a3c3658081015a05f4081878b828639b23c0d2810de91cfe9b8878b05620324243848d09161cfc37587010dc20a943c0478b81b6038c981478180fa1194158805d01721c3440587850cc2194419292a71d411bae00180ad0d963aec3758f288e7f000c05686cb1d621bac7874701800602b43658ebd1e561bae951817c8cc34c8c20e86608dc306f40e08ea68cc301f402e857d017217bc384864b103619549ca457d80ba01f437593d4835f3c5476c86870cfe181c7aa85f31b9d000e0d7800300de2c12216d2850f0510a69e48d22830b4b74790415f864e0bdc62a4003835e02b4001806726ca0ab40af8465030a10b498993bd25b210a476c84730cc21b82214d2d9035e02b4365857d064e10a447e93e6885b061423282ad07a211bc23a86e10ae210b439c46e19ef23dbc7b9858c830b1194234846d08ce3d84924858d27823dcc7b3415f830a057c0dc878124aa285432e415f830a000c156936500ce06bc0ad80ad0d9e057c37092550e7e4ef47a893e50e0203e42b880d700fe25ac0d3861b107e3b7c0c18e568e7f1c0423e92e88e033b8c0a38ea08dc3057c0c28003055a4d9403381af015a18349de870127ba1b82380cf591db203e42b8870101ad1b86796866181f23cba306c26b27ba3d6423e8f5482db05b47bd847d1ed909ae796847d1e5105b6240848b1ed1057e0c28003055a06bc03c80ad0d960f440b6837124ae0bd4135815f1ea21984080873f24c6164437084ff05464a62135c16d000602b415686cb06e20bd40c29365035e01e402e826b1ea2198439f926308fe12147968f6f0546183239fc3d10cfe1a242b686e58a463982330c003015a0ab40c29365035e01e402e8ea11d1e15c41518e9f0c1b02e478091d70e1509ae1e880790cfe1a2424684810ca2148c7968ea10e6604042838dab04d64a620b6c18500060ab49b281af00f202b402e816d0c1a01743278653085a1b942f78f590cc20a849594651891a12047bc416d830a000c1569365035e01e4056805d02da183697c80b90e1620743c68ef71e4a3d6476c85711e023d5a0b6c07909023d640b68f2c830b06140dc81b70f02495474b46058b22163411cc5430a3d06160c2860d0005061611c8003055a019c0d780ad0ca2061439f86051db23d747aa91f127ce1c063808f568c0b0ab49b28067035e02b4365857d0b2216349f78f730c0a0c9c67288fd0c364f9c7b346059e5214449fd8e8e8afb1b2c7b58f311f0247c419386051ee9061603c805d0472000c1568651030a02e4384881b0f3a4d940d786cb0f1615f474c478b8472000c156936500ce06bc05686cb27824f2c7aa8f290b320c9c76e88fd1e4d194611c800326ca06bc03c80ad00ba398c78392f901721c2c40e878d0ca23c9476c8f5d1e0216347b98f568ca31c3440587850e1620743c6872500064d940d78079015a017472985910b1a13fc7b983d70f1600343284e53835e01e47c08f311ca63c047ba4f078e7e000a731c23900060ab49b28067035e01e402e8f0725f202e4385881d0f1a15f47928ed91e023d5c0428e628afb08e400182ad00ce06bc056857d01ea3cbe4b980d68afb1c3c3fa87c700064d940d786cb19ce15f419385991d9924c621e89309e0f000c15692f70473000c11c860da4aa1832780c38727d11cce3658ce684731ccc0019365047206bc3658ef71d333c947aa8ed923e23a647ab47338e663a2e0dc81b71d2d1cce001936504724be40d7807900ba02e4399870b103a1e347458f5d1db2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d547ae8e971eb20e1c2838553190e3cdc57b824307ba36a4227864723aa10ca328c6890cfe1db42919371264e1b2c19386510e664f0c3928f191ece3dd417b850718a51cce365842918aa335c1be813d1d251c96344867f0a461b3c36686cb2786154c78f8f6b05ee316c629841d0a0a31447be840508b1194623292ad0d9e16dc39993c30ca2040478c8f671eea15c441f465188ca1b2c2a993c31e3e3ba4328810105ee039462b80b90e16207439281d702d1057e345867f061e000c3658e191c1a388c8e7815e91bb4c9c158868b0cfe0c3c00186cf0d9a386c7928f2b1e1e3a3c03280f105ee25ac24580d700fe23a446e88d188be1074468496b9d1e19fc344876d1e52148c79885070aa6321a3c5c3f71eba3b5436785b71eb216646e3473f99da058c5388705a52a01ca380c4b50b751bae20685ba8cc30c9c365924f086e3e02306c66107a211f43068f571eea0c9c9ef460d8d9e16dc23282390c1a3d7478f8f811dd23de403086db81ca4db4483460d8aa618349ee8ed51db2166430d8dc68cc3103424745719ede039476f4437864e1b2c2a98ce688673d640728ed487cb000c70980e51c610d5e343867f1e52181c7308704847308e4150829f1e2908e673b8f24815b154c7a6409385624dd2001c003015a024c92a93048007024c11c80ad0d960ae41b8830100063ad2135cdcb1e824d0a11cd1d3012506161ab8eaa82db180412a4093800602b436580931d6e3a5c0408e588127198405686cf0d9a024c11c9365055a061436d816d09220214219843727c64ff211cc093000602b4365823904d602148f884371d7600b40be426b8472198499e8093015a09ac0c282ab0d960204056817d02060f946d586cb010202b40be81032646186c3c543e58d960204056817d02062852135c003264602b402e8ebb1d8a3ac475e816d00d201f4239808304fa4af415592ed27ce3abc72186e103f6097406d92530c6a2c7a11cc093015a09ac2c8858d07a219fc344823884d719fc330868707a2181c99e8093000602b402e86e104d6104c0428437005a0e0491e8ec5259211dc1ec89930f0a202c38680b901b61cfc92f8e4284d719fc330868707a2181c99e8093264602b434586890e7209ac2b88185061e148c15583e500f61c0430d92cf1eea1bac74f47018d960204056817d01f61b8475593771e420bdc94c80e101b6398a2b8c67f0d0e0f443038003015a3afc7628eb102da03e42f980830556264406b426b8cc20f4439c86e1267a024c99180ad00ba1a2c33f86cb01c609ac040817d030a0c3c08182ab07ca1c0403d80b90e1a202c3c28ce3142a141c949426b81c60f4439c80031d8a3ac475e85f30af9061636786cb12d505b600193ea8127198499180ad01aa024c6e786e1030a4d949dd857102da09ac30d8e671ece11f47b7457181aa033c33093650db61b2c06480ad02fa00ac07d8dcf08ca1a2c33f83d126620bd41848e530ae21cfc7bc8ea11e5a141c736c07b2531394e06a9323091e19948ea93e527ae186c9e846db80064c8c0568ebf1d8a15c498041858006024c6e780d50192198405686cb030a394c0be802b020609fc36d8e67a3e215c47b44e539d7e11f475d4dcf81aa03240019323015a1b2c23f9397090a3afc7b7817d0c3600ac13f8f2c830b19fc330868707a2181c04980d5015a1a240c285711ef63c6c7bc85f31d42148c375c5071b7906163708661267a035406480ad0d9606140be802b020609fc36d43e58cfe1a1c1e886071cc2394a0c2c46501aa032400193230d963b147588ebd260201f413e92bd04fe3abc72181f901b64f12049c0d5019e032433080ad0d96024c37586e11cce4d949dd818502fa00ac08182551b9e12441f2848e9ccf024c37586e10cc24cf473346eb81aa033c0649323015a49c49f384850dd6186c7b34e6781aa032405686cb030a05f4015810304fe1b6c6e7d1f11b9e3a7236dd3230f16285430d8daa830b038c23280d50192000c991805d0d963aec76291f126023af413e92bd04f601f47578e43050202e401b843d257e0242049c0d5019e03243309323015a1b2c36d817d0056040c13f93bb012609542f78185090a39b407184650afa36ae6d58e9e830b1a2c33f86610db6024c06786cb019202b40be802b07a2035412a9331061217bc13f93bb005a038c248846500ba1b8424784350872061498b807b01721c2440d879d093619548ea9304830b12441e8848f0dc21b2c06a80c9015a1b6c0be802b04fe4eec08180e308ca01740c2807b01721c24386881b10161e743c28e671d4e050c73f41858d96035406480ad0db605f4015827f2776038c23286e10d1219fc1e885230922123c79893e51d1e0df428389611ebd024e36580d5019202b40be802b04fe040c991868b0cfe0c3c0498485030a39b60de8eab1d3e0d5e30d8e8e830b4eec99183571cc206142f98a159d56050c740435787a219fc343860701c611942be8f1904d3285474f40938d1619fc18783d10d0e181c36580d5019202b40be802b04fe4eec07d802d24f605fc071849108ca4c8c02e86e1091e10d421c870106ae4c5c03d80b90e12206c37f879d093612642cc873304d2024c6e886351cc73bb49438e5c8e030f4433f86870c0e3e0478f8ea70be628521abd3bb01c64c8c02e87011cc201ec05c87090e1a) (q (ReplayFast.packedGroup 6 0xbdc19143578d96316c62a861b27710c8600186cf239e38dc70993dd1c364af40d38e451c0909a69d4808883cb1b3c2db80030d96473c71b8e311c2606be2cc8ce082bf01e404481ad01a64ab49b88739267a057c7ab8f151db23d5498a83870be63a5c08081af0c363c940f2827d1df600f400886dd103a1c2c3c180b9254e03749e941af8cfe3c5406993711db23d542f980031c461a1c30386cf0d9606bc676855302c63d7453881c7253a06920afc67f0112034c9b886870c0e1a2c134815f0112034c9b8867f0d0e181c956807901a20314367868b0d960c3c19081c706ae10cc133827d257a09ec13f81a7050207e428886051e2e3a347658f7f1de20e1c0808183007a0374008860d0119181600182f7081a3832288c0030a22103470c4511881a000c7158e051c2617cc0c189fc886710341f843578006103471d43218112034c9b880bf01a2032c06286cb0cc21b941ab835104fd057e33f808901a64dc434386070d16057c134cf191eee4b3c187826882bf02240699371267a19fc34386070e724ab403c81ad0d160c3c28881c702be021c95e8433064218143288f7e8c0b0bdc36d83271d1d0c863658321064e500a1f8c0031c360c9c1f8443380061b3c36686cb1c763c84755938505ee316c2198c5482bf19fc34386070e724ab436786cd08be069c0af86051e36392c765843d030628da302c6cd0d9e117c39f87330e29057e3658f211d563dec72e815f05ee10f41938c508a231a2c33f830f0112034c9b886870c0e4ab403c80d1018a1b3c36686cb0cc2073c1ab827d257a09ec13f845f0c0a0a040fc81010c8e1b8439285530e7e4efc214435786ae3cc20afc0791ef64b949258eed087a037c01e92c08113022400187511c1d022604480030ea2388a044c07902be1b2c0448083055609fc010827b05024af413e81b90a221db43a8800304da38b23b6c0f908fa035a3a8c08901061b2c155844f04fd09b60018e3b08e63864030826c8e7f1b34367845f05ee3a847208e9d087a17cc6b74725a57a099c38a87331efe1c9478d47158e2a3252399c5f31ed23954392c43d18f51c56655841d18e5191e03c8eab1ef64b949258f6d0202191a288c0790372057c39c92ad0d96022404182ab04fe008413d8281257a09f438a8717089e144238bc0f908fe035a38ac15f0d96022404182ab04fe1b94227c0f1089d1b9633f86870c0e000c70c8e3b1c56473c724415f8d96022404182ab04fe000c37280c302be113c707415f81121b9424580c30d96020c155827f0006057c2278e228e0b141c6a946e58d96020c155827f00424bb4327415f80f2057c993808901060aac365827b05024af413e8267255a3b44288937101861b2c04182ab089e09fa370cf791ed63c2472d8647870e00f421e80df01220044306d3d90e05181636686cf08be4f0c7508e41087a3572288c00304da38b2227c02106a30064039426d800638647188e171c0a0a9401e843d01be08e69b78090811302240af8e8b27d5057e0af8eb70eda1b820afc76d0cb9022694880030d9e057c9f58351089e01a40448e231eae3b6430d8f37047209b4210858d0b22144430244218006388c1e88e750f1509b6244860c847303c41be870503dd0226345867f061e1b2c19380891e324fcc74f4089864e0f44345867f061e08e436583f101e20224210826d19ca061430d82f71e4109b61e8832707e203c404486cb04da16342c885110c8e3c847468f1d0c364c447898cc506fa05247654647864e1b3c36582f7030a3a4c9888cc506fa18161fb85ba8843122420fd3dd04db154c9e182f71e3d022619386cb1192232c62a8c5b083e154c0c2861b084204047908f8124e207fc2c884ff0e8204fc38b87150fea202c37187510e4e0044136816900660224140817f01423972227c35102be4fac33f80030d0e1b2c303844f1c463d5c78a8f551db2019407885f30c361cfc0d7444f8cfe057c343860706a24fac345830f0d960c9c2278f191d3e3ddc96782f718b1113e1a8815f27d61a2c33f830f04724a44330860508fe113a302c67f0d121812227c32707e21b2c32386e5089e3152372c67f0d0e181c36586db1e42186c9888f1306fa331236dc6cb05ee3a7475581852595191e19386cb0db6339462a861b0c8e3c8236dc32707e21ce4956844f0c8e3c84328cf1b0db63b2a323d2ad03fe0bdc74e8e871d423aac0c285f301ca2332227c6cf0d9a1b2c62d8433883a3144203845887e3000c3658e191c1a501471d435182be4fac345867f061e08e40018e1b1e4a3cac7878e8f1e660bdc239832107a20c8c244859109fe1d041fb84890b2214442c680031c361b3c3668f2d0b76037c726835107e211621a8c04500fe03c4051819b266d0c8e1a88c9686431a1c33f86cb1e52181c730832318b1057e345867f061e000c36786cd05624c9c0af93231d6e3af47078eb11d663a0c75f806501e20bdc190848b01ae01fc46886e486433ac474182f70cfe1b2c344876d1d76148c76185070642314a0afc2b111ba10cc03483d10916194c0af83e70b21057e99382b10d1619fc18786cf0d9a057c07880d700fe117c2278f571cea3d644988e50889f1b2c19388cb11fa242c47b93c3083a0bdc78c4433a64e0ac4345867f061e08e49488689255a4dc43b684650a46057c3288f571e2a) (ReplayFast.packedGroup 6 0x5e603e8e8f030a0a7c99386531d4217bc0729259049902260f282ad00ce0224040868b0cfe1b2c0bc81c301ea05f4015933104aa0c241be81af8c1e0b520bcc1e5011205e40018e2307ee019c8fa417983ca019c044817926464cc400c802b247a02fc03981e526ca02240018e2d1c3606bc30d8e3a82f30794033808902f203c4138417983ca0ab49b28089000638b47098e0d1c3601f40d9805f054206bc71d84730c3605e407c832105aa34fc32a86410fee1f2438881d901710c8623982a10006383402f8e13036601f419080b90282037470493071c0905e600193651c36186c23982a11c1a017c70981b300fa0ab471883e501721c2c40e874d0f1a0c840bc828104de003c0fe84251c2e10f499d8e0486431c3c3fa876f0542000c70981b305ea0d520d7c0031c2606cc03e82ad26ca019c04086cb0af24c9c0d785ef0ca60954069802b02f9079604480810d9607940e1817d00560c84210c6cb269d0c863658089010207940e1817d002e007c07a868b0cfe0c3c001832100e6388a190c6cb0102070c0be8017003e03d49439323064201cc20fc0031c3d0c8607a837d00e610a400186cf0d9a38647168e0d1c360bdc20e861b18f638ec993845e83cb02240f280030642388a1fbc04701021b3c365932e83cb0224345867f061e0c840f24325843e470a190c0f100ca09c604086cf0d9601cc92d8017008e4cb211cc05f00c23a320f2d3230102000c70c8e2d1c26383403082a500fa06cc17b80af1c7611cc30d8e1b261609f495e82811c2e381406e803d0472107464b40af80fa018400186cb05624c9c71883e508ce02e4386880b0e7a02bc12681f903fe09fc70d40af85620c92044c0af01124d9413993ea815f09c404480af0006388c077936500ce1b340f2416d80ce05b2138c0af01124d9403386cd01ea10cc97c842104e20796190841f01ea0ab403382d103ca006421b4271864e0ab40dc93652522019c00186cb1c5a38ec1fb861b038e4734485890727ce2074715870b0fe60e1c2cb80031c62037c70286cb1c76186c485847301ea0ab403386cf0cee1a2414282cd05aa0a0432a82710c7e1d4c2f787c904aa1e4400c802f084a10e421d80a31c4e066c309840309ee0f3a210c0af01ea02249b280670006386c92d8089015e000c9b28e1b064203d415686cd084202249b280af06fa3c8a219c2730111108614d82cc8643019c0249240850b000c1be8e1e84e70ab4300936883cb03d494440b788ce11cc7bd40af8112000c0578e23064202bc7ab808926ca3c940f28ed90c36000c7118ed50d9e1b347ac840f080e3d6c2dd84591ea6166c21d8d62815f022400180af1c5a0c840578285000638b404481e51eee4d9479581b925f20ab494884331ede15c423680b9016e09ca142c05f1d3d09ce07882ad0e161c3c40e87f50e9a1dbc9b08421274902de03384b2815f07940448285016e144419080af01e24d9497c82ad00ce10cc32a86050c36241c40e87f30c7e17bc1394605a4c23bb2288d3651d9a03942068f2c816f02240f28285016e0c863328432816f02249b29291016e079414281b925f20c8419384330a220ff42cbc6cb0e7202e403189050c363db2288c0f1055a019c385870f103a1fd43a6876f08420b341409361096707e421bc60f04a9108619380f103720ab403382c70c1e4fd21a8c3e70a3d0c869b292f91e663cb4239832107fa3ca2190c063070e02e4384870d1036202c3ce8785086619549fc4285800638ec00193651c360c9c2cb41e581120ab405b848d25ed06be0018e1b07ca38c471582a108ce018c1c392b2816f02249b2929100ce000c32e80b71c463d5c7928ed51eba03c42388553035e3b6497c861b12ce10847aa8f010f1a207438580b901ba496c72841af9eba3b5499384b31eb102de05b808926ca3cac76f80031c5a1b3c36681af04da395c0d3829b1e06060c14289d0816f02240f2832101e21974156936525221b3413680b7035e0a6c9c4427386a209520d7c0f1251502de13980b71dd2039423381ae84e73de421b8f2c835f1b3c2db93bb0d9606bc05b8f811e620c9c30d81fd120a4bc413940b78d9e16dc2a98437016e3b320f2c08926ca4c9c28881e48af3122c9e045118cbe10ca0d7c6cb1de63c2476483270aa606ba219c26d01e20ab49b280670d9a0b4420fd25b053507960018e1b064e07921fbc0031c36473c9ee43f18c6a37421abc70f01710c8e022806524dd09a602491dc82bf150c2dd408980061a2c33f86cb0d12022406280d1035a057c75b8ebd1c1e3ac403e8061054a4ea49f58ec504fa4af413d84731d5e390c140803d04d208e406f80dd1d7e15e42b6840b061e3a0c760851d05ee140c64842698006383c21f843d1d72100475f415f8006057c13483fd1c4509b602491f684d3057c001826907fa38b2134c269267a057c04486cf0d1619fc1878323038e0d5c13e92bd034e09b41fb8079000638647068e3b1c26385c702806105ee11cc01e818301ba27fc960841d13ed09b6365808901a203141ab827b05024af413e826902be01e40d6826c86af1a2c33f830f04d2057c1fe83f086471a2c33f830f04d2057c1e88089035a034406286cb064609f495e827b05020d5c1fb80031c3238348e7860886af01e4136c3fd04d90c8e1918327083e0d5a191cf0f1d1e))) (q (ReplayFast.packedGroup 6 0x39062df85e09c7712f429384de94270d145094e378abe1b5a099c55f09e904b60998017025938d61de84fc9c630ad41b74e2d8bbe38ae3a687ec9c4f03b40524e238f4e1f5c2ef866d09b9387e34b86d69c371acc2914e198d660c2270bc3c11c27133427c4e0f878213f2706c7a909b9382626684f69c0b0f1c2f64dcf8a4a16ca6e5c1eb06fd36ae3e6859c9b531b243cf4d63901e1af23e7c7cd0f9e1e9c40884df0cd21af26a9c5d50ba600c2676c53309be1374087839d0356118c0e884910b41339616093a099c719d436b4ce183d2078c06b4cd78a9216ca662c07d00ee316a655c07d00f6314264ac6b9190f20443f64c5b892a111262cd35d18af314c3df4c5583a20dfa629c8110d7931462e08622944312fc2ae4a15856a0cac9864a0d80c21e24958925d256e001c125496b802e08b24b3cee71e7e0e2c0fb495580a608ca498d2cd0f051e061ec878100e1241e02f850708e247ac09f49058d2e08ca47ec563035523a615783771011237602280a291a318bc230409181be00fc2208090919b176c34948c981ea4a340cd804d052e028c099883f8aca208634c86d6903f01fc0d4481d8ace1b5a40dc5690149204e0e281ee872b0e541c9869280e701cc8c54799852e1e62405c75f0f7e155a404c0f92799201e244817890070dec89e48018dc612723fcc2b10cbe0b423fbc46d27351fd631386d68fe70db43f7c36f0fd30b8c19947e7855e073438b47e58a7e13343b3459b8b3612623f0c38307ad1f6e00783d88fb3110404747d38aca13da3e8c6950dad1f26283813e8f8f008411647c3863e0d9a3dbc2990dad1ed62b286d68f5b1bdc03847a38092476a3cdc38307b11e6622b80a48f2b0af41b747258e4a19ca1c7c5eb045d067e0cf86d6871b0e3c1c686928f27011c8ed4791825e0c362b381a6860b0c14342830c8f1b4abc1ec478b80c2494a06ec0dd258115f6237857c8dcf018c373478581c612623bfc56d12a91dee03e8f008e830a943a0477780c64b8a238c471254d1dd602991ee8ee71b2c8fc476d80d21db23b8c003239d1dbe029822c80e30174038416980f205a2124c0610491024603b809084df01ec137416b80f205aa0b7c07902dd0f6603183d8811b01dc046442580fa10921ebc06307ad0f7603183dc87b7018c1ed424d80c20932125c061049504fe02f813e884701f4211408f80ee023a3b4c49508851d7e40988068ea7204c3f2475190261ed23a6c8130fb11d2640f87948ca7202c329473590161cd239fc81b2755191e40d86468e7b1ddc3ba47398eee1d7a39bc7770e911c863bb87208e671f4c3e8472f8fa61f0a392c7d30f6d1c8e3e987ac8e2b1f4c3cd471190021fba387c8010fcd1c3640087988e1720043ed466190421982384c8210fd11ba641087e08dcb1dcc3fc46e38ee61e8a370c7730efd0d263e483488dbf1f243fb46dd8f921cda36dc7f50f8d1b663fa872e8ca3207432846c9903a1dea339c8090ce51986401867286931da41a440118dd2004232ec6e30021194e36f80108ca31b7400846478db20042320c0672661183635592388c13020c903460580a647ca054c07f0151029603f80a484a7019c1294431810a10c221ac0850869096e033825a84af019c12b425580ce095212cc06704b109fe041827e84f3020c13c427b810609ea197c6cb065d13de34c84f6814701fc05140a180fe0282053c07f014d17b634b85ec89fb1a6427e44f98d3213e227ac69909e913ee34c84fa8b5b1a5436443318d960cc2196c6cb0659165e04091b482ef02040bb4175810205d20bdc08102f500f6209803c8843020c210457980064b7a2b8c067235d14460018e3a8967000c71b4473800638d221bc0031c6110ce0018e2c8853000c71544278006389a1fbc0031c350fc60018e1887d3000c70b43558006384a190c0031c1909f60018e0884e3000c702426b8006383a11cc0031c4508de317845883cb16b4858417980d20fa2057c1c70b2102b63e4877080e745bc17b90ea807b0224345867f04d64c8c0448073055e1b2c1b880d306d205e411b82c70c9e01f492a81ad039a09f495e8281007a07947a880ad015d00f6001803d1c1902b604482af0d9601cc1b881cd264202b20f2c6870cfe0ff43034179a6460224039932102f2022415786cb27520dc20bcc4271ea102b60568eb480e719fc3458073061502e63b98792815f0fc46ea407385ea022492a82af00fa1b2c1bb836d25aa031406580bf039a05e403986cb01120abc1bb836d017e032c057925b017105f6255845881731b2c04482af06ee0db405f817d059902be17a80af01121b2c157837706da073405f925525aa08e403e80031c3238dc70d8471053e07fc16a82cd050209bc3a6881d0cca1c2c1f280b8815f05e404486cb055e0ddc1b681cd017e032c062925525aa01f4057807384fa4af411b842105020064039803d8006383c70991cf1c2e3814080803d03060374046816b03b31bfc0c2c81b0e4502be3658089055e0ddc1b680bf24aa4b5406280af059a032c92d817d8d9a09b414d40af8006386470d829f0c3602bc71d417981121b2c157837706da0734069925525aa08e47468e831d0e3ab475393c308e205f40bc8d1d066a33920bec0890d960abc1bb836d039a3a0c9e192551d0e1b3c95e81a71c82060c51083351419) (q (ReplayFast.packedGroup 6 0x25e646f824312f13f8642f853510b53ed606780cb0d56163a4acc9591ed3033c065858c92b340a47b4806900ce004c010851b12b23ed47fd9105230a3f841888f5d04ba40d48b04fe19ed23fec7f091a89ff73fec8818fe100ce3fec871895920520c4430890b98a5e42c646f89790486217a7fdcf6912b2052c7da4fe1819a20227dac06900ca40047da85051ff525667b490291fc201a428d90b10622235e42e88d7048618444ac50b19ed201a428d8915208f0cf44534fe180ce01948c28fe10296438a81ac615046540a67b48f80a04b256446b824310b93fa606780cb1fd13e0606780cb1f0240940a58fe921e1409606780cb23423fa675f858e9f03033c06580651d7e163c7f84f7f9fde05247d54f7b9eea3ddc7cd80651ef305047d54f779eea01947e24f759eea051c0a690689eeb42047b9c14321813dbe126926b027d3db60a391429ed701947f84f69819e032c2a3858f0d8e10248cf4f6792463d8619e88c29eb73d6c905490185120b32441c90110ee086c10f88829ebf01a403290e91fd2051c89d4f5d90ba04f44264f5b8f621f2a3dac6270f693d6625e8f57242e482a7abc11f1c753d568ed801904a51b9e373824a83b31a34348821282d7037c0dd81870aa61f640ec816a9ea707ec7a8c2a704953cee09781291e6f159c27a4f3389321eb63d687a09e5f006c0118029005e46c427c478f88ce10ec21183ab0efa1e3a77bc0d3018607d20b5c0ff030e05aa0b7c55302dd3bc60db8101027d3b0602f81bf263138b61bc832c947b134c4cec3990d25266600c8128932f0a7c126498f867a2f724c6c5430b66399c8dc4963820648ea4adc7110f81240e4818119023e28f2481c9e30236303a41bc9031056047c41b49038236046444f49019202218c10d88b29203088410e884891e34234849850520c923b60338255004e035a472c80f0fae177a465c6cb0dad22f634e86b8913313343598692912b15343b3466f8cde0bca438c5c10bbd21be2b185b6909f213c38585e10cce19bc35d922d05e5213e3ad881505e619ac35d484b9ea20af4325475d843e0bcc3ad875d0e161c8c2f0866d09bd200e0d381a5009a02923a3c7150fb9146635985188c9b1704716861c883718d42e3861c882f0ed41e2803086e30dc4401841686e30dc4760841686e3105c1b8833711710dc6121883310f21d1c063802704a6106c43c82c70192031c3268833082e1d1c45e802704a6031401480830d5605e41b886c1109e2674425863522cd213e86d917d22f245ec31a850512b5212e040832722e6258c85c85052231106e16380c9018e19341218085010616b42a3840f0836459486c91770c363bc23a3c0c7004e094c20b8879058e20cc064808500fe020c30c862d0c9a0a6c10a874711da21bc4c68997048645948b7861b22ed1d1e063802704a61d1c4c788f110e22664121863522ed1d1e47286bb102a1d1c19b8895117246ac42548278e9a1ff2401c3371095105e20b8215119620cc06380bb002a009c129884f23b6226411982db1006090c30589029007436412f8fdd02861d143ac82f2883743ac7f58073028e200a20bc827119621e441980c70176021403f8075002a020c013829b0c5e18b4129884f23b623dc4858901082e087c44c4417a2a2453482590cd1fae106c20b823f047604e409a80db006a49f243ec10f05e521e643c8ef710f93cb608d8ee29e5308742f24f27821e137a792c5471d7d3c8e791902908764092791c43d087e43e2706c39d1c193c8601382529e3f151475f4879867221e278ec4a90b753c6e1d286731e331c8c26e4f1780fe009400a8081025e06a278ac7230ce53c3e31286d69e1310748d6445f8ad2117a783c4410876416a43cc33710f13c0e03f80150106009c119829a917b0b1c19b88bc9e03152427a4efb8e161d6a761c07f01023b0a77bc34311310d4635783509de7157c29e8e08883341f40c1900a882b105420c927c91cb1a8434e88e49de304f44ad4eed8b821782761c56303d6069a419c83306fa1e4275ac41d0c39228e20e8556907314d4910482d905a046c08c88a2905b20b408f883890673ad476188329d6b0cec75a4ee98d4e487a771c4bd0a56137a76fc6a7027a14ac08d850b242e137a76ec41d0c451e4603f8025002a02043c881a29dab1b540d34ed1920a0a6a766c0c701760b52765c29b1d93005401382328de71a8417d86bd0de62062761c33710593b0619b88949d7f1aac2d64eb98316060481a4eb7818e02ec1684eb5868a2262757c187208d3ab6159820904a93a9e1568ea6841f083c10886929d571a4c10883328f9b46b4296856f0f7a1f342cf4ea784020952750c5ab0b1d3a7e07c84b89d3b03d41be82cc9d3317cc1ed4e97809a03ac14580a49d1b03d40e280d69d1703d40e380d69d0f0aac13c4e838b82470a740c4bf0ab139fe8e086ba8bc717042f14e7b887a10ec80a4c87990e187a73cc6ef102939de80e814b200939d635585451ce70c4c2d64e6780d2146a3aac6e50ea9398e029812e9cc306dc08081689cbb0abc1664e5b81060ad406b4e5980ae17ac1194e558bae0b5e3588692815317b4315862d01510b3e16b80c1059d394e1bf819d0dad39461ac82e30659392e2b4809f0355148624685209c932f841a18b6298ab0d2c62a4e458fce16ea721c527244d) (ReplayFast.packedGroup 6 0x108e23384228f0315a43c0479985624e023cac1cd0f2903b607687988007000c8f1486180f201f475e91f11d7601ec75993651d6249fc76286870cfe21820bdc6cb02f600b493c80d31e7e0724044488b839642c2442c5fd206121fe2a090ca8b2f072c2cb48658c52189c43280c3110921963138ee6908f21944bb80a48e5f1cbc462891910fe211c445807700f601f41469056908f246443f807700fa18a431288c5108e08bc82648478c4a18a4423487f918a1cbc48d887f1115267e1c584fa90ff1894462872f1236246443f843900ee01ec4cf8ee701aa09e40178434933f08bc423904892ef006400d827901aa10c2120c5f30481246646282970686223a442c9190149211e423821f0436221248dc629133d246600d843492271b5466b48658182030c13c802f0861211e4328221108d21862f986071325211624a859c8e5f2314397899a90870d1442146f1a3521bc48db4841910e18b44c1472f90fe01f403b8343068a0cf4447862d12ee1fc438a8cc5088e1114248872f10820e9442286d51236335c489472f86860cf4447862d12ee1fc4397807900fa15b4430855b123125de655898890c321fc1a18345111e18b403e80770fda1fc43a68715198a111c222849110c12116422897e90c321144bb85c123162182422c6d5235e21141d281eb12a215242dd491d90221aea420c841123a25dc8dac1eb10dd46be447862d131121fe8d7862d0c5621fa8d7d1af126618bc1a1888491170d0c445487f868621fa8d7c343235e18bc49b8cab0b821fb43a6918b10b146be4438cab0b821fb43a6918b108d46ae1718306a353047c771518b843e178262bcc57235945f629f84f4a2f7199c3115179855a09628b3c21d22a3098472087d70e89446e0158017046539e632d8e790d7d4466348830a8dcf03b4053424184821b9a4cbc1ff132d444e1d285e29f270d141a38b3a9d5f3e4c7579112a21f157c27b51038d461a7c6fe50f99c8217842e08d6aa1c703c416a50b986660a243b9436b8a2a0daa858c10b247523760fd82a50491039e07388dca0830a242f58203046140de2ec803088470e1421d84228c13082430449b3936640dc4dd821f138d40de10d821d13c526ce4d289b30442269a436c0f503de07d416682d50c97158c43646498c92035432550318d0219e4343868d246e40a615682549b53110401f80df08d20e0c6d487e10f064ac436487a1075614d424c4da9888200fc06f852b0a5e0eac6d48498820301e408081b724f9363e295852f0a62363a472c69d0b7e239435d484d909a1aea7a8c5f31ea1206e05e8013103602827fec56903553fa63818735044d3f562b284fa9f6b19ec33a85228b5316a42c44f99845a17b27c9c18b030240da7c7c691061d3e060f588368f8f004c3e3416b808205aa3fac5610fe93dee34684fa80231b8c0084f778aca133427d4f6b902a1afa7aec6910d0a148a4c5c69f0d7925661be880892af446c0c19054928b0a7c954486d8c521b5a433c01f00261a640974863819e019c03280231e7e00f601e843290bf3ff421f8f8e90af1ae4426c6611019212634686810a3d037603c80dc904b439c0a391389047208c88781872081208e0c5818120611e06317809f08c5124e8ff86be8753060c7c94245819602f40fa8136822721243638113019602f400f801303ea04dc2a6812e8483003c0008780827716fc2ef41139092151c089413780ca3dea089c113026e21243638067060a033c065858f003e004c097824103a204ea120cf751ed504ee00f8013025e0dec7bb41378a9a2122089c8490a9a215c08989590c2a212436385470c2e1844201902510b621b48588497092609148148823104a238c120823d00ca016c7d58fe7027604dc1d483a324f9208e032813d1f5509160328f5d1f55044e4ac88570c2a2124292805b01c6217c30b8611204a216c25e90b112ae00e44a28823109a218c433807124160e8c12286f50f66191c3d381131c75251643684bd205209744a288e30d4639043ea87d70f621fec28485f30cb125167ac8fd490db262c436485b928a216a4abc4bd09ba1eac3d2870b0f62482c471884d11c20974720485f8a8e212242bc8490d8e215c033801f002643640a1812f212d217637a928107ad215e03380651fb9212630a884921c63ed442e801300423e04119885706fa255a42bc25d06fa3e62424c85d12b21244034806510be104430b86150c220e74436886310ce212424a85bf10ae177c1de87dd10b61c8c08f84e49f6b217406680bd00ca40047f48fb52172185c16a50b980ca3ecc00f8013245642e47ae88491ff604bc42d811f1f3942e6915806700ca3f7c7d98013004218541198fd906ee3fcc17b8893043e23824bcc0670296054c85f485da1c621743618f8090bb48ac42e89790c2242e48659024931723ac121898aa1c7185c86dc0bd019a0b52865c6ab1ff540a6470824313013f564498243116d3e660328975a1aa3f640a3912c92af019c0328fdf11bf43840a3913490bb007c009885d1ff604bc458c06700ca22c47d3815120cd22c60338065029605147cc485d8c2a217400980210466019c29788df10be22c44ba813d043e432a42ec013004208cc033806510ba229c4ab821f1faa052c8654ffb80d23f86266851e92f318447f089790a6a25164a2824311a5)))) (q (q (ReplayFast.packedGroup 6 0x16dc59e89ed03d64b1a676c44710224e14773847b13da46d497144479022111c6768561095e4af49234ced858e4b54307833d19fe34dc9918d3a888f4e1420989ed187e30b42b188cb0cfa111c2578ced0f0216cc199839d0a4a056c9264447985a12fc2098ee7180e11ec6e784469023184c4084d23867a33fa408d3851a4620449cc53a186862e4a42bc2db10ad4e7e1d28e229cb708748e148119cb64d3c408939b86862ec2408c4bf23e2104c9cd8811238f0d0c5cd48118a660d0c4e891c70ad2232c33a939f0f7e204445e860f174d4e7e8d68523171d4e6e9ce834317362dec299939aa73b0d0c5d2534f86862e5272dc9ed187e30b46278c37097e14cc9cd8c07241215a4465867d1cb61efc40888bd0c1e310a72dc533185a4b248f88413144246b40ad8c27241a0ccc19782670c120d7472d8c51090e1fb49858811269d4e6e1d2933fa67e1eac26e53999a464e3a5b9c34316e54e5e19e834316d14e5619f8b3aa7232fa419f8b2ea71f4b8c9c5c33d27154e363f99214a7170d0c5ba52e3967a4b1e19f8bf69a470b1c963938b25aa491c04f938d067a4b8c691538b88264b549c5938d867a34b29c5d2e90a660cf46918cff097e111a963d385082627b461f8c2d189e30dc25f8533088e301c04f92c6888f0e9426e87ab0e161c343889113088e314410a808704ce0a6a9c4c4af1dcd4e1e5a7813d171d4e161a29385058e4cf29c2c17f27091fbe0bb87eea70b491c99b47ef8fde0cc29c1c21b15d9276e595834713b506ee07881baa703099c6285335a66a1f729bec2e31ca20d6435683110c120c1a9bdc21f15290a1e1d28286a6ef0d1c4e949e3868e278a9bac6e910194dce2df869d23854dc616d86a50cc14dbe10e8a9ca6db1ac4185536997560d0c623536586862db29b1c33f17e14d8625785b6a69f22f462149c1868627029a1c9bb067e275a99fc70b10e1273e1a189ce933b0e5c4ce4f99805e006c7cc533d868e2cf299bc341266d2d961a189c28fe30cf41a18b64850f1fb43f8874d0e2a444c1438446938f0d0c4e3533b85c60d641975339868e2cda5b7c34316dd4cde1a38b2699c7338c3034f9987320e2c7cc53358e461392768ced118254cc6608932f868a28fa51ac34514694cb623d8430a6470e94472531f843e26aa8fec3a523f91fbe0bb87eea62f070c0e28330a62b0cb40e481769177496c45d53138c16264a988c3970216479c79f444b8aca112c23d84f5099e3cfa987c37d23b6107a985c6af0c0d4c162b293038d32232a944c085236213d427b838b024a00c28f7d28923dd472e8e58bc8a6033cfc23d8462933f02140188129133d4bfe0eb8a24a5fb00b479f4cc7866e331a97bc2ab04fd4bd6015802d04fe035479f52a381a2034c95152f183920db26d5c7bd1b5532fe19b8cbe99930cdc6644ccb866e332a976c33719cd4ba619e8d36a5cf0b6c17952e5877e1e02971c4bf258d4b2601192c8a5bf0cf469f52dd89a600c2965c4bf25954b6e08f9324a5b30cf468652d5867a3512969c33d1a454b1e29992c70d7d4b4618e8ef499db099c6248ced18314afe1ce887099db15a495f85690d961f4404f8413185a12fc6278569187e30dc2e086230fda1fc43d48ceca59f00b400d812ea5971af440787a70f7a137c510810f02b606a2964c0cf1e7d4b1e2b4880f102e1e9c676c73319d94b063658e1ea57f12bc95ec781256b100c2d94a1ba56a0cdc1a28a1aa56b4ab44f652af8ac21f42956c33b17c121362e3869d10994aa627192a78e461f72952c95b0ab94a8e13f802f1e7d4a863058a74992b1a7464a841aa527182c6215291a5063132947c60b14e54a2e33884dea5130d1419e8a2ca3df27ac1a08bf4945728ac8f75287868a290a942c4870c9d4a0e1a28a7aa4ff204435f527b901e1afa51eca3d1e7d49e61a28a74a4eb1fac3fd8656a4e30d1452e526f868a29ba934c5c12315498e10f8e40a19703e416a5041a082432a515c345067a28aa930cc4924b70d1453c525780620bac929c4d50d25493e0f785b6a49b12fc510921d09b9492e711880ea493015c1195247858e48b691691eaa4830d1451252398b820c923e5c7bb0f9548c600d8232a45b0d14517c33d145d489e91884e4a43f087c427521781a207d2903c33517c147e631a8d9ca0931ae434f8c2697b741245ed51f58952153c2d951f3877e17b28f7c9e906822fca8f5c9ed06822fda8f1c3cb23a708ac2f651d1923a1fb28e7d1cf068a0cf451151cf93c20d045f54ed1868a2902502ca051da1473685390810b3242aa8d7cbed0682278a50ed1af068a0cf450e51af93b60d045f250cb93ce0d045f850b184120acc13f505797ba0cec4f44a0fa0ae0d1419b8a0ea0af2f5419d89e0a09b422485a8599216d41261a29338940b0cf41a283371409410619e8345145140c615b864e9ee71a845e44f5597ae0cec4f14ed19da23cce1a0833513a93c068d98bc89dbf0c547a34bdb97b60cec4f34ed193ae0cec5e54ec581c63cca75ec4871e7d3aee3688ed08f1f0e143c74907837e241a759c2a126f515f6071857c9d6305347b941bb855a3d520b7c1bb02dd226634c88989d3311dc74c47d981be1f62746c2af1d193a8625e8ede998b071c750497781f24e223bdc46f0ef51dde151877688e3018c238491b8abe3c0248cc0572081) (q (ReplayFast.packedGroup 6 0x4e5c9c84b3796de2cda792c33f24452da61898f248ea313143a84ac796d2087456353e58d96493c199802b27c91d462b7875126b94f9e1ca8178a7cb00bc26b820ea7c74a9c2f253e18a3a147c244858ca7bf06940d391d1809a04ba62cc69f18b111162cc84449eb71a748e8841a8b3b3d6c2ce51ada51246b29eec4851dcd4f6e2698692a7b311ec77353d7803200ac09752df8c6a35ba923c4c50ade482a8bdd35d1aae4f3c6c14e318c123256180832c98a7107420d488d866638c419743a78c2a0e9a41cc6351bc918962428430874f0e9c61683a7189e4b541d38c37189218942998613180e10746268c9525251d3e0ad92de8c4b189460c4729823e20e21d3d39b074e4d3a32ec1fd0ca61d3c679464784063a1a1d3d2d502fe491c1d391c6875b191c3bc83ac874f0d0c29984bf063e4e2c8bd93d3257a10744468b4f05b61a8462986bd101e1e9c40284dd09be17342e7888f0f7e0e9c08b865d27ae155c394857302d14f5e1a184bf23762eb28bdc3430a6612fc99d8e5102b6099c5d68b7b083a46ec3df87c118a61c448bd52478c4a491a9e9c34316f54f3e25f91ba85af1a5c2e882d6990f321c35d499f96e6267a971cb73182d1fc63f893ce87974b8c60b409b8ad218ac00d809b079645f29e8c5391b214f3e595833f17c94e76062939c803b020400e93bea79b0084109827701ad0a1e0408027249d05f6143817ca7971a8434e8cb08c4b0f0431253c98b8e18d430f47cb8b3a1f2c2ad46258c2a18929e3cc2d0ade309a312c567276a1892824c495180d189631292d5189e41249e2c5390a623072824cc4f186e412440787bd189230b46038f099e12309a716ce2d03554f0e19693c1855603ac16853bf865e0cc40419300971b14bc5c653bd8102020c19853bb817603140fa8790a77305cc92753b781861622980c2e905d600c240fc081103d4b0606a80c305a145f6980846087370e6c0184f0f8d2e3c3a6d5c4cd0ace45f2312d1c707824b049dc934f0ace189429284f5099a0d0c2978b8e8c4b159c3128343175a2ec45d78b7b2746125420e8dab171d18962b386cb0c4a4eda9dcd2c10ace1b2c31593b786861f445d852c187824af42b3853925824b541a18baf172a2dec24a841d1b564ed45c74dab8ade36ac8d653b5899a45f29d9c35927630b8c18753ad82b646ea9d4c4bb09e9247648e87fca74713342a084f4a583159c31292c0a73b03440e69214a72b0d0c19e8b6aa71b056c2ae53398d5a0b8c1968609061d4b7e0e881a4a5ab1a5c365862b23891d463df875124154b261c58434a5131d443df4dcf82b64cea1cccdcf073231226e7cdcf07320b1c96f4dcf87324af25b7c33d16dd279e6e7933913cd47ae36593a2a3970d1453543998c2e0e62544c221043e2a221ccc399189e0e648e582c725a9472e1cc939a933f4e545fa47cd8442087c5494399a75210d41cb801b005a00bc773847b01aa0e64964828708261f34163899f04f239448f58567251230b461b91cb101e1ef48d6938ca3d70b1c517cb3d068e27b23e6d3a9086a0e2c1cb802f1dce11ec06980d5050e1a643658085145e0e649d48435003600bc9648287082647ac2b387cd25114e660ee931a8f9b2fdc6168c3703ba1f349c6c53f184d4d8e304832ca5971a343419398a49f0ccc19782b504f10e66143924f0731267e2af91b5133d493e9d38435005e3b9c06a82c704f2394496582c7273a17041a182c726c53e661a1834513a128be2af85b7249e13ec0c786d70c5209e49c64399a75210d41cc8397050e1a6451785c1067a1b2c7cc869b0d421a4c1718c6c9f330c945694a2fa75210d41a282870d3228bc2b3833d1f324eae31488ca9f333e649b253a9850e4e9e3139304a7470b8c44c539984a2181a927c0d30abe493a7c9cf9313d5273e1a289cea71308745555385a3821ae29b1cb4f0d420c9454a4913896a244a9a1c6af0d254cf610d8b06a49f030c23d924e9f3318947cc53378d2a1b2c17186ad0d254b2e3128435058e3e6278cc0d704f20d7419642879e320a1c96552e386862e0a965cc19058e491e1a18b849e330a1c686833d1e3148be10f8ef49cff39fc4384c578a5a315a78cc28718312cde9b18b3696eb3c643ee49c193822dd2541c221043e2a0a5bad3372685270619e83451381271e1a289c690cb15a49174447874a49320ccc19905350a1e22386271dce11ec4328629050e2dd26e7c343068a272a5bacb75068a491a5bad33925c50a1e22386290c4e1b5443286251dce11ec2d9852508260a1c1a1833d068a2dd48da89d0850f301c61f8b3d185a0e9414348658c2e111c31492c7088e18a443286250c4e1b5420993851dce035421a802f04f24cf49c78e51269e471c9cd8dcf0a660d0c5a786a125954e166278c07187e30dc59e8c2d074a14cc143c4bf09ba0a1c3d58c510e160a0c889533d868a4cf2991c11f09bd4b8e4f38b37236a4d8a923cc4914f246d496f4447888e491c963cc49257b0d0c5d64bab86862eaa923c447058e33b696f8c4890231b2c8e244478c2e2044223869719da3e6421a8561119533b634b88cb0ac61584773843501aa034c016839907160b1c3f782890bd9111e40892bd270a111c9238ceca57b11ec9c44b73867a2dca923cdcf10de07ac9c54dcf86862742676c44710224e146768561095e) (ReplayFast.packedGroup 6 0x13f41b587c1a68e10420f4c3a70ac61b2c3e886310422057c34c81e90f823bcc9d1818f08a616ea3e0c3a702be158c36587d1042218c434c81e902fa05c42c884a10f8216ea563c4130c4507a61d385630d9622349ce81e303d12a1618e830a908f063c380417d8ac605f40c785b48f83063c71a42cb8b821872108c3a702be152c4cf417d89fa114c2d9415fa58e17040af817d05b219f4171821105964df4a0593f7068612fc2e08bc9108e301a165c2e30b8250445958b430d422a12108c6cb074e158c9c7817d0cfa1b5c17185c102be18c4597937d27ee0d0c21c87c1179105f62e0938f02be2b1c108937d074e50449fb84bf249a158c1a18f01267e301c407839d0f7a05f2108d3b9074e3b0c0f585631ca24cec304817105860b2c13c822f003208449e6812f094e06ac8da80a5090a189c9f24ac7a71e17040af8ac7165e50545638b2f074e4fdc5bc8b8386862f225bcd24d06861f025b7c4a923691f060f58563180e12a43e091b5184e15b47934b2f8b8250449be4ac7a7720e9c0f58e5106b20aac13c93c3147b006409788fc908f1a8478d4773827a43ba1e5c33d17890a1e19e8c4c83d31dcc0d3415f82be19f40f4884728160f2c6278bab274228f43e68286947b0e946bb484782be07a433e83a70ac61b2c25883a70ac648744cf81eb0f83150c78e47738ac61b5c22b886e83d307a4a0247119826341a2f1c1eb0bc507a61d38563284a07a22f1c563284507a61d382e30d0a153c739415f83d250149b481e9280a057c5c9924d16f20d0c60244b18c621b5a0afc71103d250141d385630d962e0c6d08d4f1b0a10740af8543096a12943188ee71ee21b5a0afc5631a1607ac0af41e98e2207a44cf83a709520e9c1adc1eb0ac6057a143c5e326ad07a69dc8287074e158c36587d10a8a07a40f592230b6a16ec0b885830962115c7fe812f0032004c78c835b1eca0cb20f4c7f10ee62cdc1d38f1f045e1aac2a2869509520e9c2b186cb0b7616cc0f481e30b0628f43e0818f0322116c1ce88710fba1c8c9ab8b2f158e2fa408f90928f830a1c197924f06660c0410893cc8ee739d41d347119c1a50143888e011bae49346bb47119c1a50145b78d811b42353c2e0877302b63614a0e841d23761efc3e0871118a2099c7288c832802305a3b9cd4f170636041d381eb0ac61dcc92783332676069c00c802f1906211c71383cf027a2bcc10e90cf21a610ec8684b6fa5c6311ca13924d16dd509e5bc833f19f9503e1a18c06a6df4dbc5955405a80a0e9a706ce0d24394f9622c83a7095e158c0f584030b754a260b8939ca43b267c1d381eb0ac6370c6d38dd7097a12a48da856d1e4e32e499d8c4f02b648748d44f27897a1a9c09e92890a16056c3d981a50f4e3c9a609c33d182538361d38563284a38329efc591094216ea911c3a703d6158c9ef4e0d9c1a2cda90ed21d0ab138361d392230fe24f9435684bf0ac612a48fa94230ada071c446859102b60644242855908b638343df53e5874e488c3f884bf0d2a4f940b88563095247d4a11859103221214a07933ea4470e9c2b19223284b07aca11c54f1e3950860618590a83f499472054058ac61b2ca0287d0a83b12fc2628d80850718d414154198962128406b51c78ace13da6d7c5311b5d256e4ad91ba874f471c1d393fe950b0c94542537da82a2e122adc61d12b6156a95ec7e50c6140de35786930baf175c81b51c7a6fa4af48e353a9873a4ea29bed2bd186d4dee1db84faa57b4df429c937b257a50629bdd41926fa0d0c9bd5419a6fa14e462494191679506e27b818f1d5550662e0937d155608747b5539b843a503272dc5c11cb53dae7b585e098574e6c6274b9398562e4a62cc52d18b1505e29f8e08a6f74dec8e05415972a12fc59e8857169d504e5558343152905f631384ab02fa11642b684130aad50461a18c18a6fb4df45d8937d0686313a685c33f1a154d069a084988ed310743b44c2b868630aaa07c39d08b5311e5b98c2a96df2dbc6234f6b8e163daa30fd39f101d0a0e32c87fb0fae1fac77682830c3d47068e086be90af1a8442b540d8d7247068e08eeca817189c40853638f622032944c6a7027a4a22339c6a705b619ca944d2890ab1178e95385e2a3570b8c9b191aaa6fb4df4a04cb9b280f0d0c61b53b980564ee29cad39517d520e641c8deaa80b185c318540384424deaa00c2db0d4e1d7a9fcc15b03494df61d393ff074e4e3c9fc92c70b824df434a940106862d3c16d94030c2e0d0c96385c10c62232ca028567023e2e12a01c3430ad2500ca02c34327122a541798efb2315500e087811f170a15047045401a58e4df45e4938915563bb43ef873704be090c3088c42a7f30e9c9fc93fea41b483416853ff974a0d0c61f53f9a7f2161c9c783a727fe4df4a00822f21ae4e269bd834327114dee9bd8b3ca8034e1c1a18c27027a2f229ffc56f278e0d0c5c753fb8a4e47f29fccb9527ef0d0c61653f58ace4e8a9f9cdd526ba37029f8cd3727df0cf461f461f8b82187a9f6c63518853aae3658eab249d459e1219166a7d7171c352863527d3090c2fb5289a512142a922c49f24894e5e4ad861ca72300bc26b538189c64a9c4384443883a110a792cf2526cb4d945f64b2f867e0cf45974bf196de2fc2926c41d074a4d5c92687ab02b61c449c08332a447))) (q (ReplayFast.packedGroup 6 0x94a9ccc2ad05a94df6023812ea4eb120c1c881788f170024007878a910b221475385eca46b017c03082fca42b1e9c8d4520b88ce126a11ac057046946de2af84b519ad209e32b88270bbd411e21d8656a04b15942314f61a36213d2665c4d50a3d264693a861c92bf1f5c3d385e512470bc42714917865e19f41988083102218bc90a491588ea1f82486c4690a0a1f823e4c46f070e0f5a362c1bf0f9117de0a390d48857230c12285f712be10ac35b869b80ce0c7434d83188857033c065858f085604f466590f0885710ac03388f30d374ecc48645f79342332c089424592fa264412285f70d56248c29790468bef25f412285391341091612285f713421aac4af45f78bee09144d045f79322248c356897d11e6032c05e81f503ba04f486086c5218d09164c8801f00261adc34d856d1ec217dc48a86b31cce14fc18b812f048917de4c88f610d3625f42b78916848f091c2fb4f6da1e23db47f84c5988ee07ec3c6469b932225f434d9399124526464be93c31322230c812895f12de13148db8c59101a056c3d8920b11e64cec486482986860d144144831866e0d144185025a786332a486c33712192646461937d13222682664c491082126469e1897d02261b0435688f30d52019c00f8013132224f4812812f0a6a047c84f499180ce4f6c6648991246a21ca9bed3c300d2019c4d081130d5a1aa4479854d12be4f6c4c8887304864df487053db80d2019c2838503132221cc1219180a79b0bd418c53c3a786033c065853f0b1a399a9e1c6ab1342230c4a7869b25b625ba7fdc53f1ff54ee603393a18d1e1a04185539d8a8e399a9bec50121b93dee3168f7b0bd947d635886069d6715848fa41b983723aca24ec09f0939478e2b094229e6718bc8f14e058c563812755c33d1e6511763658eaa882b01f420a445b88ba1b5422d478d8be61e347a84049809248a29b4c2c5057e035a9aac7d70bc94cfe2a485b498d34ac41ec43cb879631a299cc2b11d154bee8548fef028643ba977c29b057e09fa971c2891ca14b1e06880d30c9d118603f808508c136166be8d8488a7020403f80bb018a114a3f9c6830d0a043200ec0810106031406387f300394afe92a8088a57b1a3c340830891fb07ac47e5289897e138a939c4d12475485e0609216a4db070c91d52538356069c0818e62a49b0b9c91d4e0d9c1a3512911c0d31dce0222881c03102e64efa7bcc6b327b507a688181e89a8f14e46a34b99866a2c925c6cb8d17313dd67ba8fc51ef23e6a90ec6cb0321481e19b8cd2a3bf07141b681f4a323020404183329ee302147b8511f839a0cba887c0bb018e0b3213dc2ab04f5434e36b9355034d433e06a90cea1a3034493950cf81860b323ecc03f0fb1417e0e4923a92d700ac4b54f9d90c6069c0d580811d56040c97d805501123dc61c580308ba710d42e9838b0bd92d5e1a18b569e4f0ce49774f1d9e3642247ce814720d53c6e78c8fb3029a431a78cc14102863f4215ac2b504fd3c0630d826e9d5700bc015923b24da034c73acf3f01112236446833d240d348e6918c069ce702fca104e3585720952706ccf9069a32e26d0c6b11afa1a4a65ecbe5066e32f21b6c0c1017e0db26c2c6b324a535f61728d7c96af0cdc5ab4b8f97362e542b78b8e9afb0b9c0184d4f8cd2137265fccbf17d5342e6b2841d1b91332e4be896f0ade257a664c94f0a4e257a641c567236200c409284f6957f0cdc55f4c13867a301a489c91319a92eae04f845e96f31a441834b3780aa04ba597cb2f067a0cd45ef4b2f99922fd2489c337183122366658bf6908f04140838692896307141b6449d8ad2234222bc31d060d114e0fa81a288570cf449142eb8206069a108c6c7231d07a634e8dbc83c70a1c6a141918ac61b5a0bec0130046019403483cf0821057e1d38563002214949c781eb1e3900ee29b803a81fb477c4b3842b23c100ee2988d7c80231b2c1d3856302be1a6400886d7007618c42a483a703d6158c380403b874e152436583a70ac61a6436b81eb0b7616d42298457251213d40d384cd02f900460af81e900220e9c2b1869116f213d427b86b705c60c5c1748127077a0bac0bf86cb063e0ecc8f38431233200ec32a84b50e0246740c7819b08ce447c82f90ef1cc2037c21e872d0dc6126a01dc6990ac612c2008cb7902be1a641d38bab0d96158c36b81e90022211c59781e3122612d42c884890d7e203c3eb8b370f8213f2008cb7902be0e9c5d581e90ac6304c1d3869928161b2c2b186d70caa4ee435b8593165e078c1088317111a443c27e90a9122612d48778191099e0dac1e180fd0b22467402f905f086a479c8c8846500ee037c01d919903f20e1c008849c988f31a409e8d14908f1a641d385631de613343598846966f4afc59b4c139de608443804bc58d3e37025d5c15f0d320e9c2b186cb09622de40af83a71727158c1de84a90ece13f426785630b7616cc0cd91e108b52de60af8549074d2b1e1338ac6908f211c75541e9933e185c0f44b2f874e158c2da85bb2512129c2c841e983d2267a0bec56327be05f2108c1e3031e22320f4c21103d21a141718e7283d30e9c2b186cb0fa218c4108815f03d22e4c99c836516f20e9c2b186cb0fa218c499c83650d5a1a64597941a97270e9c2b186cb257a1f425bcd3df0b692cbe1de91f50952) (q (ReplayFast.packedGroup 6 0x33aa287c5130a1e1a4a28ac5150a2e48da575d1411f8a052c86049c3829605440a99062904b20944e1811f1375209608c811b1655200619e8343066e2d423d6c8251fcd149e73d90ae8947128c859843f2035128e220843b20310b2607187ad100104c61638131288a0b1c57582c9081e2e5a164c2c70d2a2bac18a85271d9e3a442518e6f00ca136c28285031e7a3d2c0e382c895d71a54163831d15d6103c7a34aeb894639bc03284db0a4e3b3c33a867d1d220c242828503038a3cf47a582c989120b22251c4a31869149e09882c7288a103c0e884a3058e2bac34c937d0da61a5418e826d161a3d1c38085271de930d634c937c95d704c4163944482631a54163831d026108966798337044904c657584a30d320b1c9688c35033604c2968cecf028e3a42905c2f11cdd2bae90580e30c522bac01b8695058e0a0418e8edf25a2023438186f700e20974788944b8c1e5122968c695063a1a640bf812d1869482e34a82c7063a19947a14ecb8d2a3b2a575caeb09460b1c34a8699063a398c61a4edf8d2a0c747274ecb863a3ce2098c04d026137763cf91d708492bae16388dd8d2a4b42400c43b24150b2634b82c90c5233947b2807f1d95128e34a82c7063a37745758017003e009416488dd19ca200407180e101b63d0c7678e4f0946066c0514801803e009446e8ce51bba3a44575869722363bd401b82c9058e0a044008e8d828e3b3a400c4650cee1a6432a812d119207d40bf8e4f0b26129c0468f4310021c1a46ecaeb0d2e446c77a80371bba3a4400f8025005619d433e869905820a040698147025a3b3c0bf8e8d03360c2479a8e4f04a6036c0468f110e06097417b92e111b9377657582c70d2a0c7461acb0d02863a425cbc6951dbd2c3634a831d1cdd149e29384da95d7005c16482c72895149e34a8699161a2bac293852d182d2bae5868695186a2baa586c6970d2a2e5c57585291bba087c5864b978d2e1a5434c85270a5a2e5aa25d1db288930d62948c34a8933ab4753829aa88f0c7470c54458d2a0c7470e54438ade325a006c00d07ad510619981c9065950fe51f811f13c950f608f811b13d950eea1d81dd03ae26aaa1dcac903aa26c2a1cca9915062b2aa1bc4cd26853c0e3148f02a86312542d0542d897a14a426f50778c5650b2757ceaf20ed0c3603f8081061950be2a48700a85b15941e38460a72f0f049da4e0f8abe15247074557883a4e5c2ab51c58d224642838c62f2389106620c906e904740e4884818720f90ea61d48f948fd3208c8384471810602043f4442d88e210b40b753858c521f429b7c9d7231626aa99ed38510e1387e3168e1ea3a718b41e691d2a54b0a6c07580a2a45f1a5c782c62d119520b634b882c9dff0e944384ebb982e0e9460248798cfa009c041801500fe464475d88789c8f19947824d95a45e303a5cbcd95043e2bca529ca6f043e26e2522c34113b926365508c2f043a2cc23a3ca89267a2e5a224c4490e8e1792416c293045d136e0a2814f1d0a149426d8537254a14e40a8814f105a043c34b8699148a03bc7238aeb1dfe240c529942d131a07bc06a93690d2e1a644d9811926dd48be10e8b2a9dff0c8c34a81eb287a0c74727840d07fa3bf67a18da91e792bae34b86991b122bac10f8c0c9c8f03bc7238efc948b05440a28e0a89b705440a78145021e291426d942f245e50c477f837d286d3bf68ed826900963bf2a18c6d3287206aa77fc6990d2a305c34b8d9515e6087c723837d1c39391e19182691c8e10341fe8f051b523bfa917c695063a3a4226dc10f0d2e1a5434c943b287a0c7426d8ecf1c3a2bcc60b8d9504d248ba522d431148950f634a943b063a50daa1dc1eb11fa50e61918e10a86f3ce42038e1ca86b0bc49b952a58d324a9449e543383d616d2932d2650bbd2636369898d01ad50c634a8537023e046c4f54a538d32294c29b8a3902323022529c695184a1a5434c8d810242294aa17c6950a6a047c61a542d8cea19ec0e3851c931b160c4c64d8b8a72362a522c6950d32305c08c8a44a857291408f89ea905b043c369869910594a9633a867b00d2147a416c81f10591886358830e8ab7156c20e86210cda4a922adc41d0ab54c2e1f3930aa7d31a949f44c878b8e18d464350478c6a411c20d481d8d3220728d3c3971e7d084610891a69c47388c6b1542984ea0ccaa13c565078e13d26c2cd8500614ce62469338a23f072c88f542580ba017c0318fb083bf16640ef54238d3e15bc90054218ac605da7b0c5671ec10e2e73a838b0111506e02a84f4a21b131445150898d421aea842c56709f5366e6dd852b1b352de63418b78848311dc12050838aca13f2817d02f030e060481f502fa05e062c8865071a0e2405a83dcaa9201941de80e907b0306422283ad0750306420a838d085030641da554d071030641fa549cb131552088454954158436087461e491d923a196a7d2cfa51782086c5a44fa5843e08745914f219e42035a7bfcf7f02a6051c87745f79f4a054c2fb4fa59fb205247d2430384b209541819236a80b00ac0945401908e04a24aad1e512a942ee2af88209f7f1b8c24c42358bd608d27d0cfa11f7e051c85d53f782f609aa9f2c2a50e7d3e860a981491f414f7e7b28e5106314f6e0a09010880310042dd5189a2da0bdc8c446e18dc21c1a9e1c2090566) (ReplayFast.packedGroup 6 0xc0417a82f72012404c1bd80f506ce05cc0f7416d805a05b2180c2b1017240140df83fb202e141c05880fb25324f6c17a82f728ae404a0b6c07d02d906de506878b07b902b60569021200a007c01283f3056202e424c80ad204240140db807907f6405c02f80b108ca121c24687132032407c9bc83870a0e0f5a056c30101aa0fec80b80ad201a17cc80283f305560abc807901303fe513c17b8ef109fe141428a901f203a1e1c2d4901a86030fec80b80ad201a17cc80280fb003e00941f983010b0203643c380b301ae406c17b847f08f6404c808901f20320ddc3e1842c8b034014056900d0a2a404417b901306024eba28ac3fb202e11dc80281b7016201e402f871326f24c6492e80ad201a17cc0dc430187f6405c23b80ad201a17cc80281b700f2017c05882f50166093698c871324ba4de40dcc7db049902ce1fd9017200a03ec00f802507e603643c380d7203611fc23d901f120e4062056c2ad016600ac05682b90602094a056c15b0fe600ac056878720361904156840d10120b9c1848f8306fa038480440ad8bde404c300848107f6405c8108477200a06dc03c805f016203ec00f802507e64c643899299015a4de42838505203e40740dc8717081e406c7c193d52032100c63441b9856606e223ec47d20350926802801f004a0fcc3f380f920264ff417b900c800301c4000824887f740141fd89771f050fee00583fb1d9e4022287d26b132d126606b90af28991206156802b1edd11be0fa9008884b002c1208f828847121480c420d91d240420b7c46f1e7e40620b6cebd203102e600f802507e603643c380d70902406a059c02b04a902c6058829d0056094c05880b320420aa436d40b381620a74015816c81630a7400f802500560fcc80682a7053e408480780b104f2339432740b1a01a0a7c807829d005609fc1539021090e40642459017070e123480f801f041a406c14f900f054a404c05980b101f600b400b8025063e4c0419590070aa605bc393872d0172108c80a90b9201607ec3298037080e3e0a106c2a720420fcc2408580841701742ca846b0f0e1cfc3ce878516561262104c0ef1c7e38f428a901f04160834287901d0b2a4084104900f07de40548f8846d0922406425184990c360e146ee40ef805e05e493a80ef08ca122480c9021203e10948068209201e186c1fc83fd07de40747c190151cf616541c28ddd0f091096244901f08ca0fe41fe83ef203a3e0c80a8e7b0b2a0e1401c87851d8a1e7c12e91d720161094101945b8c36403a778c2a70a0e17cc778545988da0aa495b506382a640224acc2ab12b114062cc81b5202e11a42078501203931a680a9017070611a403180850f0e0fcc24290632042516c804945900ca03c485793fd1eca0abc806900f202617cc0d98c6912195166a2d94592011516e24883f3001603d420885ab1ea207d2831c2b10cbe516c8319008a8b70fcc24282b1215e51669b38f8289331e1c24890190946119c24c5457857a4ebe1f9929f86ee0dba8f4c2b1253d0d5e14a85af03e900367f3878708ee018c151807b06ae1c4c8f4937928ae4ebc2f9900d22f20bd48028507001a1b129d7c07b054611dc03187870e264de49d7545780c61e1c38993790bde4ebe9d790048c8b186c3224f0185463c02290c5ef0a424034156917905aa0b44a24862d0c320c4480845218bde17cc2909020a8ab49744cb4ecf829240724bbc3f91ced1e1e07180e50f0d0fce1f9901712ee0ff47c149779cee51541f9c3f320091d062078f8287b74ac41ed43f387e640240a38f8328ae3b3a1f9c977203611a41f9900d0016070c0e381c51f06401c80f901301c6141c3a0545792ee406c23483f3201a14140a490090016070c0e28f83200e404c071874092ef25dc2068f82a5570fd480b4977881239da4acc28912ed24569b390088f0f40240058f828db70c0480946438c0609521f9d0050c863e0c1f992ab2041190e00590090aff052476745018a0224542bf86db0f0d0fce73b936720120fcc06881c3038e07148029007203e404c3219011201a25643a0850728ab0fe480b43f39cee11dc236901707e6406a321c1472012404402f80d10c862566071895920354ebe28383da8c87071480982a9038e407c23c81c3200e01e40d680d106ae1c4c9d786e528aa190c2f782591d5a0bd40dcc1b9201d5156068865523a9514e004900f07ba17bc756545185120b427b7c2f504a503be245817880170ff480b80ef20421e648084007837a017c17b8005256e4a64970800b0499001600280071edd513e14e82ad055e403480981ff05ee3bc6126926b1de151367c180f5028e40229b3c1472009469e2359366a167083c13f50b1865642c2857c06501e2035a486c07b05424ada2c0c29f0b02403a2cdc4071cf640540728467081e40742cd87a1256224348024fe7837e40127a5c377202103be8028407202a11dc7a587e10f124974077826d23b6402c00c8fe7055a09543079063a3aa40427f3ce3f1c7a403415385f303f6093480882f706fa404c157886d838a21b27a8c37d20213d2e80285051d9f103c80e4c3581c601c23aad013037a4012137c2a304de1d5431f4b51890a469a180c3012021003e2f9847725624b841ec800f1ea12cae21c842e961b38fc71e86d68a2f200419c833f1795144e6548d37069a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34958820d01560b5480990090556038405640ab800e19940058f8307e638fc71e825d059e0d5c805400d88ee1e3462c81ff201625648074007800e405c000800b1f060fcc80d878708d2003480c93d525621e84055900f01064ff480681010492195432f849b204239ec1538227123209748054101a00a002c7c181010afa0a9411e4101836206f408040aba02e000480d813f015640341049004815704fc13390170002002c7c1901b001a40649ea878323ae001c1f98067055a3c8405593fd1ca2408404082a30c361dec803857d02ca242a09fc00d2032405c80d800707e604fc80682ad035e23b209fc00100163e0c9ea8783258607fc14f857d012640843aa8f01055e4e92006d017203611a40058f830f0e001c02e83f3010a4ff4806800d027e092480782d501260abc81090130eaa24349708777049b0bdc802424987e6436c7b2420988d2002c7c1878700ba40441bb90130eaa0bdc48692e1132d06e61559450801b001c1f9808527fa403480d901700163e0c32f9021054e089c12e900b001a0b1c3e39210801b197c810901b0cc638fc71e86d700163e0c153822704ba402c0db900f001a407c1f98e770b464d9c23741b785562402003d0170002035410486d5000e06e4049880905aa408480d8655036e512c80641b7850211940058f83054e089c12e900b0512403c00681ff036d08f67a59012844f002c7c18787048106e600382c70371082e9e19359053506e606a800b03723e0a003c00b1f06001c867420981aa002c7c18b0d0cc606e680891d5122906de137901f0c36108a09fc00b1f06001e8028147000d040609f9012800306dc8068001012640842f983fb202d00060db900d0002197c0804001836e403400087f9020340842f9901700163e0c1fc80efa03a054c0034001836e40342f7800b1f0601741f982bf0372406c3c38209202e01a41f7901500720004807807b053e07fc077901f0912035c0408085200e4064233838502024012077c3ef202a0fe480e800b1f063f9c105400187de01a4005800107e60a247b2805907be0f8c07791e6841306dc80685ef0be6192481041f984ba07ec01b8c35044e1b7437d41b9801240842f992aa836f17bc1568ea71d5a45e40db901b0cca2024168829b0c5a1864204922a836f17bc756900f07e606e481082a3055a23b40db901708ca1e1c006901f0a4212143319019070e07e4a2490ce83f3002c7c18ea7201600dc156825503f245e4756805d1c7e38f4728900520220404181888b200d06e632f8648836f0ab40058f83016611f20b7c0b900724de437e8c3482db48dc12a413f86f64022084c04b23b5002e2039015081a406c005900907fa405c280859b203e31a480c40b988d21e6a059c0b30916082432140b381620fcc47640b181ea2452056d00f03662432055c2bb0c0223b2004c40d1f06102480e90110f32418a003cf512011001607c91e8800300b41fd9017000211940b7400180024084002901f003e009400393392011001e80281470afe3e0a000d005002e0004804814723ee3e0a000c0b30156001480f801f00024014056900d001202c41fd90170be6001c809802500163a2c1bd80f51f06121486782d51d32097480c86550f12402c36f828928b618fa059c0ab000a407c1fd9017015a40342f980090002401405881b70362109480440ab800202b480683fb202e401405880ab016640842f98007055e404a055c0d5000202b48068005203e0fec80b900501f602ac3c3901b04920ac4155813f2042403c38c85f328a902ce00080ad201a401405880fb057a0adc809900f037a0bdc7364001800a407c1fd9017200a0fcc27f8505203a00043c38009203603542d4400187f6405c8028505203a13fc002901f003e009400081b1037a402480985ab01663a2c1bd8ef68167035466240018002404c15780b320220bd400093af202502ce002901f016602e4810816d091a4d24084400187f6405c8028505203a02b4806805f01620bdc05c902102da4adc9b586f725c204241e981b900021d020dcc0ad201a401402f80fb047a1944036874082134014058805f256e4b8495880ad201a0fec0dc9016817302b480683fb202e401402f80b10be60934002901f005a01f48f09018816702b480683fb202e401402f80b105620aac810900f0be601ec92c8996815b0ab40569007021600b400b801f004a00ac71f8e3d04a609542fe8da08013007c01283f301b21e1c06b847f203500160158005201a002415c8f6f000a403400482b9200a06fc1fd90170a0e02b480380b101f602cc94c807b2162403a059c02b01650026002900d005602e400482ad016702cc2f782548013404c18083fb202e03ec80280b90d8a1c6c9bc929b000a40340df8507015a401c084805f016200ac94c890d0012403c1ee82b30bde096c70c896086030fec80b80fb200a02e4362871b26f24a6c002900d037e141c02f80b106024a644869452860302b4803810b1c7e38f415683030bde02ca05cc00509024032002d005000a0bdc1b39012800b0fec80b80b9204217cc1809005037e141c05880fb0166001494c436787f6405c05c90210be60c041f982f5253e4042180c3fb202e401407d82ab055e403c80982f70a1e1b1205cd005037e0fec80b8507015a401c05880fb07e60ac405c816d2532) (ReplayFast.packedGroup 6 0x1a243488baa888f10742234c0b8a92157c27e4bd5a36213ea5b5c38316d52eae7bc8d84972718d458e4b6b80c611dc95945018d3e1402212cf23084a409c22090fc83ef18bc0fb4b619a120cf460a42d381ea0dec1694b478b76071c2d945578b8e18d42ab47c18e0212d43e042b78f4e0ada595c69d190d27ae19d833713d52c360a5914a95d7052c89a4a439072379a498c7a11262024230ec43b0c3926fe1a28343137d285e10e821f167928366d385351bd9277e1d29335059126660e5848525fa48f24cbc09f0c5e45f24c5c4d1025125dea13868d1c092586206846292b7125432d49598a6648824a2c53f025924662e393e8922b05247c8490da87a291c08c8c189217009409442b983fe0ae43c449078232046c5e74901899a04ca476d42b0236046460b416d8d1e05b2474c5371a8d222e15282a122c90fee89c913b1f8a448c89f838300860fea435c34514ed21a6699833d18752176342867d0d161a448594827a0ae0cdc1a28a16902320445e8833b13b920461a283371415142634f84c50ade1ae49b185088f6b1a643da47fd8d4e32e23fcc33d18911fce34f8dac8fb71a64a1b47c78d963e720afc5dd02bd00462ee80108f8715245c947058abe1c121abc56106ad1e8623487e08f3f0a2c9e045178502145a3cdc56526f51e6629f8e16803b00a400e41e98d6e07a21c3c19b070d012603280488727051478c401d802a00721c4c389072613ea3c6c05324511e2e2b085ba832f072c081819702ed1e2634191188a97157c2a585b28f0f049c09285d68ef7103420387808eef0e942998e228ee7492c35f47558b7e4fec95382c88e2718a440e434d869a1c4a3a9c3a70b9718bc40843ad8b7e172c1d64741a3fe262a396c6c7227d1c6e27f85868413071c10447198b2e147a128c25104251c5e2078f748e270b7477447058a9613da37ec5631c8a372a37dc6ed0d751bde2b192188dcb12fc91085590dc3043c9fc46df8ac650ca36ec55f19ad1b6e31788ca8d8b14c43b9458b8b1604ca337c3a523fa4a9c2ef46458ac24d82321cdfd1c0618d4700463f8d5e147a2ffc5371b0517862b284f48b5301ec979458b8b1616ca2cdc5d12685165607a81f482db0c2418582b902d9163e8978581a1b2051c7ee457f883a256c30e457d866e2d82290c7fd0ea64fa228ac73905e5143e1e8851e811f00fc1d586e1011d1406296940c893314b44c5448da29a453c17b90cc8917313419b8cf68737049c278839a890312f434f923288fb1524097446f853e176c907899888a30d1c1a08b6a885b3fdc21e8ff4884b3c8c87b40e9a87e046c08c8c10814f03a40534423885e4cb420843fb986a11a442e43f3834e01340d243df80a6013c0d443dd874a4e021ecc10725b90f4e0818176870f03a41b3c04d01450d5e33a867f23b10c0624a8656859b1f5c3ac866f0bc10b261d285de857b0f247ea42bb843e2c12159cdc9185a1a746e886a1192e1a7c6d68b05057614dc6c38ef3021e0acc90f8dcc8567174415942bb960a1a746e886a1192e1a7c6d686670d7e203c3eb87a7231637342e882b31b0e047c15bc66909bd0ace8f592ec85631824310429f805a006c094426f84de046c08f89e884df290c08c8c1484b7096c51d81191815096e08d811f13bd09366c7824d0a6e14e46bc42538a6e362a126cd8f049a36c20fbc4a903ed09366c785351b01092687690a702863fb211ec56f1b81089e0e5923a841b0b8c9264151a5f6083483481511f5508360a581451f3508268f6858e83ff1a0c348830883731ab418441b78b7e209a0d7cf7f15d504fe1de9082820318b42f640ef867e2e1a05ac52923f902ce5a38343177d02c619c8bd4815b1b2c40e40ab8c5e2eaa006c68f0d020c1a005c12d1ee9002622892c8800f154c382400180163e0c058800b1f06001c004901b00024034156860301650006004901b000e01a41f980ab000211b4233902120320ac404280d6800302ac808800700d20fcc00090210562024c06b883306ee4ef2000c001001a403c14f800920361e1c0058f8300ba02b403d92b725c2265c055800700d20fcc05a9019010a035c157824d202502d6000800d201e0a7c004901b0f0e002c7c1805d015a01ec38986e50c8902b6055800d201e07fc808800700d200041f980b50eaa0abc1bb80d701260b5416680852042195414090190c3609ba055c00d201e07fc14f800b1f06002480d8787000e000402e80d508ca1224241848b203e40648108fe70c3601ec38993190dca4e4c31f8f010caa0a04168400d80163e0c006901104ba402c004901b0f0e001c034805d07e63d940dc81b70912120c245865506fa0ddc80f901920424024809807d054e06cc8d3400d8012406c3c3800700d200041f980ab1eca003423284890906122c805901f2032408403e8f53054e497407740ab8012406c3c3800700d200041f9900f00f60a7c4a292e124ba02b405580d708ca122480f80ef9d824012055d00f010a21a40559018815b403c03d878700163e0c02e82b1055e4084809875528b102ae2ff90210c3621aa006c0092036001c034800b1f060fcc7b281b91232120c32a9015203200e4164400987ea001e003800900163e0c20480ee8013001c332800927324032004d017000e19941ff90150706002481084770002002c7c1805d07b2)) (q (ReplayFast.packedGroup 6 0x185442d88b71302047c10f8f9720ca052c84940a380da008c00380671ece3c7c188824311e501b601180131ece001c00f887f025e019c2a280650fc222c47c08f1a80d314147e5402380d2019c7b38013003e008c09489cd0dbd008e03380230abe01a427e8007019e032c1ff85910a95008e034806d1ece001c1888067003e004c09780231162028c29586110f89028e46b80068047004c00f812f00d2008a036c0690af6019a034c9e3000d019e00381130ada4e742154021800e004c010903480b718cc37d40239ece01940a8837d1e39001e43988c3000e091434d8007048a028c36986d512fa218c06780cb017a019c032805b0046007c009842b1ff604bc09b81f10326067c2b48431075201a447788bf129624e44b6811f1f36425c83490a500de01b411f823b026a04e420a4069819e008c2188013003e3fec097813703a201a444f8893113a0bdc4564069819e008c21880650026007c7fd812f02a2149409b81d11ece01a426091b3101e205c3d387330686167c2b6852309764c8c494888128620b1c4a444c180ca0544292813703a2234c46c811f0f9e429483985530b3d0ea606780cb0b1a321a17bc5332366203c40b87a70e664d5c78385a0846314b4a11412ba2c2400412e91848147028c00382451ff610aa051c0070856028c1188e6705ee007c009812b017a001c06581f112fa0c6441b840923990bde7b3806900ce1acc6438e1b0d224caa118c0071ed1028e00380a305ee033c065858d046223ca17bc9a10d42253c4b792db118508c67b3806900ce10ac64386b31c360de47c740cd8272070437940a3803e004c051812f063204da051c013003e04bc00382450146187c0d58f6710c6019c14b86d70cfa0332051c1ab10c602f4032801300423c3c11980a31106029431386d702fb3b1c70a81471d11028e1638f66800f3d9c05182c70146184c00f82f7014612d42b0855f02fa150c2d185631036032ca10801300460f3c0108231003e04ac067843100d220dc4419065211a422c848908f20de000484a8441000d0bde05188630026008417b8319045a184c33188831dea1b5a17bc2f70026007c0948021045a218c309866311060ea441b8e690dad0ea6431882085ef3d9c033801f002607ac4e3812f125a19f433a80cda6561302051c0cd017a028c17b84e107520b42270cf670196007ca108563267613821d4c2f71ece0ea4431806710521b5c33e8675265520ae0a381411c0d20a67b382f70752028c065801f00260df414682971ca2138447e81a7025e49cc2a486578266193e1ff85ba89c320c441543a985ee218c260861f09c21b5c31683a889c30bdc2b184e08c3f033405e82d08983019c33e867506150ea69dc80cf019a01a4033864f23ea186217bc2f711de028c41783a911c23d9c0f5886300ca130418c8137035e219c292854920e21afc469861f119d130643d834311250ea647588e71a8e182c47140a385ee028c32b41878a6e046c4ef40a3898220a47b38835030e004c00f817f025201941d480a320ca3e5c1be814720f90ea60bf8837023215242af8e09181622fc45988a7073a1a7c0bace7f1891028e009801f02fe04a443180bd00ce019441d8175014618bc36b8e0704ba39aa0bacf67003e05fc0658067075205d417183590c4218621d4c0131ece007c0bf81290002019c03283a890773d9c0bf80cb017a019c032801f002650842b080a300020ea61be83a8830f004c00f817f02523d9c43180cb017a019c03286970c5a383c36b883728421584051800106fa061a1d4d07b04ba0ea241ac0131ece007c26088630196008448282330c5a1b5ca10933b06760d1444b482982fe0bdc2708657868a224a270c06500ce3d9c00f8013060a0dec0948f74898305fc414834710ed061e1d48aa904ba061a17bd3cd019a02f403380650af6150c2a484c105ee257409e90d91f56097486682d10526102420181f7204643b487384411271130600f80130b5604bc09b42f78a4a46cc40787a70a92150c7b380cd017a019c03282f7027a43647d5825d0812100c86691b521da439c168829303ee408c22084e085ef205c38f880f0f4e164c034893d12f220d441d84c121d20bdc32b483b827243c40da8154906b3d9c032810f02363dd40f5883a8983164c7b38065003e004c26090ab106a3db232bcf671ebe0dec32b497980d2019c03290d922da3f748ba81390286130623a84c08af73d9c009806502a2007c2bd81ae925b3d9c43180bd002623f432587f5014920d60f5812a8f8b216c49e87c511a51f8603388b1213d1f167b38067003e004c09e90e1116215ec0338065027a25e47d3457b83d604a2270c929125a1d1c41a43d788d20f5a260d2210af61f1495887e107ae13042704d818c5a20726bcc13d218d351e34e8cd699cb18d46244cd78c6a1bea0bec61302f933162a89140990f01a403387891c3513c62788b368caf01a4033865698d31aa42d649e38a8e153c2154657a31243ca2e4c6350cad0eb62e483ac939b033c0658590938f157ca17498d938e278c5994823939a0d1459c478d8ace13f230ec6350c3a195a3a3c11b2859106634c884709da1e320c5c7471319061e0c58418830306040c38183210d060600081812089062e411818b030240b262cd3c7186d30d603b807d20652eae359851f1092) (q (ReplayFast.packedGroup 6 0x346e35086b9101e1e9c5f6811f2442346a733c6350601392635086b9101e1f5c2b393b51c8b0e7419e8e3f90e230fa6cdd24117d935f6a0685c1267a289e10a839d158d24f63f5940d0b824cf49cf8215073a2fec563801112791bc668186f117d9287e5f78345144d18f62a4891b099e10d419e919917f6107460d463b97ce0d1450f45f5983e0d1452643d58b8e18ec1ea85f4848f171c31e8246986b0edc13a81d8944b28940ea92ff1a4930762b3922e8ffb35f44e041658a66059211fc569047d14b634f87fc8a1314b428441b581ca06d2169c2af05a51f1e36787c6920301e461a479b899e1e6a022c045252910860ce84ef02590e6e36684210535011600b817b0d9e1b2c022804700d90c46273839a83730c440dc47cf8d961f3a120c9011b35077e1538240836b06d40ef4245827a308c5fd8245183938f67928e278022145a563c137158e1272512ca2503ba297a711c9e113ae075c5f549e1868207744f04a239d063122228c4511445282e2988a0a9c2f18a485d4daf8036027402a917c879f01541e74097812e3ff2125c4c90495331e29285bb04990bae0f5856305d623f2660c54910e52e9e2a486c495030e9c5404139873a04e2540ca81174d30a61d3880085ef0cf46198c2303ba0bdc614498f931e331c5f9498f866a263a479cd25067a30ba39dc8f319820cdc5f645cd8a7236ba125c761027a3ba417e81fb054a092c39d86510b9a131c3304d178d8a345a4c2c995195626126bfcdc1098a3752109c2750425359e29885371afd26ee6b389bb067227526f3c34513592d961a28b649ac7443461649bd868a358c4de4ddd868a28026d8c34113f5218e36588629b4314fc7094021a28644fc81e9139227600848604d8f877a118a6c6c337067a330a49cc53712710fb628e83ed0a45322e34e8c8a92bb1a344ae87e0914712fc4514d8b8a6e365a6c2c5371b39341629b8d04934b0d141a189a49afb0e9c28b4bb39e4e3922591cbb306720cdc5914bb3967e0d0c5d946af8d5e0f9c29f8fe097af1bc46034b9989a6147a5accca30a663212599c1cd0a3520065ac8bd706722cca28bc8010a2e2e6459345978b2e146a66cc53119b1359e1a3833b1649358e1a1937699171a7c3508c8a9aa72aec5af4ce18c5e20fa643c3191b952e9e59c833917b9162e2c2858a8fcf1a643f3482390462e9c1a389e893572a641a289aa96b30cdc1a18b58990707ac1d34a8b95160d0c551420d841a0c3a5eac0eb06cd2f46027805303552eae01887e11ef12e9e1a1882296eb18b490e4b5f966a0ce41a38bd9074e279255dc343066e0d145ad83a713912aa629b85391b192a061a1833710460e9c5af4a7fa68e16ec25b879293c71af440787a70eb2273694582f2885b0dfc2da842d0b7526de19b8aba9343125456f498181a225f605f82d092f30ab407c82d092df0d144db496d8182035425c495d824a42124a4c53f129214724a7cac9067a2a824a5cba70686310a4a4c1cd27c124f65f3833517a124e66c8852d1b0524b693a845a92531acc26688d2920b0f343f04303855a0c0a480c5370a6235ea479c335067a2f5a477cd671bdd23ae29f914091cf0ecc31348e3974e0ce467848e191c20cdc1a18a8091c32a5c19c8a7e91b302fc9db42b185c60d641588e5091af0d1455548d38d321a4c36784f6919f0c8c14d48c3955622fe19e8ad28f0f159c346878709ed22de87681471fd922ce1718308916304c486848ad867a2aaa453d41b09ed17fe29885fe913f14c429c8db2913b0ecc0184419882a106406b489785c60d641844893987e220e19b8cea91030d8406b487f868a312243dc10f2109162e266855f0b1521de1ce86458a7a24022c5c53d0b1512be257878a87e7158c0f58dcb058e49dc0e681c9236a19140d383f31c4d21ce18c86fc90db027c2b481a68dfb07ac76186fd0dbd04e62b4813890cf43d47f981472289202e262880a90c71c4c1d3485f8a5a0bda42dc49521d91f9e26687e6907717dc41d912d029642f241dc5f71f8120de41b843d907610f421d905890774634220905a8027004c42f843b08823e3241bd05d232e10fc8c7406d80da06a241ace270b7520c614d882f81d60b52414d1e524910286050845a883307b42dd4007800e1062410c00717a9206e0038baa8f0f001c3c346fd800e1bf21cdc00707350f6600383d88baf001c2eb47e7800e40da002c00700091f8e0038da08fc3001c6a947cf800e495a3e2c00727bd1d060038f608de7001c9b4469b800e4ce2326c007220518ce0038f708c4f001c641461f800e50622d1c0071af915ee00392448a97001c9804545800e4efa20bc007082d13860038f648983001c670442d800e1f9a215c0072421035e00380d6882b001c8dc4031800e00c21dbc00723610ea63f587e285ef15bc3a0424583ba50c211fc6db02bd08ee2df86a3283d070e33682c882cf18bc3e84165874a1ddc333866916ea177a0a8d39f1ac5028e29b80a28273027c24e81a908264e3209bc62f013e0a6a09ac6ef0cb1044e93f87be819f107432640cb82ca059c93e40bd80564e42051d39f24f501b693681aa80cf070c0c781ee80cb0edc2f0402386f621b2010c5071261007e07c93fc802710b47c5400790e6028c036802300263d9c003801f10fe04bc0338f1f0622151401080650c22) (ReplayFast.packedGroup 6 0x1ae440a870f115a4fac19e929283b7085c0e9cbf7012a01bc0e986a10d72205438781db15a64fac3058d3a84471a5c5ba41db8d42347c68441d38d421ae403781d303b6088c19e88150e1e4fac949422383a6085e04a828683b722b40e9c09500de076c35086b9102a1c3c56993eb048a01bc2b386b70636074c1a18217272e2e9c5b34217812a01bc0ed86a10d7220543878ad327d6085c60e806e83b72fcc1a18b710c5a02b44c741d383a601bc35086b9102a1c3c0ed93eb044609163058bee84471ff435086b9102a1c3c0ed93eb183a085e3058d8c83b72a643fe8337183a2ae20e9c09517e6263c0378095068630745b8406fa45a074c9f786a10d72203c0e987eb067a01bc7138d7d0d4230640a88c0680df01bc35086b9101e1fac6be8e2680df1a8435c86b7063601bc0e9880f0fae21c41ce8645174e18f20e9c06f012a1a8435c88150e1e074c6998acb27d634bc0ed86b706361abc5d38d1083a701bc35086b9101e1f5c438839d1dda08542e085630fd61adc18d83d5158e074c10f8be3273e2f949da8ba717cd074e35086b9101e1f5c438839d0b822a64263885702df12ec48d40b9a5ee0a6a037c6b70636025405c816f03e61a8435c880f0fae074c096821700de2894481908080df04b435086b910321cf440a86ef101e1fac3eb86b710e232ac19e89e12282420430c840f07f209bc2f78fc5227601bc32c83750c720d3c5b54217825a07cc6cd82230b824dbc93481d717ca046c84041d38172074c35b831b03e60cf44f088eb07ad05be0f9943b22821864207840908060fe42f78fc5227e44e40b7913a83a707cc35b86a10d72203c3eb831b1b3626ac2e0936f0446075c8a0853f048e18ea0accd49092a362205cc1d302b21adc04a86a106360cf43fe80b9042e39e461f86b9101e1fac6be90490879085e35086b9101e1fac5b0886902a235f460140b9867e0cd419e86a10d72205c39988150dde1c3c40787eb0fae136472482f71cf24fac32c84910c720fec12290ef08060fe420790e721d23eac01c80b907061e0c96186c907560ebc21d8eed042e33cc62841d382b2025435086b9102e1ccc40787eb067a1ff44a78aa7154607746be94311535056604a81d30d421ae440787d707aa1fac0ac81db1afa13220edcd1b1a05056604a81590d421ae440787d703b649a41a641d38d6e18642f786af03a634da1fdc3bd0f01088e692926917d5056635086b9101e1f5c1ea88150dde1fac4068ad110a62b2c54c85c11dda21c46be822309922b0430e81588733049c09287e0812b184c04a42198f0218cc05540cd867a46ba04ac095187e0cf40664095819a1adc18d8219012a0e6435b86a10d72203c3eb8eed10e20e7427f833d07f60d047558a1d0d9605444ec8543172e1fd21fdc12d042a0c6c0f989e122824204204860f081e0fe407483fb048645e489743998d421ae440787d710e20e74322833d03e6278447540959c7a0334261833d04321adc18d86f10d421ae440787eb1afa0cd41cc8095087b30340a88bfc812b1a8435c880f0fae1fac6be8871102e1ccc0ee931b0b4215b404a4399979e05445e640958732301c1ce843b087a314489e809504ce4c5c0fa44c384321a8435c880f0fae21c41ce8daa8433033410c84c30d420cf41a08513027a2772289c6b70636144c1a08eab143a3a4436581510fea2762289c1f313c23312261c699067a0f5c2af8eab275627021ebc6b7063607cc4f08a45048f04f48604219819a1a8435c880d0ec2203c10c833d07ae0d342618011048d130e35b831b0a26130c098864a8987103c20f434d8d421ae440783d70d6e15441a643d7927a30221a6c6b706361b12123c34d164a4e6c54b4219819a0cf435b831b1c4e309c09e8e930e25033635086b9101e1fac3d387d70d6e0c6c0668d9b19563bb44388219008613fc123812d0e3e2a644eb889b17ca085c08d83a309be42a4261840907f2194485390a30f060f5a123c6a10d72203c3eb83d51b363bb43148e7703e61c7c4eb8beb03ae23aa10cc6a10d72203c066863b0f4e1f5c7768219048e275c3a38be484331a8435c880f0fae21c41ce83d50c52086435080cd0c761ae440787d71dda1c7c7118beb10be2fa238fc345263d033635086b9101e1f5c1ea80cd0d6e0c6c69b86a10d72203c3eb83d50fd617047768871042a0e7456384c90de3150c289cb971e92192a264c871073a17043508dab098e0c945f58be30eee2f92263cac302a22b021ead3651dda092e5419439043a2c9a066c6290d421ae44068761019a092c6888bed03b604f416d80ad0a260bea125c6290d72203c3f587a70fae3bb44388d7d073a08641238be717c602d45f24247843e0bc4561942d1589086685d86891235076e3788d10819b183c06641d38d421ae4406880f0fd61f5c6558eed10e2010c5fb81598b821d8435082db10ae0c9491a824b158903360668acd1a2634bc5f78d27043e1402066c6a10d72205c39985c717ee0b6c0ed81d3263616840668d370d421ae440b871f043250d4071815883b72b241928d2483a71a840ed81d31a6e086640787d71dda21c402187eb1956205438782470b8e203410f93710432214456284c9098e0f5493e46ed98ce31ac45e86350dd939de85d853d1e9139b61a08a709cd719248d14d1fa5b6347a5e5c2dd1795)))) (q (q (ReplayFast.packedGroup 6 0x21da429c5c710a521de20e899090d326b451f93eb13e5214e31a841d092a26421d4c41d07511fe63fc8a39098a28ea20dc53919b10ea620d83a927d52146844937527d51fc629c87f090970afc1be8819882a16ea3fcc4bf097a29223fac7a50ec20bf2392c725248d1fc62988a4a8fb71f6c64786a3195d1f6e35286a71b751f0629c8531170d1ec62b4899689634bc425881a688b340bc83a800087b30f6428e4217842e11623c3c6a102a107560ea878703ba299a1e9d24f04f20f4a3c3c1d514591e0e1de902484f3034413c94408eef0e9495482c88ed737349928d968e8f1d1c0a981491f591d1e7e3814b21850dbe196944106dd1cf69f98dea8e3f36948fc8da28c7b18f46f24711907237a20eac1d703aa34aa378c5910b711bb62f28e41074a35b2364c17908211b1632191a48d0b4d6c6e646478b0e191a32ec6431095192e31a8df28c8f18ec8d0463d9ba215bc6de463b9bda375c2b78dc28c671a1434885238a3a0fe4291461da7961aea1cac3950a3d130e36786cd01120e2c26145d783620c82293d1f10a3d10ae2c28583085514864ba825d11bd128e25185272159077e12e81de8a270abc16844c9a2e6052c86c44c78be6400a261c4631dcd07c606080d103e112e61448646896b07c406882d0892f11fc2da423d9bd608f46ea445181aa4b5a21ec0f709710fee3218e6a87af38d418543d586fe49dc157897c8797148418043af8abe153c26686ab27460dd61f7851e86d716fc4ef43538fc2168c44c434fa0ee0f1c4ae434d8abe13f409984b5236e1f045a3836a868314c46db43179caa175c3f142538d3a094a17bc78723d50ba621d844120c104864e5812116fd0b8629985a08387070c4af4139a4424d5c087813885bb020c03f829a8597170473f8a271dd90a1e19b8cba848f32ac1658c510546197210bd2750821076e2e085df275219820e9c49726d505be1748275019b0ccca2083d280df0334037853703b605bc6838341148105be0ed816f00de14e406681d3042e19141ce855f0d5e4e5c73688e5068229b210bc87f14c5074e0668d290d5e157c3228d39272e0e740e941db819a01bc29b871102de0334624833d00de14942b384cd09ea0e7406686af272e34e40e9c8e51a6105be0378531019a03be3fc8d14819b0334037853701de05bc62f834113e505be077806f0a7214c406681db048e05bc10b81d2848f318463182178abe4e5a0edc0ef00de14e40668c6d02de074c322839d0d5e4f2c73f8db083a70d044fc416f8a620d044fa40ef80de0334298853703a603ba08ec39d021e1e32077cc6118be1abc6d593cb073a0f0473f8c64819b01bc29b80ef019a1fc2077c0cd00de14c429c811d02de03bc2af939700de0334298816f067a0cfc59640ef81de0f046d58341067e27120b7c11d00de14e429880cd03b6157c9cb816e83b70bdc2b38450823b1a840ed86bb101e1f5c10b82e100de085c29881db048e05fc35b83170f86047210bc0cd0ff9076e03785390a6203349ca86a10d76203c3eb816f0c8a0e744388f2482df2f9c1a18b66819b05bc0378537143a076c037853102de1a842af82170d76205438780cd272e182c309833d153e30849f58c22819b1a8435d880f0fae091c322839d10e20332123c33d1489085e0ed806f0a6205bc10b855f272e18ea10bc1db00de14c40b786a10c76085c6cd41db80de14e48e7816f80de05bc0ed8537067a30620edc06f0a6205bc2928567048e076c2b39397050e0cf445542878782383c48d81270d1a1d04114810083b74e5c0ed42478ace01bc29886a102de1aec40787d70d6e0c5c0bf82470f860b8408ec6a1067a0a1c60f82dd02390b867228644850f1a8435d880f0f7a0cf460f8bfb114a22a42e0811d1cfe470c33882e105be0e7402183a11236194c2678c1b0e4e10d420e91bb1cc243aa123c5390d421aec40787d70a4a076c26684f5073a0cf44388c2e83b70cf49e2416f80de14dc1238cbd048e01bc29c85310d6e0c5c350856702de0bdc1a686bb102a1c3c9cb81db158905be123834f0d4205bc143434f85b62f2a1a6c7c30d32192c8db836927ba0222143c24700de14e465f424780de14e429b86a10d960a1c1238be51a021aec40a870f2472340c34b860b0c9634149f58d08848f0a1c365806f0a7214c435b83170d421a642b382470d76205438782f70c96076e9cb860b03b64fac68942f7a72e343a123c6a1048e1a845f592391a490a1e0378537158601bc29c85310d42159c5648a99158a0b6c9cb816e848f05bc16d8bed17ce085e43b8e7e82df34dc08ec6bb101e170473f8805073a05ba037c06f0796085c08e806f10fe28a210bc06f0ff104760378c49067a01bc08e8bf083830d0c624411d80de04746988c490d424d346c08d0725b6347208ec06f189201bc490891f159e1a8435c880d0f621d8440787a70eb21f5c16d918b043e0cdc9aa866d0b861714973839d2646043c08e81111a0e1944842876b099a311c68a82fd05f6142c15281c106a5025625592e480df01bc04a81d3867a2f2204ac06f03a60254632860b0dd9074e03780950c26319204acaad176a170410f8f6a80df01bc10b809480df02540e9806f0d421ae440a870f13564fac3058a1e848b17443ed41db8abe15249cb8d16812b025451581d383a6076c10bc06f0d42) (q (ReplayFast.packedGroup 6 0x149401d835f06c210641e0855f1c1e246c30586830d2213444d044198c160f4c01d83590d72184c120403b8d7214941e9803b0782157c309939712361a0c346869102024b044c08eb708321644156933f06fa0c2a01dc60b07a61ae4309803b04832f6c4138d471b0900ee35b82e31ca2099c756830f0d6600ec6b38b2b04811ae61e986b90782157c2a48e0f1236182c341869109a220e41af8361134304a400c80151c6a20641bc830a90731ae41e0891b0d1a04042a4855f272e184c1e992c113023adc20c8591055a4cfc1be8b788d730f4c41c860b0d72233434786810baa40a47a0830e919b100c08046b99072182c16383d3119a0d6435c869d132349e462146b98d7220545ed88270dde196431a8991252d233641c860b058e23345ed88271a8e265e53a8991867633c2466c3d3025a20e430582e31ca23ab418783050d020df408084071e3920e6309883907a6184c37284711ca24cec74382ab00564b044c09421083120e62a183d3107207a441188e513ce1b9435f8e51101e20541338b2b0f4e1fac37780e91dc6489c52788cd1aa90eee1ac86e486a70f341dd835292fb159c00b812700d925d60448377083d25be99d81710b2124769a88c48900707ac2b18802909b0d64728860906090036442800c8b6f157c2db85bb0a7a39ca41cc2b10dcb26fc4dd425185ca09422e9c5d30111193e40a86ef074e2134540405980b200c2272c4030c9d0f4e1e984e50dca20e460e8bc9066e3172372c4e50dca2d6427286e50c2632dc35f88150dde328c434c95b18f51b961e9806f0d2e158c41c862d0dc920e62728b83169d19361e283b50c99139643484e510721a8430586bb102a1bbc32d86fb10de18d458c486f96161254570486989ca184c58f484d909a0cdc1a18b5715762d747338b52909b3124058884d1cce2d7a41cc3d30ac61a5c41c862d00de1b9636b86870202100c372483989ca504a370c3ff2569139637083d309ca21a441c862d0ba621bc6c048df8ace04041cc8f7a90730d0c1d3833716c51b861e9806f11be139627286130dc2182c350883889cb14dc27246e189ca1b8431683d30c261a5c48e81010d0e0644554491d8c26139429283d300de2aa4372c3ff0ded139637084e50202174437286a10c2620e435086b9101e21a416d86e109ca04042de88050ba21a5c31685d307a621bc3728191097e24744b78d5b10a235624b7c6a112bf1ae44aec8150dde256a48ecdc710a23712272c6e507a61b84316869710d2174c350886f0322184c272860b10731c7c37d44e5873a1ae440787a726ae35741ce86b9101e1e9c9ab84e505e2182c32483ff0806458c8ae849510711b9637088690c261a8435c880f05b61b941ce81010b7a20146ea84bf1b491b9635086b9101e1e9c372486f8d0e022408084072642107a372cdd526ae3692370cbb310d20d0c1e983a700de1b8429286f709221b7c2b686130d421aec40787bd123a2ea45bb8b8111462e42370c3d30c2601bc1d381eb0ac621a435086b90686203c40a87a70f7a1bbc3708b95170a0f4c03781eb0ac61b942b6886f129f124432d46e197522ddc5c086e11721237e35b8cc090d3184c624860b189a21446214853874e2eca426cb2906722f32370d3cf0dc248821eac31907a902c60588b3087a7184c434885307a621a44269287182921364348c4d10d20d1453b89e905b6296c25f884d251d21a643488df068a2edc6248345177a10743058f5b1785237e4ff89f113ee10743058f5b13f921a646f834507a6253c3508868929f237c1a289b911be1a841a2894f25b629624a7c8df0d421aec1a288150e1e4fac95048698d7620543878a410c1621a246fcc49155621ae428929290a737745e344e1868a0cdc4f743d38c16184c1e9886b09c2214c29c893c90a72efc5e38bb7178631244298bbc89c3237c1e0886b0a4a182c30983d300de253c4ae862d02021a3434786810baa13e41a287f10a3e0f8c162836705364bbc270911f0a4525764f3882310a22aea4a7c60b0c26312429c896e91bf21ac1e9853912b921ae305861307a6257c35f88150dde21ac46f893d129e0d145008d4713f9253e659895b18e9237e5e38bc31a8e3122435c6bf102a1bbc4ba897d10d64a0c428895b129d21ae46f895b10d525f61a28a6514c2214453149758d7e20543778c4912de3134428895b180125be61988511861257e309860b07a6257435f88150dde257c4b789750cb6351c4d04975868a26d24afca9b154e31247338aa492bb2484550494f868a28ca49ec34513f124861a289b087a70f4c1e0861312361a340808822923f07342c843d38abe247c1e08e0f272e246c346869109a20404094801907a626ec1a283371415247e32a855f0d2e0f047078549272e246c91f86830d1a1a44268860b020204a464580470d72205437792c10cb64f9c66448eb8a6e23965b289da91bf28d462448cd868e0d146249047166922f61a28b3c9063072c06b424f9d5a093c41848ad8d66147a455d2a506ce030413f48399072371a454c6df081246d2452cead1929226e74383770659061e0c385370cce0542424c537148d0e361c6887e8bf717ec42447c18646103422d4029804e00a42ed46e78f822e32200c96d2195029e05386e70b75012e02591dd080121fe8f288cc8e4b1a9c39248778c6a) (ReplayFast.packedGroup 6 0x44e0438187001a377c6cb85330d7e203c3d3800d0e52373205ac087030e093c006926f043e0d145348a79014b1704045c5391ed5021e0c3808b0482021c1e98abf0482021c045818707a6044c10f8337123a17044278f6b021e3bcc2988cde810f090476181130116021c5728af5163a3bfc3ee8723016a0294580852506c71bf436f858506c5021e1208113030e087c0438d51023e213a043c1eb0ac6021c6d185c11dda213c8e187d5021e19a43dd81a5275a361a043c3a5014e1dcc2f2880f0a4a1f7c35d86f70e7219ac24882f30892043c04388fc8483044c0c38241049e087c1a28a790b82213c8e1810f0d3e3bcc52a4241822609040c3424f868a26e2120c24f068a028c5234113830e022c006841702260f4c4414113830e0034441800d0116061c20b8df5022639441e28ca9052e1a8447e810f0ed5044e6b48d970d6e090499d8dcd02b6362c08993ce882f003493743ffa40e0cdc674816519a90f4e35b836d19810f162b188cb053619f4199832d032a0ddc9058ef4814f1f5c05343b5866e0d1450841878116003461f8c07030e0ed461b8165183214e435f880f102e1f5c39982c7189a21146248871073a36ac62c43b5830e003461f8c07118e022c2b181eb1892028c60c83b50d3e309c29e858b10961bf21dace7f0d760e7440786450f7a309c99f856d1ac50db61cc80ac830f301c04589ed030e30dc29c81d70d7e205c3999431058e31320c3cc0713da00340458c49255a30fc4f681871832157c34c88cb06da0e661468e5086db1adc7b98bc9063239fc1ce8645174e309a1b1c5630a86212a120c56303d60a2c0d38a15190d054619d8bcc81170d8c045834317660d141d389d0811709041b1808b02a20db41a1833716c6394499d81710556094a1b6cf9906c72cf41b18bb3068e0e9c4f643638482054451781eb06b61f5c3fd8549138e1bdc4a78c4c86b72aac50b81c39dda31220a8c1c327a6070ca018343170a0e940a885e4849f0d1451b41c39556306459e8c07074a3ca40a8c7dd0e4614dc052c3a51a9e0542045d413001a022c0e193ff142e093c1a18f7301490ae64658be0849f2e6c5a78b7b167a1a841a286bb17662744407881710c60b349aa8733175e043c1ce878d0a4a14fc5c788448447087c59c421395ea2c3c0b28ae48387022c00693ff03865044a078165280d070e5cd8b7b02ca2e12045c08b2825029e1d281c28117088c35b82410632330450b855f04261524053904b0686022a120c00d27fd088e120800d0d6e4ffc12783190dfa088ca0885431e520e945eb8d56849f2d3c5bd8b850a6e1e1a120c00d27fe084c1209411074a0d1c51b4241801a4ffc1098a170bca088e38588150d760d0c7b94213917a27420fcc3e70a8618fa080c3a50bc9029672d8c48811727b40458c06807729bc1a28c3e801b182c1ad800d0076029408083c12776237a080c0a5001a0f4c34b86b704820294309800d07a60f141da81f91d9a168c080852500761adc127893883f3029400683d30d2e1adc12080a507a611c41ad81010a4a003401d8613042600ac326836512721acc26a93e0820302941e986b7001a1a5c12081f9014b00ec00687fc80770d6c2b1800d07a61adc01d83c10a92383c48d8127063a1a0c346869106160404304822303fe0ae41b680a50961088e2b1801d235651041998363031e206201dc61306b6158c00683d30d6e0e6429283ff1e2e088c2ff8697082e040418e803a882f0ed41e285a3049f1acc31683ef049e0c741838b3324cd088e1ad822307ff003428b83990a4a0d6c00683d30d6e00742ff86b30ac60c748d5836506c610542dd85b30b0613021ccc00d07a61a5c35b839907fe0906080868104810ffe1cc81f9801a1adc30983d30c5a0a042ee8403080e0ffc18e91531fde46740fc9173049f093c814439987320d6c2b1800d0d2e3c149c742138c5a0b8c1e284170fc2093c10943bb892e16ea1ccc00d0a2d0cd619a8be286c30134455435b801a48b2120c31d02d900ee359816c801b182c006803b078209043168c1d11be009c03f92ee84a7159c0f58ec30a922062120c03b0c264b0400683c11302214c6d58591115108363468399210900ee006803b0482184c1bb8253041a003401d83d30482184c1bb825306b20d6a129c62d0d2e1bf40c8868711990906006803b0c5a094c163820d007618b4006824104a60b1c1adc6bf102a1bbc245835b066e334c4ad8ce886b731246a38c4284a71a5c2e98190848300ec00683d308e2394413a8ead0c9a040434093b2807700ec1e98359176500ee00683d30076184c429898125821adc6e58bb30f8a25bc25b91b4807700341e986130076214a106c2531552090437d403b93021acc1ad84b712f20834401400d8c1600ec1e083d3001a0ddc1b0862d020222149d0416d8d1a1a1c0b6436187a60eec006c3610782182c1e98419001a2134372441986c20f0430583d3083218b408088850d1e15ae340830e8833184c1e989810dca0b8c99d889b005605da006c62d001a04021b0c60b0075090629b871e80770d84309803b11d615ac12043618c16184c1b043059ca23ab4182436180761afc40a86ef24c20f4c20c83610ad718b434b856b1195106635f880f0fd61b94728882313ce099c9e48d5286c3283c413895b25be196201dc3d30d72))) (q (ReplayFast.packedGroup 6 0x25425085af24aa39d204ac09f0c5a117c1c58885012a06a435c48858c5a259a1c5c1a91dee22142b4809f0d2e1d4c83891c923be3cfc04d838b005a22ac03641a9912e06a42f5849d0f0211ec45e81e10de522f60d485eb093a08a41158e4b10da040c98888ab82223cea2bec6cb254648f20d4c8970ad2027c2be862d0d2e1b5c344867f0d0e1a2c1cd845d10ce00ac59b81a8912f0214442c3bf093914563ef82db0a2921ce9ee88a890cf1a5c2f686cd0d25219600c940483cf079c06b47cd8f9a2a4a429cbd10459213e09383b68f9b213ca0a87cd1675213e5899415174521364e78f92909709d41d348398d2e2eaa40cc2e3114a4ec2089c6810d1e044c95e4803823a28323f0cff90a063ec23e2d1810a064372125c1ab034e040c9be41dd83160774125943917da086c5b647bb8daa0a6c15590e28f372df49c18c0e8f0f015c02880b88ee70cf410f8ace862f1b2c23883168edb3fac7f885531f791a163428db68ed7447c2c847698c5647ca358c6970d611d1e2a4813e872712a46c740bd817a479216ac0d105a9053e78e89c30e8e0e4c0a78fa28e8f270c48a8f948e2b141c80046fb8e8e219a36ec4110b6612249f342d5817e0b52362c295059d1ae606a8f0c8b2b1654068827981ea0b520bbc27902ee493a358c62b237919ae35685ac88f311e423b91928cd30b9c90946518c92161c31d86c48c9b1db430346398a4a1bf412646378b8a170c48d462784ea094230fc54d245506060c0911103023ae483c46098c5a02e22eccead1c6a0cb22e2c62d0baa08a42f645c38d1a474c1db458b853e3cba21ec43d0821160e8f2820e8afb0f1c46f410d85ce04322bdc3a70649145e482820c860b15a431590d284470d6418286b1112d0886624821f0a2d087610e82231521087610e8221154d0c2618587ff0611154634882e505ce229c27b83f30251145e6248221151d07fe0e381ff1c3506e617183590371140614f879a89ab267421a44b18a7e0fcc257c127078642121e4c0650c4e0f2409384fc894f27ac5ef8345143112962528b3b06722f7a252c3430af9122e6a0833d1895120e6bb83a51b4d083e10792a4889703e406b84a705a10c5e171831684971774125410d89aa043220bc4d30061026604c897c87e7239c3a043a38ece262c09f42df811601ba0b2c09f0ad2392c0b281a6823b14dc9e84115895a219207ed27706fd022e045811d077a045408e808b01fa1e0424e8111089505960818b36823b0b7c1bd8115011615a416f8f1703c203f4317809f0d6e177416382bf04161bcc90481650af602ac241811d0c310b7e08a808b01fa392c04f8569034e040c31792cf166e45f20b2d2c7000a4a140554111880610243c040fd81fa0442079c0f310c90476671867f0112120c303411190a6045207ec1151d8607ac04585690222027c31781a716de072c07e82bf0c3d044604581150222149425486f68223044408a81eb0d6e00441ea4111858e04540f5808b095e149435b801106320fca045c087042a0454088852505be05941d1808b0cce1aec40782cd023a4d52045d1c30d42022c65143a38d6e21ca0b2c111074623a40438215094a17040b242df8916021a109cbd104650446043821505be1afc40787d71dda105c0888d7104260452224c02f24610446043821505be1afc4078417059a1f5c2248f6b0bca170c2e280410222047c49589272405112604382150d7e203c3eb8eed02c9105e043821508910b7e16f85dd010e04540f5856317a208cc10a81d30d7e203c166810f11fa069414c845d103a0e8e08a80870bba074c170c1eb0ac60a4c92942df810e08547b9940d1891074e1178086831b14cc64e4115822a01ba0c4c4a90ac20ef436e85491236302c2dd8b51251a116a08ac417022a04d62b28699064a1b6c50d4115a4c2140493084b1064a170461b8c1913da3dcc5e488c1118a470c35d8e7f0086203c40a881707461e9c3de82c70e66313409a86370c7230b425f8959100a062408a818d05be3a0432882e10ae6074a280c3451406170435085dd14a6470a258c4171436158436586b7064a18bc36b812d121a12c2271c345140513062b2862f260512c618c8e6e894b470c7b586a116b1125e29c85a0869b15241a64417882e0d141ff848b842a3dcc5114449a382312220cc5c11891105e1ff821514061a848e185c114f10d861b080b887ff021c91643d3874a138a1e2c2db24c90ed652f8345185d0c967cc8a2e86230ed47aa40b196ae02c2011d255004509462ec825080cb133c03243038d9e161c2dd84a927b20224252891e819701e406542f7899a252212dc12506210906540882280470abc011418782fe096a089c303061d02d62a88f46814b0d1419b89a8810f061c0068087016a044c120821315ca24ec6b28d71043e17042809373064a3dac0528d571ade1a8429282f718f5084e1098abf014b087c19b891d014a33a2109c863078a2c3c1098b1e878b218c2b3821f078a17047768f6b23861f743ef85250cd61a7c38a873905e6043c3c68e09073a1fcc6e087691b650f164318de9042637fa120c8831ad2377c4318df70427125429c8e788227021c0c3811307fe084c10f82411aca35446b885332381090610f81650b823bb47b591c30faa1a843848b591ca2099c31185391a1505966f481651b45) (q (ReplayFast.packedGroup 6 0x43c2d6868305da31a43828ebf0c7a1f4c8e3834d03b604645308a3314ae29cc24a84c50b390d3617685ad021e1a0c6348ebf18420d346bd91c708370d14527434d9d7e31a4176811f18410bb60ed922b18d245e4011824311ae0d340ed85ad021e1a0c20d91c705da2bd220dc1db18d248ac25089b8869b047c0ed834195560bb612181e998d248ac24d41dba4562f2427185ad021e48ac5e48683238e047c64240ef8bfe03bc0ed85cd278a14942db83c10d6e0d0c1a283370dce1fc420d82290456159c1f991c509e9076e2ff81db03d214942af923f1c3d07a629285b7086614c461383c102661a441a18337067a2d9c2f98b5483b70d04077c1db0bfe14c40778c4905be0d0c1a28337171629441b68cdc83b7076c2ff82df0a62309c1a28337067a295466f836d0d1d076e0ed85ff113e157c32a85dd0d32062431888cb1765076e44f85c10bfe14942af81e9178a1aec8e1880f101a1f5c0ed82ed189907a62ff834d1cfe183c0f4434d873a0d32347c5311a31195e2b78a5c8aab1d4422f85550e49194684f814121c106b60d690be8c9f054c0a48fae8c6f451c7e4814b2189037e7e98b0d2191036e06d80e301be3e1206dcfcf01b6411221dd03f208a10ec82145a98c2a16a464c40b38c0e02cc6c886370c22326a31bcc6f074a17943ef87390b7e047c30dc2f30ce21dda303c6950ea6166a2d4cc37016716a40598c37011632845598611043e326c49e8699193a3bb43ea8709066e33a443185cb193e31bc31a858f1925175e44a89d88b3b14bc2ce41998daa0662041c08309f916de4bb800c81a7034c08d811f134d03c600b80f08a531a7c62b41ff878218da0e2c1c503fd0f262b383c882db1a040b64521880e1f02269cc8b0fb5108633b817b0d9a1b3c22e88530526434c0e4935304661084911448180d61482225c52909010e56269839485ef191417b416d8cf205b217fc2ff114909de0f58e5126760db4743827702e2112c2db82d081db1b7c37b86950ac607ac206814f2652049409385d70d2217cc11380ed034d17ce36f86f708fe1daa2ebc56303d6195a2d8c4bf1e2a4a222d7c59b186d16a619e8c628b370cdc674458f8b8e3ad22c0c5c10a5619ba09cc7a70f7a04e2258c4cd096114761e0862d0d2e1b2c36b8e3705ba17142f685c320521a3c34093b3063219443cc84ef0ca2147488f93e08a272e4c58f44c9843e179477d82f28987429c36390b4896b159421044a18486126e8bc802288f7312471f8c490fae1fec62693ed0cb103b637b80ed03210f5e18e83d683ef037c0fb446d99ca312a231c84d074e129222fd1ad248d116e702800c88ab158436d44338782157c707854900a6020a210c01f1c3d0fc63e2825d0fc10efe34b859a87734e2458a8ba5043630fa1cbc6d70cfa0cb21c5c567272d0dc6a18922523510c1663d8495196d0ad608d811917710a7634f823118ae1244209920484e701340818195025109c6121802284df4254850825d1f3d04e625f81388473046408f89fb0f1a31f210cccb7196218d465a41ad95d63f0a0d4d0cd1fae051c89141938a260dfa0b5d19106e1059634e86bb0c9e1b92078c0250056206a06ec9d9066e281a048c32b0569021622d82372575020631d82df0d09008e0408fdd00461322041c12d0252041c27a4023804610248b84081804610348b8402380460c8c078912f21b2008c7898fdd0286232484b4023804645ac0408fdd08061322040c1650047414c220839d092203c48978f110472020c0118080810703c489782191fba017422080df00ee3c44789802322d2020c14080910e0e4b3437187850936164c32a8595010a4bac0d6936b21b213244458143051a425c21086d6810b03c4897828101221bfc8b482191e223c4c0f086f3010a222c154828d22ee1b5c729869b090e064c84b917522de05ac88b4085a2d2037c03b8084810703c48978f11004645a410c8fdd00ba110406f807701ba020c0bf87d90dfe1c1c371849b0caa09ba041c0f1225e3c44011916904323f7402e844101be01dc06e80830f3a06a4137c2d1053a02120d4c21901be01dc32f9177055202160d4873e81071e1424d85930caa12d2040d1690102020c04293bd222e459422d832711ed08e6829840f07fa45cc6d4916c843311b423591770d3645d2078c0dd01e23f7486c81410f26425a0fbc44126821f620d4c1bd21b10596203916a81e301ac2c040dd81ea03c42c740d783d6027c3178561072605940fb40d3935a046454e40b784de23b40748b2b266502a600f86b080bf022401e9251083d007e00f82890d161a1c33f8689077e219a00fc6871e6602543168281003e0a6c054800908aa101c95f8089007a0fdc21983e907ca03741a5827303fa02dc76c83210c360a8c02f85a8803f1b3c343867f012a18b42f5846101a606a44688463264e47c423d80f9081a144421480d7003e4fdc1fb82af07e2181c11c85f3064e4ae20d4c095258903762eb835481a7025496280d10bd61b3c04a84390c5a23442318665264e104c206851104e215e421393f707ee018c23b803f054603741aa91d5083d025634b802d813e06a40168e4b10da040c2e59071060a417c06880d31012130a016c09f0ad218b434b838b012a00bc016801b0772086424e85af0b620e5c3658f3b00d902561c5862d0d2e) (ReplayFast.packedGroup 6 0x1d1413241818fd211644988180865b1fa475784591b52060202cc03d025a185430b86ab0d2a132422893bd09be143c1fe83ef07c20f8c24686f300b20cc419681cb0c65016613a879f00b1137e35584df0a1f147c3488597065d137e35583e3277a1bcc25c944106621a440e58522899300941bb8617277a13244c084de89e71c6428d44df804a0df496082ab215e053a264c0250d560cb4348851f07fa130e1be814e883700f4087841b1c26243220dc03d121a1aac1e5441586ea384a15ac2b513e6047c4e9434ba0fa424c0a4906485db2eec08c89f48473076c5dd4159984200f420d41078836308201ec6170c2200f2059c6250a3500f605981070c2a056401e8df3245610b410f823918fe31cc08f83a504bf0d3433884c8847310b46ce811f05b6087c26492e7074a1d6c38590f8843b32b46f88d99043e047c28a86ec807b1aac01e821987fa14845cc91e10a3500f6355922b0d2a178c6a9907122f21a2401e41598d561a5430880af0c2a30e40ac823f17b20ce459a907123921dec01ec52700790566308842d1822185461c8c41117230041d281590a6a30dc2b181eb06ae139453f864f0c6d05661d28615273e1fec0ac847312b630dc2b186df0dee1f442c28415057e18c20acc407081a1bdc1088495186d041e05986111b7902ce30b82ed004a48ac05986c30c2a041c216834302b22d345c08ba10486047c2df821d25ce08643ab415985da1854059922b020e10b41a1869502b22d2411c875b0e1e4fac5cf4239a45610b430a834316fa047c5a483b925cd086635286e926e217e425d850e82b316fc10f918b09361f7c5a18739023e0cdc30d8b3f047e2d02083c343168a126c5c440b389e617bc9158219064645e4140861705da1aac30a842d080e10341fe877b0dee097c0838159043e126c0594159880e0c8c11c8c7d02b2090c84e9183028a437a11cc34b048631c464c82390a6a1254261434b823e0be684e8001213624c484c4107a6fa041c28f425f8502097c6c98ca71bb6090c29a917f2306415449891808433185c176802524561a54361861509e610b410c8df7043e097c83891c907d2149c02f425f84be098610f8c810d4a0b6c121826084bf087c2df825f18ee047c7208efb0c35097e121821f023e0b343a2825e84330094279842d0c2a1b0c30b82ed0432126c17c84df0a610be612182db0d4a0d2c17c85b70ec914c66b485311b9917369de88328a63365c298856d0dbe377c39487ab0b6f1c3c9f58df48a6312fc2ab8df489bf1a5483891c90a4e022210cd22b195217bc91585bf23161f5438484df01ae32d464b8c7b0432163a26fc21f245602ce05985bf23161f743918c85023e14d426f86710eb913ce30a84f284c3098472044f3a45632441768db70937090c16d86a50b7e087c8c582618faa1f7c3b087370e720bf4130814325cd12360158017241e1f3a176c61705d911461bb802485db0bb4613442d8d5610b2176c2ed189110ce113851a86af07ac37b840d029d0bb617685ef0c9202bc915835708a2461a1abc34105da17bc32480af24560d5c37b840d086611461218bc8886744dc0a98fe286af30dc29a8356885b4fd41e5c3ef1fc10d5e17685c7189a2f2460c83cb0fca301a1a0c37d00490bb631a8c4c815f48ac8bc4025815e00949158bc8804b0094057834083d3185461f40af8c2e02bc012922b163e07a41218cb6846b0d144d741db868a27d2057c0250c2a48ac63480af09422c542df8ebf16020b6c12786fd161e155458240af8c2a48ac65480250b7e02bc1ce85df1d7e48ac64881db05da08d465142ed8fae1fec3ee87231c7632141de8868815f00940ed85ad0d063afc91580af1922185465485bf156e462c3ee8723046a328c71d8c8509ea159c27142358dfa138a057c02518d248ac250824f245631a42d680250c2a128434180af0cfe3afc79b8b150d2a08d411f82d3a0e2238211acb0115ca1d5457a40af804a31a491584a1161e1bf412740258c2a00946348b18804b31a49158cb1004a0bb40ed8c69046a087c973875b0e163bb46f082ed046a087c0ed92e70eb61c2c77680af0a5e31a475f8db8815f454c88d81db2152014c05785ad0d063cea11acc691be5086e2978dd8815f02bc17681db18d248ac30a839d06862e745a58a8d05b61322057c5ad0cfe1a54057861504364b3c1e790710259086e01281db18d23afc10d40af98d22c646348407245645e401281db1d7e08d42c3863d015e008c8aa825d1fe108d6279821b8b0e18f485540af8b5a19fc039c2950fa1009617685ad0cfe1a0c6348ebf24561bf41ab87050266157c02a8129053e086c01580250206338470f842d0dc202bc9ee877504ae01cc1bd854480e7114403984e1091a087c58c4073994a23bc039421b85da16b4341835702661c1437e8055025200ac11a86170abe076c33f8c6924561a5412b89a509ca0e742af82d30dae179c10d89fd068e2d2a10dc2db091a132410d8b9c86af185437e82ed03b616b46348ebf09361f74391853108660d141a18a4f139212f41ab83d3146514c637e82ed18d24cba24dc6fd05da31a499786fd05da16b463484330dfa0d141a189c906ae28cc77f8a7088670bb463491ca869b0e949f183d285db31a462141db98d20bb462181db05da31a408f8d9c83b7185c1768c691886))))) (q (q (q (ReplayFast.packedGroup 6 0x424c83285030b0e4252016c033004a04b49678695008a00043a9802d0a5e02c2022c69520e2027c3d8837d0f8d00b6019812d0ad203b430a86950ea6003c022802d02ce041a076c12d06464d1c125402d8d2a03b40968e6312d600b488d40338aca003c000922b0d2a1854308813f0ece043c3448167045e00cc3a980f3020e03b459192e70eb61d5c385876102b2086c776852f1bc1056616d86a7048604f417e4107843e2002079c323268e4a7493981a681db009486a8fd9028e0df489640338c2a15943b3868902ce48ac09f8611007e00cc4de80012456219412b852f004a08bc007800106fa023609e84811f6500ce30a822f2456062c2d48001004a17dc09e837d2179003e555824f0002003c2958af50002003c297922b0ace18543088033011a13dc3c684bb073a0d5c5838ab3186e2c242df83c4811b000427f800f0c2214bc04680ed161102360128001024e003c297808d06f207ac0c785cd186e0fcc01785450b350236083922b0002003c30880330c2a14bc3c89179011a30dc07984c5160503ce58382db0b7e049c0ac80f324c9056616d84bb047608545448337186a33a2079c39d1e6d023600084ff01d900d63289134801f185400740338d461a9c55a400f820e03cc0198add000205641a090c70c2e2c7c0078ae10b822a6c16d800109fe2b642aa80ed15b5003e54d82db10aa21643538ad5097a047c90a871d0ec61ecc3fd81571dd20bf4285850d01c206cc1528475256e003c32c40338c2e00941bb8b1f02b20d040798033258200d407c8e9f011a158c19187930355023601980f30c62057201ac22f21aa1bdc8808495031500ce1a08159218e3a940bf8281058a00cc01a90d502c22a8c0c08fb302ba038414b828d2056439404681fd1fd1060608487930f1a41ac08f8aec82c30b1408381590002058419181090f2640ac3c690fb11fa0e9421f8ae908be36420b0c15906823a9401a90d5058a00cc14090c721ea05fc7d980e102ba0a5c146902b21ca023415081fd0e061bfc39a874b044905761a0814f02b23a94079881d0fa24b3c1e781a121f640ac21f842321fd00d6162911b0f460a540a7881d1cc500ce01991db1f6600dc01a90d5052640aa0acc001027a041e9158ab681e71a5430a804520e2238411f8a8a811f043c78d83231ff901163668473008a101c07991da8003000401e8159000200f4083808f153e1a5411f815c820f000401e810702b3185457c4107807a000456b8a9f020e2b9c9158ab115fa056416d83a5023e170435285b115ed05663088afa820f000401e8a9f24562ac416d808f0c2e2c7c308861515f62be4352810715ae2bf42df863502b23cdc1ce80cf15ed057619b8abc82b312ec3af8af70fda163a083c001007a023c54f876723920d0c543408f800200f411a8a9e807b0004047803d049d036e164866d07a500f60478001007a036c30b8695020e158c0f58ec30dbe1bdc1dd8585081a4ca40c886150de618c2083c10715b62c2c08f8b03097e0f7430a8b06820f10b457a40db807a023c2f18606807b023c35580010d2a164c21680db0ea608644db85350079036e30b8b1f085a185430881070a6a2bbc5768ad50b7e125406d41078c2e185458f922b085a1844083849515aa2abc56e815d15bd041e30a8611020e047c0ac8b1115be277c2e08b1682b348ac0ac8aaf15ba05762df8ad90e5212fc9b887a482b3047c1b58b14820f185c30a842d0c222bb457785bf163e2b5406dcaf110ee2ba2047c001155500f623982d280031844000401386862092000c08f2456009401e80010c2a004c06d87750985036e10a806b0472090c8a885f4811f00040ac4013800200f40838001007a48ac04781db00264d141218025245600f4009886504ae01841be81ac80c301847ef81491f4d023e0008c2680c301841be848080c3052c0a9837d217d004e012837d007a000430a8013149e30846da8119043e0d2a009c00100c248ac5dd82430c2a053c0358013058e308c131922b17761d0c37493eb18910186915803d0002185403082ed0232126c52640618696087c8bc8c89048641fc84f814920cd00fe09680470745004e5dd8c21165a459c60f4001807a00043f2826517aa00943558001099a09947f083ef274600fc1be8012807f065c291401380021f94355922b007a09947f083ef053e0f8c218886504ae0fd41fe86150eea0ebc030803f0026023c0a9912b224e110421d408fa2ba0ba48ab403f804a00f430a800124560ebc3f286ab04ca3f841fe83ef07ea219412b829f07c610c40308775099a136401f80db011e175c4f88a31093628ca06dcf8702a6413a047c1831f76054c88a403f9202448406d912b2212449c894903908ce00fc1bb83850f1e44941d5808f02ba06043bc4061899a1364196816105f2075c1f0806082c330dc10f8d5e80c324047e48fc31f723f3c7c28fcd007e01840fd878f070a058490143e184ba06b40a98956865b004c12e832d02a644c481d843f22650cb68bf82e923050be62eb821f1461099626686ab0829060603093e480b3284c12184e080030d0401e812d029e0d0402c803d025a106c30a86ab24560c8c203840d07fa00042798181045e0cb44d9908b212642346d4909083030004140917905f20604132824313de0cdc4e9426580d629ac4f2821f059a) (q (ReplayFast.packedGroup 6 0x13c61d8bc100c22ffa034cbb917f2018460a404f808a310c0008045002e001c0ac80130b7e19bc60340458002003c0278069008a000400b80072456003c00986170096013c03485bf043e00b4130918b0fba1f7c39987391aa2000400b800702b248ac24a94311ffe32140a692e680e71fec4ad4069a45600040078013002e001c30b804b005a05640348c7d1a9201846c940698c2e37dc0008017000e46a43d586ef2456003c009804b12b635a2027cdf3245600040078013002e001c30b804b043a00b40ac804f18fe352c030c13d092a4402027c21f097a047c3ae834d05b631ca025cc371b2212f40258dd91ac2087c08f834c80971a8c0228c9923520b6c09e82430fe9011693187dd0e4646a2016c02d000e446c73180b0805b0004012922b0026005c30b896d04b20fd4003800f06fa3a7c23f81591076120409583f10e2a3eca003c3410c22001c01680451e6e1e3409387910e8248ac8bc81d9002e212c003802d008a3cdc3c681270f221d04915917903b21a2440e828d04f5011691581610c220094203839d000e00b49158001002e003c1f7804f103a0df42f386631076192423d821f1bbe14bc04684811ff23f7c2638ca4800f00b42b38007008a17ac27a4045800e00b434485e91039001e016822f000e3cdc34482951039001e0128ec9089208bc88d802d0002159c34a80570466080c10282070d86101c1f7804f000e1edc716806c805b01141368045004a00b400086950096015c36185eb045e08cc1028207011e1a4c274807280b30814101931523f5012e00084ff0026005c022858b0c2218543ba8617029e47b40bc843c808b0114012802d00b213f427c86d50d1a17b4261804b002e003c00084ff004a0c8c20683fd00c2087c342906d06fa0464050852f14bd01864788119007e457c8ad916120a236a48ac4059a68a18541a0800109fe003c016804b1076016410f80170d0a04ac29783b480b3219491586408097005c00084ff245630dc62c852f220a04f44e981d706824522022c017004a00b4007800109fe48ac203837d06ee058430a83c3008a04a40828103065e20ec0258c3718b214bc095404b843e0c42022c407016100fe32b8a68806713f40238082805b000427f8587002f00b402286152456000427f803f064601ac2af8563025a1844009800f009615b42d28e730212476c00d88070c4a005c0968059043e01842518033084901864ec8bf91d422eda02cc12d1206128c6388a311d423522025c025007e10341be85b8808b00fc00084ff04d21e8c05f80c3096e1bc201fc02506fa00b42af8563025a053a016c00109fe0d042da83030c2a00b4039822e805b011401f83410b6a15b42dd800109fe0c0c1dd8701004a1844007869509ca021405783770dae17340a7804b0de60a340e581a7066204b409984bb10761bec01681ad04ba3f440348fa2805b004c0078025245601847d0825d017a0c9c02c802c817b3ea40a48fe48097000427f804a810b0d042da85bb000213fc18187010d2a1b5c14b804b93024dfa022c3410dd500fe1a083f50b7500b66248bcd17ba2f642ab8bd2802f23c415a80e91206090c8a84013801e000427f922b002600b400b8561008a00fc1ab80bd0096420c30a86111d6612a42b6808524ea03b44d98fa51d423652076c90d11e102f601f80b18986009201fc02d002e00fc0c4812c807f178c00bc00109fe161c34a803f0ad21d4c0588323017a3ff4036801723b902f62b480ed01e61d9a058c02d0002004c61b852f0c2a08bc915800f068220ec7d28161011900fe0008025002630dc016800f245602c409688650ede25dc01f837d0a5e20ec4d98fa503ae35e2058c001002630dc29784ff06823164050d0b7220a05048a4402d817a02c401280a10ad215940968001002600b461b852f06fa243482640bd805a1c6c00040b1814215a42b2812d005a004c00084ff089a02c40f28521029d02c62488001245604b461b852f09fe316485b82b503061672050c001002600b461b852f09fe059c62c85871ef900b6317856101424aba009c02d0ac2004c0b380a18952000427f80250b6616ec5a3859106f212140444013a456000427f802d001e011430a80b10c223acc8f184a90ada07b40c480bd002649d4403801b07620282009c12d002623c205ec21f13663e94750879a8163178c016404f88e60c842828428805b00b408380458c2a08ba019c13d056900b600084ff0c22041c05886cf0d2a00cc01286c3017a185472c8233009e0604016826d042a01140ae418187ea24b20aec00109fe161c2088491029e07440ae86850c7a39043ee87230e6646a46c8852f0b410576486906c820f01140168033001e000491581810c2a0ff4083800109fe161c007815d20da087c3424181808a00b4019800109fe161c30a8180830713fc26281870ff10606007800109fe48ac083815d043e1a1413781618c2245e20aec00121260566295852f1b21041e27f8903056a4ccc10f86a705b6170477683450faa1fe433040b18c5e01140168033001e000427f81670b0e007c058810704fa0fa410f8902820f18bc191840712c102c6224808f0646101c8be408f896611cc2818320808b00b4012804506fa392a022c025001e00cc30a8001005a1a543a98045023e3644297837d011d011611784ff020e) (ReplayFast.packedGroup 6 0x70c063834325c6221a044c7eb0f7a02bc06680c480ef1ef403c807d00ee033c19b8088819f1ef447c833700ed02be046807900fa1b2c0578cab12d2021c51087b5128d02be365808d00f201f44b28a2112861ed405783fe8193203c3f5861300fa01ec4ca86230b8e4c4a044ca2111f501de03c807d019101d64928075101e0374046808b1306023404580cf0502203c06e884118921a5c04480770322210a03bc80f0e9201f403b897b18b6210c04a893681bb1fac03e807b0c4619b43de807900fa15744b840cf911e0d0c46240c9914228844574075901e1fac49280751956070440787eb124a01d465587bd00f201f444380c9019e25a4510836d128d033e40780750fd6033665580c68193249440780750fd632ac45d40a1825a1a64a0040898112028203ac80f1312266c3de808d00ea01e403e807b1656264c46283370686243c44786cb05c6394413a82d70b862544510897081633bb47158caa811b023405840c7a63a2422062c8ff066e22d205fca21128502c64928091867a2312044c07d00ee01ec3658861011239340588e568113218422e86cb013e4c2405f809104fe022406a8ee6817f218403e807b1d1e3cac3bf89991e6102f61c38834811b02344d180b38a9e0002058d2f50af902860bd8860811b25fc4d1808d014202c419b800100fa15342a388f9127e06e422f88d4816300042a688a08143231403e807914421efc3d48728811b0004046854712a50236457808d115e02844a086cb068a20f4057c72f1039028600085250d2a01f403b811f23520cdc3d587af11f61c3439081b9068a236c41e813d1eb21d4c0aa8445125d023619b88fa80c30d1c030834313d9018614083a705022eca02bcc170a563092028c4a90f15005600a890a80970d7c44040458c5e0232003c6af00960b1c003804507821862025c04b00a2385c00380250636011429f87e509b2164c27f806f07f6190c324853b0f724a04964919b0f920fbc8ca4051808a0f040288f03000e00941e183b300ae01842588b2f0a9609d4160836e80c3001c8f78057804a01ba028c007008a0f041ce87e5004a014419e8c3700ae01bc61e4057989a01bc6fe8c05092a11b40db4051804a01141e08007073a1f940378d3d1bfa122c67e8d351a4218d406740078a7e00940038b68808b36840228dab0c0a0094322853f0fca13fc1368bd505120334028803d058e0c6414f8423035e47b474f883701ba0d140a840519b5614fc022826d004a19140f98b69063606ba022c02500ae2da401286af276a1b543f28da11b562f5414d85710c8a015c29f829f008a10bc059404597aa0ffc028804501f21e4a02bcdab0fca0ffc3578da10a7e13fc01e82c7058a0d9c30c85c50a3a1822028c3151bfa20dc571827118f1013e018854b2851012e29f86cf276a19fc1e54025899a1acc0278051010a00943f2853f00960ecc02b868711a610d404483510d661ffc1f6830b0a3e12240e6877507d6163437b831c80af009434c804f010a012c35984cd1051012e9da8da11b561b3c44c86af08dd00a60128085009e1acc266869911320e342378025010a013c35984cd0d3213ec367844910fd0096042804f0d66133434c86af004a009c03f802907361a4a012c6af009636ac1d984cd095e009409280a100a21acc34c803100ae3ab491b831d0d9a233c20f40578142014402786b31509012e012853f099a012c27a88a70059012e012853f0fca021402786b3099a1a6436a86cf1132015c0b786af072a176a012c53f0fca021402786b3099a1a64a0b804b1b4224a48e386d50d9e0f0c01282dd0fce0182050c6af010a0b1c0288618811f1acc0868091061d015e02b8360811b15946d74085809e021444c84cd077e1acc34c83c105ee044a042c6cf272d01a626683ef1159014626686b300a215041ba402d805a04a2030c5db10fe015e00c820e80a3150402793a327ea384c36788990c2a17ec237404f80a2013c17382e505c614fc6d08dab010a04a2028c04f05ce0b9417180510aca18bc230808f1eee00c4094839109390146027806905ce0b9417184cd011e3ddc094806110d9013e02782e505ce22741e082e505ce013c034879102520234a0b404f80d20b94171808f00aa015c0288787010a1b542a081ab009d01a617182e500d2023c29f8084811f1334317809d057a014c05c4085899a229c36a85670f0e384c302836080d301a4042853d0abe1542042c2e500d2021425881f2810b1a2c67082e505c60214047881d03e2217411992a4811f01a41be82e505ce00c436a808f025247b41c481c50b1a3d72047c06905ca12c2042c62d0d16360434c80f50b4e18ca034c68b018a01a40428d8125d5021603482e5010a023636a823305b9021629f80c9018a13349da858d07de1462034c0c7018a1a2c17386991de6157c36b86291d9a094c094406185ce0b8c1138e1a809f0ffc253404b87663682022c3ff03e60c740ea80232272448c7e2913d207a097421f8ae2804b100c3598024806b0b9c01586b307ae511a016c6b3128a00961f78cca802f0f8c66584170a3d004e7378e710dad003e2968dc2800318440128001002e001c0ac922b09fe00b4009800f06fa06ec9a28615006a161c050863d0096090ca21402d8c2a185c00380170026003c000922b005a012c022815900d2))) (q (ReplayFast.packedGroup 6 0x4a02bc0f502ba07ba002c051000a015c0bf80f50d2a057418e944503ea024c7a7805d1c9e20b446e805b1e8e0fe42048f3d1e86038c0ef8023055a486c098827880bb1a5418e805d00b63d1a02ec59307f2102420185ab08f23d0c0fb8f3880b7052c7484005800a1a5434c837d00b5015e00286950d32101c20783fd081a0c8c02b837d0c723d1a02bc695063a3b2c76f8efd1e8d0146369869900ba0144191824a80a3017405a817d00ba1a5400286990156037402880e101f2015a06ec05d0d2a1a5c05587cd01ba1a5400280e10d3203e460b8c25180a106433740f98d2a1a6410f8af315fe2b8c08f84bd07ba2c6a070c6970d2a37e2055c005016a1a54055831d0d2e021c07080518d2a1a642928051049903861dc80dd82223b9471981471d4502d63698699105a494a02ec05d0d3204b448680050da61a5434c8e07081e10346638e7c80bb1a64096805d1cca051c72f405d82860534742405b83d618e405a400580b600140ac805d0cea19f418583770c41016e002815900ba17bc27f867d0cf61804301863f00b6103ca1280ab06ee04bc06e8edb1dd63a1476982a9037a100c2048ed71dc2038c07c40dd81c2051c74d8ea91d2a11dc15481b307b60372097c05d0cf618fc20785ef1c16384471c8e291c4206c415484030812389471780e501f102ae0978e9080b70df41bd8e18800b05640b1805d0d2e19e40b0808b1bee32a4350800526b2016c985400582b221e40b3805d057e0584045869702de1bcc61f834514de19e4043813727864c2c0028487015505be34b8c3f068a29bc36981e1011a220a0b0c6d30d2e1a5434c86d1189e369c5908df9043e058477a911b1cc6047c009416782b21a54615869701164ffa0b1c60f00b9058634a831882b3058c0ac816102621b4402e86790cea19ec157882f04164c2c3ca852282c705640b081310d72017434a83151e6a1b4c33c86770da201bc7068397278640c498541618d2a0c5434b822f02cd05660ac815d91620b520acc6750cfa1a540ac82af055a115a0acc15d0262433c90d910f215e05620aec27921c6056634a831d25a25112002c6790cea0014326405d8d2e1a5402e8618825f3a3470e40bf9bea18d46fb40759bde192c6f8405d80ba19d433d840f07fa147a02ec0bf00ba1a540988697045e2374a22831d0f9a01d407a92d080eb19d433e8e5d060e01ba02ec6950d2e04c411780bf0cea19f4097805d0f9a4cac77a405d826202fc34b822f058619540e9843902b238547778e471dea017432f80e31d3a0ddc7858ec71df20a9c03a415982621a5c1dc4075836601d2097c6950d2e08bc18c8e1d1dea008c3e6825d01162a2a05fc13102b202fc75382ad0d32096412a8ead003200ac097815d1c3a3a74705882b1c2105762a18525055a04c40ae816307f205820b3c3b91de905867da856d02c1058e33e8e51074e51043f741618b5e124c0a3814d1cbd057609886970d2a1f3446e8ef51cd205340a1837d1d0905662279028817f0ab4098869904aa006401580bf1d3a04bc0a740bf89fe1a6409780be82af17bc25040cd837e141c06640d781ae0cf414341538ac63c5a01fc03f14a905461a28c58825703146f48de50b1e359208cc0770c39044e2718bc8821b171c2bf41098b8608a431341078d220b6443e84fa81af0cd45e640798af62eca03bc0790d761a7403b8025129601dc06b84cd03f1035e03b8025281214e435f40778d7e14dc60c92d9020e1afc35d869d1b0a182c35d869d0d7e361406283e701ae14940e984a90dee0ac4424812d121a04140b1822f077239a403b906e81af0424013847101ae2442084c6bb0d3a1afc6c28109237e07e2084c6bf0a4a021c971810506760d8c42440d78d761a7435f8d850212158c0f580d7010e182c10941098a6e0cec5234107823a1afa082c53719a901d603a87f681f301d45b540ed80ea0eb206ec075256d033e03a8652819b01d494c40bf817e3d1a064c3a5043e097a00fc62d003e174a063c0010625031661680c91bae031c03a8c2d018a325c16d80c91bae14942a3854f0a9a36b46e48d871eae1a9c09e84bd023e3d6490a87af0e4615dc2ba871d0ec61ecc39c867302aa055c17e8ee90a1a0bcc07082a50be23d8a062cc2d019203146eb40c9985a4d3c0668dcd019249c497680cd1b9a033c6ae8d870c5a1a5c3658dd30322372429986bf102a1bbc3098dd5092a17243058dd0819f03346e689730c1607fc0038dd11b9236b424c88150dde03246ae86131baa399c6e940cd85764b4c04580cd101e1afc35d82b30fe614cc0128d86819b1f5c7768dd28193025493840c780024b4a062c33719ce06e4969409b801a026c1a7845a817f136c73740b18ed21862057cc8f04e22bfa048c47f10610236068835d02e206940d389171d2e0cc2044cec308561b7a03ec09f11f901ee06f814902a63eda03ac09100e901de078843280eb023403a86bb118a023435088f5066e023434e899300ea1afc03d890f0d960b8c03b89890a6e09144a8407b81de023203cc0ef0d7d01de43a899b043e02c203ac925101e1fac03a80c9130a203c3de808d00f201f4044807b00ee02bc04580bf12c902be25c8e5080f7203c3de87eb011a01ec057808a80f701e403d8965018a260c9d38933237619b476e40af811208543f587d71956) (q (ReplayFast.packedGroup 6 0xc7c03b880f0fd61ef43eb807d0502027c4a68da30b8221c420e8edd00860e8413382470666132c9d6409f80ee203c3eb8eed1b45001603e809f01aa001416f8077101e01f404f833700061fac3eb8cd5020a047c15b82cb19e9027e00282df00ee203c05c82cd043e000c04f807d0ac218bc07a80a48173000c486409f921a001416f8077101e0b3410f8921000a0b7c03b880f059a087c6f382df00ee203c3d38959018902462998138800b0b7c03b880f0fae070c10a87eb189201f42e08871073a2b1c31789ed0122158419d8004812301dc624807d101e1f5c438839d038608543f585c1158e30dc0018c1900ee203c3d380c5121a256203ec091038202449c7807d011601dc40785dd03a631241108337059a2d749d380e1024102469c7808b00ee203c3eb809080fb4e3c0458077101e1f5c03e8091a7123bb203ed38f00fa022c6248889066e279c02d8b5c80fb4e3c0458077101e0d0c3eb835a80c7049c842401f8e2204aa004c6cd003e0b143658009017201f400c930e80130b1c15f801f0026027c191828b07ee0a14191809107d20d54004930704fa0504190400986aa12cc0fe80c50d9609ac3b885531dce497c0049285086a15e4232843707ca109c288838100c6166402182a3019633a203ec6cf0d9a1b2c05c845d034d007e136841f0d9e0df41498421034d004e00980950ac6387c30980b300fa182c006865d003d01f60098ec303fe0b82009c56300260c8c17588fd14fe011c23e401380fa004c4548091a7ba25d2009c2bf058a3b0c0f5856301260a5c0d380130dee024436f40138ac607ac0498297034e0bac14a80b300fa1524009815902a2089c454401391fa0bac0f584f10352004c3d6415981660c62009c215010e37e475d821f002505462b1839901e905362a38000828732a46b486a10a72257a09fcc3f09b204fc0a68025028606e4974414d829a06e4479414d804a377c0a1cdf91b6e35a4077869f092a1a14900413f8982365a084cdf71bfe369436581091b0228aa084c47103fe18540018109010a394499d826702b6031411e813f1ae6190c2ad413f80ee203c3de873c821311c417186cb02120b5a09bc001138104d60008a04800b001415c4131800a160a078c00501e104be002831681fb001436e40fb800a135207cc0050cd103ce002887e81c3001411f40d5800a172a066c00512a902be002907080930014024409d800a211a041c00503210206002940a80cb00149d54061800a4792022c0050d2500be4838a09023e2752001c0030a9a000409a83bd0c2e019416740038fca031406a802f008a0184066800280c300bc06a84a6800700bc06a8003013a129a022c0450c5e0622022c7470aca0e4c0268549074600be3e1800500060ef42b2802f09fa13ec34480450c560c6420784091eea067c3c1404b8ab21d3c2cf404581aa15941de802f09f61344001806d013e0382017c02f000a1f942c3804b004e000c1de80d50aca182c315820d1c0a134c35a8115063208043d18205083e1a4c273821709220fd4022863b1bfa191c87891930a0a02ba022c6bb102e1ccc2d78f7f092d00be3f280030102161c02580d5063200bc317822f22aa01143e6402f80060ef418c90f1005e049c2b2811523b63fc40a39143033645f2025c3bd009615940308461079210243c1406181aa18bc31580608097000c06a809f010618ac025408381e61f9406a819b032a000c04140e1808a1292041c83f0b0e073c041831b00de0382079c0d5013e066c00187e50b0e0da440e80f30c760b7c342861307a903ce19184b281c700143a940d5800a03543a987c301ab000c982862b0c5e035416f898c81ab4c14317884c813b0b7c1884083863203f2030c0030097118c022c2df1001000e022800309560b3c0228003095212441de85650fca187c025808309ea04fc04e83a701e60314117858700c21f3431d8fdb22c2052c86b40618b5e08c4030409d845e21341dc8587007e03bc8b040838812000a025c003009610244bb404b800a000c256849f20ee012c31580450aca490c73a86d6808b00140018083008a102c2a6831d083e41c42b2862f01ea2812022c3bd027e019402283a280cb01943d840838aca0ef404e808309e90276001840b0a4a187c25584a909221f9404e863b1cf208f204ec58709663382001c3bd0aca1f9407c862f0f060c8c00182170a9a027425a8618819b16bc14e8810813b0ef42b280f90c5e1e0c3c083230fca000c10b85490a9a0b1c18e81f30b0e00fc7b640838d123382001c0f90c5e1e0c04e83bd0aca08dc23087810a02038c04185490a9a0c8c8f88f3f01aa119424391ed019a139c1398003025e4cec18e40cd89f64b2c4104003800a104c17a84e710ca04a413f80fb025e0c7436b837700060f942bc92f9019a0c82097c005083e4db42fe87e281f3062403c4061a6be018201cc03900863f0207ac005119501860308b2c81c71a442d1804d1fa9038631d8f4c81bb001c07740b5823e02ae15b89e28127001436b403f82a200fa03ec0050ac607ac317805100fa41c404f886d1b5e117411980b8811b055c6de405d8dee02349bf405b86b20e9c6e58c8305c6394499d889b0f3e05cc13b8a3c80af080c4b5817680a3001422a401395e60e9457140058da61a643688051000a04b402b837d121a) (ReplayFast.packedGroup 6 0x2f6a048d3cb0c2602445d68cd7175d0246048833919e902469e58cd7067233da043c06500de00d401d80430c26020419b8ce9023220543778087012231144ad8cd08123026467b408799de256c6674081823220543778c37189a3124043809918010196032803b012202540068215006a184c08c880f0eb202040378043013e312405192e7031a02aa051c03500de020401d80650c26024404a800d042a010c04f8dff006a01bc040803b00ca184c08c8091012a003410a8043013e312405193cb05de203c0528805022e048c6f48119101e1e9c29984dd12ba24d407640a39bf635ac4ae8de0813f046440a870f101e027c62680a30a6602d2052c4bf0189028e6f18a431232327a04fc09f1bca2144651409f82322054377809902322054377895b1add026642883050b91024601d861300de010c93092911322023e428811280cb01bc01a83a700ca4f2c6a989e719ae208a040c03501020e9c4724081806a046440a86ef0e1e3644037803b0086184c38f8c850102025404783011b3e24646cc408f9a9624646a64081808601bc642871f023220543878ed112324cc2037c0350076001403b88150dde0194040860b00de1c7c03c8659021101be02080811ca20b8c8c883590d9601bc032803500763ab4047856b0121023e35b8267016e04b403b880f042a080c03c822b0132023c41c4099889603bc0558c2681231adc05883fe8103286c037c03500ca010401d808100f201bc04a800d042a182c03b880f0b5e244c05a808b80ee20543778c4d1892017c043d3ed060101be03b880f0fd61ef436583a705c6394499d9191012a182c062827502b605cc006822b107201bc00f4081806a047203fc03500f101f6305803a80df4d748bd8dbe80830104032c6130075010601a803b0082078c91680950c1601bc03b88150dde203c3f5801f12b6017a020c7fd006b010401a8561007618ac07a8bb2808300d4054803a806b00ec3098043008200d40328c4d179221ac62440658076184c037801300860d1453d8a7914062144950403580760104062861300ee203c3f580350c16017c0328c4d1892314c6214065818a01dc40787eb0f7a0cdc19e80651a8637fc6bf8cf71b9e46ea032c34500ca004c69d8c531a7d019653c8c5314e9017e6b88d751a8e35ba01ac03b001a01041158229006a1acc01d922d14360b8c30585d9276500d601d80850d6e004c0a9888d0d960b8c30580351071010601d8613064a017c020889100b74e3c02d8bb280bf0c942b1803b001a01bc439826d0bd2017c049404186720d0c01d8613064a4e3c761805b17c100ee02080050075010604c8041000a37dc61f80650026377c062807d19524224407807f0122000c6cb407f800a050c6ef407d800a004c6ef80c51bee37d403b880f066e1ef4675933b027e056c6cb93cf012235a2032c00527fd010600280650e760194002804100262002032c0410ac60194040800503a63c92020c17f000a01f4140807f063e022c040808700de0dcc04f80c51952261c6fa8d691b2e1a8429984bf0d7a203c3d387bd12b24d5c45193cf01fe01041cf857302d21c9c39580cf0692173c42b408780fa01fc0408087013300149f84087a5c6021a045c0051bbd01fe002889280fb0014614406d80060ffa021d41300fa01b43098b1f00862bd45558533049e1afc04a895d15c901f60368613163e010c2c98003000e01f44378afd0462031203ec06d0c262c7c021860b0006001c07786bf102a1bbc57284950b922c62036c0051629010e46b89b9000a2c5458780430c26230c761801300b62382021caab068a0d0c54a806f1372004c587400585be01dc40787d7000a010c1ff82151dda496c0e1404385be01dc40b8733101e1ef43eb80430146031426684d1097601f42b380cb00fe3bb42f2839d03860b3419e810f181602e4053829105323944036407f800a08540438043014601f42b38099103e139c03f82df08e21a4406586290d121a0c00280fb099a03bc03b88150dde203c3eb808b19da21c4174865b131d026605186910086085403e80cb0c520b7c03b880f0fd61ef406284bb0116177435b80a519da17048dd8edd02b6099c19980990c3209441db40cb81461a2440e8042814f03bc05340b98146010c26680ef0ace0b7c03b88170e66203c3de87d7018a12ec77685e503860e74166833d021e302c05280a79a3234a42b7804a81470b7c0538077101e1f5c021800501960ffc06d8127024a02e479b839d10e204ec05140b9814e02e4080821f117d0406021807d004a001406583ff01b604942788077101e1ef40458c49123630dc78480c481b702e4021800501960ffc0538077101e1f5c842839d10e21dcc62440cb842a02e603b880f0fae17941ce80431dda029c0e182cd10f64102053c077101e1f5c0218005010e08542f2839d014e42140e1810f0599029e03b880f0fae001404382151dda01f49718bda814731249a5833d025e34e2045c0a3014e022a051c0051a45027e004871280870b7c00280430172027c60980a2813f01dc40787d70592199c04f40b9808601dc40787a70fae029c06d83a50592040433382f102e9029e0028087000a01dc40787d7042a3bb46b840a5800a021a051c043000a028c67f409f80ee203c1d280a702e9010e02180051aa1010e062891305c6)))) (q (q (ReplayFast.packedGroup 6 0x28c0118f6d0352097401b80710dea1be40c286d9066e06d48608e612215002600a80290012008404981a6804300c4007814d0166161c000840908060fe4140817f03420084007814d0166161c0008403081e1854016837300763db43d6859901ca06d42358d911bbe1cc41d28fbe802b003c308814d06fe00b400080430d960ca4195804b0d821854026819908920054079404d801e0004025840907f20dfc0e487910de60534059802d0086161c3658611002600a404986490356123c96784348097003c02180b3074d010e007837f055e0004986840f083e184430a81c9001e1ab491d810b01f1004e007837f055e00a402280b301c6010c0e482d112c6004a021c37f055e0114014920c8083010c0208c068077103c204803a8083003c0f4802d183231242c0800f0c2e003c01680411812010c5fd804b074a185460f404b801e02cc61b804100862fec61184950002003c292840308120842021c00f0086011405980290482010c0228b3d001e02cc0218615008a038c400800f0166010c0718c4905060ce43088bd8808b00240574043801e00b409680b3186e01040008525008601144f6811b07f2428c613811b03ae3cb43d78e430e42141c0aa4045801e1b1c0004043805a3062020c14d001d00f601693d68077003c39686c7116d00d621880a28063003c38b8000805b027c007402b801e1a9c09e82db0002149408f92150e3a1d8c0aa8c5505f500a630b800e802f144c58c4011801e159c2af800103e6005c2d686830052004420381ae802f003c00b85650ace039c30b8001005209b43dd4017801e185c2b3802b09d6005c09b402b801e00042b3855f03e6053a014c00f0ace04da00bc00f0c2a005c012c611001d005e00780010aca005c00886d51d9a1b3c01286ad02620ecc07c8030804b031c007401182661784008800f0002006a00fc615001d006e33284008023003c79b80170036185411980070021006e007861709ea184436a85e11e6e005c95284f9000a000415590e30d72104414f8178802f003c00280010036229c36a8611078613e40238053009a0a6c30b82ab10121ae43644011826a003e00f803b0022003c19b804a8023004404240158216135a009c0c3018202ec0098096800f00ac02c4005800e005c00a8004802f0054003838b010100160028084802b150401e80150626183200ac0350c2a00940478035002a0f1c0148041004a3bcc2af853d005a02f40928ec303d61f1c1a94015806a005436a9396802b133401286b3006a00a402180450bda17542e880551b42010c3228029006a1acc094801509de03c41ec80170c260ff42c6807f0c92071c03d4055a72e00d2022c96b045a04a403086cf09f5010e3228025074e0212014c035099a0f3403180288083009403c4035804a01042b380350a8200f44e04041806a4e8c2a08068806b00940428025000b00140404029804a0202002c0350052001201fc0410b6900461a1803e800b003c00280110a4a010c03b804480871b2c04180430c61011601f833f00e9010e2b181eb0dbe022402e404187761642014c00f005100fe007806c806b003c1d3401383c2079a007c00f00260242007c099018a010c07180570152017c00280350b82107403780652676010400f82db001e001c01f8087097e110c3cb874d0f52248c889400f80aa0114007880a808703140ad80e300ae017c0028035083a02a40218007007e200c223404380860154022852f0f9501be19e801e80bf02440628c1d00de025430980350c16022c03f807d0d66017a03ec08b006a1ad403e933b02b6043402b406f814e17bc0378359013501be3098035012a017e02b805f00de0ea402040a980be125402140a78c16022a051c0a3232d024e04980eb052e064a052d0ed028244fa051d19f0aa6447204fc54d000101ee03d80df220e051c8014055808615bc022402d80aa00b201ec4ff0079026e40c88b281330b1c048c01f067a019201dc345007500160028df8811f0014231400f800a003a045c0051bf9021e0028482810b00142524081800a213203fc0050c8501f6002941c80f300144cf4077800a2dca03ac00517e901be0028b2080db00145d84065800a351202fc0051c05015e0028d768097001467c4045800a370a021c0051bd901060028cb8807f00146d3403b800a29f201ac0051c0100a6002815f25aa37e200fc005189d003605f8074800b00ec305803b0c260314006803b00ca001404d803500ee203c00f85af0ace205c39987bd007e0f7c03c8229012a0374014885f0a121314294856f03a20f440258413061a04941f9851704b500fe062800d0076019401a8077101e007c2d787bd02b64d7400180298b5e022c19b834319be02140b28b5a803f00ec03280050ace00d491783a6800b286c0068077102e1ccc40787eb00ca13640208035007600143658e51008600a43168613021203bc036828f008a017c00f803f108901162b283c70a0245f2021c00d00ca010401d82e31ca20d641118e31061e1a0402b845a801b019402080350076010c35b83c10006003410a807d00fe184c00380810d6a04644078759008a0d1453c8a75011e29ea022c0090ace041c0b585c5041a170c022406580fa019403788e300de021c032803b012a265a037c08700ca01bc01d80430122184c04a8827011e) (q (ReplayFast.packedGroup 5 0x8c029803d00361024015840f083e05b403390e7219a00ec0058f7502224f5c04e91d1205201348114067806a00f400d800f0096008c02984090056103c20f816d028e002c7ba87ad03524f5c04e803b23a204448148f89009b1e24220805700d500f6201800e807717740364035803e019a011c0250046004a007c03d0026003c011d179004600d41218bc9067a00ea01ec04d007900d6621833d0069019e9f78036803700a403340018002006a036c00103b901ae00080d680d30004409406780021652032c0010d89018e00086b8801f19ac00740618002114a02fc00100cd0176000888c803b000400e405b80023bda02cc0012715015e99b800e80ab153c00740538d5a003a026c6a9001d012e2a6800e808f000467f404580023432021c00119f50106363800e807b16b4007403b800231b201bc0011a6d00d60008d3a80630004696402f8002330a016c00125b100ae015802d1fd900ae017913f005646740a490ec8057003c0158323005e10142a68547014a429c023937d259e04b48ed81031daa030c08a88d9006a0312017d347214e43b40a2840f233900b60008f4500d600b489f802b03e6485c0178001001e486c9c2819d049100be000802d227e00ac2ca402d80d622da015c00f0a9e467401590a721da05240a58fed268e44fa015c14521d90086000922c802b00049c740138002230a004c3130003003c00086c7001e005400481b9002500260128009005a005407480d302ae0ad200ac02b001e0024016812d0042428c00080b3002a13fc28390ab0412103c005402b801200b409690688043003c1fc8000802b01041a2800f029a002452a4013805a00240208337005d00260078021002a06e400481eb01c600b40e88041000214940188013005631ec1b88c848027003c0108031002a06e4004814d0c2207ac07186cb002600b402080010a4a360c6de8d57023e12541b590a721da36dc0ce83431c3e4e1a015c031002a002401081eb01c6004c020802d005604f442d8d508063003c0a68015037200240f58041005a36446d9802b1945008601680291b4a003c00a81b9001207ac07180290082185458f8021023e00ac63b80c9194d00860078029163e18440a6808d191900560208337005a33540078015001207ac020833719d2047c0a686110c2a00846698ceb0eaa33c2010cccd19b6032455e4015802a00b40148569008a3c5c02d4015801e00b4020833719aa3174015814d19bd004e0078409000100260078009002a1e44308814d0166004c1bf82af005205fc020802d06e6260496082d11d3e42bc06c80eb03460314967803d0b1210c43b78e350eda) (ReplayFast.packedGroup 4 0x13dc012805d015a01840d5800b000a0a641c7400180ba1b2c015801f000213b406680350022003c2728407073a00a400180250012015c32485bd107601ec0068023002e177c10f87d7186e01cc6264001801e00a401280350022017427a8001015a049c004879100160194002c0290006007c02e8c350c61000601a801109ea0064348802b004a01740048865000203441b28255061d000601a8011006610440078003000a00fc0004019806a004427a84cf00520094002806302f1003e0128035002200ac02e86cb000a006c27a84fd0d22133c9a38019001e03f402d8178803300d4008801b09ea133c268868d09fa00ac0148003003e017436580f700be007400c8027009e18c405680a0803b00d4008801b09fa03dc02f84f50d22017400e8069065d007602e801d109d006e00d80110052001437081c700c61642005c2ff001500d6020800a8057014c004c0090015003e00580410821002e00780550015008e6b78d750c6a35c2005c0250046014c00780350bba012c00d800b08923b2488d83091cc61a4434580491ee9002e011816d003600f4029800f0096103c20483f9083e00ac01d90c122723f1489d8039070611a4758800b1eea05fc04e91d1207a11043ec87030e0e4ac43be86e30f420eac3c285071c8500ee00780350096))) (q (ReplayFast.packedGroup 2 0x1610f92630fba1f7c39187391399000e001801f187d000e00a8003005200946268c4302761f5c3fd8ce50cb1000e0008c19074a301c01080d500b9000602e800908e2000c19280350022000427e83c309ee0edc0028009004a01740058c34800b000c003805c8007002401a8011001e000427e84e50786) (q (ReplayFast.packedGroup 1 0x1400180250026010c08f80c8800b001c00f8005006d001e19e8002800b0004001802d0006047c0018013000a14d4064833d00b201740188051008d) (ReplayFast.packedGroup 0 0x7c001833d000600dc0008005066e009401780e11321000601b8001008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38972 : (runProg 6 (evenMask 217) (s38972,get4 s38972 0) p38972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h63 h64 h75 h76 h84 h88 h90 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38972 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z6878,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4963,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1857 100),(R Z5368 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2646 116),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4214,(R Z7072 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5059 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z5470,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),Z6168,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4400,(R Z7283 u75 75),(R u1 Z398 1)⟩,⟨Z1372,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1372,Z1372⟩,⟨Z2194,Z5610,Z2194,Z2194⟩,⟨Z3373,Z6376,Z3373,Z3373⟩⟩,⟨⟨Z653,Z4674,Z7614,Z653⟩,⟨Z1659,Z5274,Z1659,Z1659⟩,⟨(R Z2427 u63 63),Z5759,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3642,Z6708,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,Z6900,(R u65 Z26 65)⟩,⟨Z882,(R Z4983 u109 109),Z882,Z882⟩,⟨Z1888,(R Z5385 u90 90),Z1888,Z1888⟩,⟨(R (R Z2743 u54 54) u61 61),Z5994,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4275 u90 90),Z7104,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z5492,Z2058,Z2058⟩,⟨(R u57 Z3022 57),(R Z6216 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z459,(R Z4455 u117 117),Z7398,Z459⟩,⟨(R u30 Z1449 30),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2240 u75 75),(R Z5630 u109 109),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3439,Z6448,Z3439,Z3439⟩⟩,⟨⟨Z696,(R (R Z4730 u63 63) u127 127),(R Z7763 u28 28),Z696⟩,⟨Z1718,Z5300,Z1718,Z1718⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5784 u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3691,(R Z6748 u75 75),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,Z6939,(R u1 Z44 1)⟩,⟨Z924,(R Z5017 u117 117),Z924,Z924⟩,⟨Z1937,(R Z5409 u90 90),Z1937,Z1937⟩,⟨(R Z2849 u63 63),(R Z6036 u75 75),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R Z7192 u28 28) u75 75),(R u71 Z321 71)⟩,⟨(R u88 Z1212 88),(R Z5116 u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u57 Z2091 57),Z5515,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z3105 116),Z6280,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4559 u109 109),(R Z7449 u28 28),(R u12 Z547 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5211,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2271,Z5650,Z2271,Z2271⟩,⟨Z3505,(R Z6548 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),Z4924,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1752 100),(R Z5321 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2512 57),(R (R Z5815 u63 63) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3738,Z6779,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4163 u84 84),Z7023,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),Z5037,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1975,Z5434,Z1975,Z1975⟩,⟨(R u88 Z2914 88),(R Z6104 u75 75),(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u7 Z339 7),Z4346,(R Z7223 u75 75),(R u7 Z339 7)⟩,⟨(R u57 Z1251 57),(R (R Z5144 u84 84) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2160 u58 58),(R Z5559 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3322,Z6330,Z3322,Z3322⟩⟩,⟨⟨Z606,(R (R Z4619 u63 63) u127 127),Z7561,Z606⟩,⟨Z1585,Z5233,Z1585,Z1585⟩,⟨(R u126 Z2388 126),Z5733,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3572,Z6604,Z3572,Z3572⟩⟩,⟨⟨Z787,(R Z4945 u90 90),Z787,Z787⟩,⟨(R u100 Z1793 100),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5843 u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3784,Z6815,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,Z6886,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4969,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5373 u90 90),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2693 116),Z5960,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z259,(R Z4240 u117 117),Z7078,Z259⟩,⟨(R u88 Z1103 88),(R Z5066 u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u71 Z2021 71),Z5475,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),(R Z6178 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4407 u117 117),Z7293,(R u65 Z430 65)⟩,⟨(R Z1390 u75 75),(R Z5173 u84 84),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2210,Z5614,Z2210,Z2210⟩,⟨Z3382,Z6392,Z3382,Z3382⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4691 u63 63) u127 127),(R Z7734 u28 28),(R u30 Z658 30)⟩,⟨(R u65 Z1689 65),Z5279,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u109 109),Z5768,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3649,(R Z6721 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4054,(R Z6912 u75 75),(R u65 Z30 65)⟩,⟨Z897,(R Z4987 u117 117),Z897,Z897⟩,⟨Z1897,(R (R Z5394 u90 90) u109 109),Z1897,Z1897⟩,⟨(R u126 Z2813 126),Z6002,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z298,(R Z4279 u90 90),(R Z7133 u28 28),Z298⟩,⟨(R u7 Z1149 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2067 100),(R (R Z5498 u63 63) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3046 121),(R Z6230 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4514,Z7405,(R (R Z487 u76 76) u90 90)⟩,⟨Z1485,(R Z5197 u90 90),Z1485,Z1485⟩,⟨Z2245,(R Z5634 u117 117),Z2245,Z2245⟩,⟨Z3446,Z6468,Z3446,Z3446⟩⟩,⟨⟨(R Z703 u94 94),(R Z4907 u84 84),Z7843,(R Z703 u94 94)⟩,⟨Z1732,(R Z5307 u117 117),Z1732,Z1732⟩,⟨Z2485,(R Z5791 u109 109),Z2485,Z2485⟩,⟨Z3710,(R Z6752 u75 75),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4126 u84 84) u90 90),Z6947,(R u65 Z64 65)⟩,⟨Z938,(R Z5021 u109 109),Z938,Z938⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6048,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4313,(R Z7201 u75 75),(R u71 Z326 71)⟩,⟨(R u88 Z1224 88),(R Z5120 u84 84),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u57 Z2099 57),Z5519,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3120 u128 128),Z6296,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z553 12),Z4578,Z7483,(R u12 Z553 12)⟩,⟨(R u30 Z1521 30),Z5216,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u100 Z2279 100),Z5711,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3515,(R Z6556 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z745 71),Z4932,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1756,Z1756⟩,⟨(R u57 Z2521 57),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3756,Z6785,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4172 u84 84),(R (R Z7043 u28 28) u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R (R Z5041 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R Z5439 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z6114,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4356 u117 117),(R (R Z7250 u28 28) u75 75),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R (R Z5149 u84 84) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2167,(R (R Z5571 u63 63) u127 127),Z2167,Z2167⟩,⟨Z3327,Z6340,Z3327,Z3327⟩⟩,⟨⟨Z620,(R (R Z4635 u109 109) u117 117),(R Z7588 u28 28),Z620⟩,⟨(R Z1601 u127 127),(R Z5239 u109 109),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2394 126),(R (R Z5742 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3603,Z6636,Z3603,Z3603⟩⟩,⟨⟨Z799,(R Z4949 u90 90),Z799,Z799⟩,⟨Z1817,(R (R Z5344 u90 90) u109 109),Z1817,Z1817⟩,⟨(R u116 Z2599 116),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3801,(R Z6841 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z6891 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4973,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1866 100),(R Z5377 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z5970,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z270,(R (R Z4252 u63 63) u127 127),Z7090,Z270⟩,⟨Z1109,(R Z5070 u84 84),Z1109,Z1109⟩,⟨Z2030,(R (R Z5480 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R (R Z6194 u28 28) u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4420 u63 63) u127 127),Z7302,(R u12 Z443 12)⟩,⟨Z1427,(R Z5178 u84 84),Z1427,Z1427⟩,⟨Z2220,Z5619,Z2220,Z2220⟩,⟨Z3388,(R Z6410 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z680,(R (R Z4706 u63 63) u127 127),(R Z7750 u28 28),Z680⟩,⟨(R u65 Z1698 65),(R Z5289 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5773 u63 63) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3668,(R Z6731 u75 75),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4066,Z6925,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),Z5006,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5398 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2821 u117 117),Z6012,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4286 u90 90),Z7155,(R u7 Z309 7)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5093 u84 84),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2071,(R (R Z5502 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u121 Z3059 121),Z6244,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4524 u109 109),Z7415,(R Z491 u90 90)⟩,⟨(R Z1497 u94 94),(R Z5201 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u12 Z2252 12),(R Z5639 u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3475,Z6484,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z710 7),(R Z4914 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1739 100),(R (R Z5312 u63 63) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2498,Z5800,Z2498,Z2498⟩,⟨Z3716,(R Z6757 u75 75),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4137 u84 84),Z6956,(R u65 Z68 65)⟩,⟨Z958,(R Z5025 u117 117),Z958,Z958⟩,⟨Z1957,Z5420,Z1957,Z1957⟩,⟨(R Z2876 u127 127),Z6068,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4328,(R Z7209 u75 75),(R u71 Z330 71)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5124 u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u121 Z2119 121),(R Z5538 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),(R Z6312 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4587 u63 63) u127 127),(R Z7525 u28 28),(R u12 Z561 12)⟩,⟨Z1574,Z5222,Z1574,Z1574⟩,⟨(R Z2291 u76 76),(R (R Z5716 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3522,(R Z6568 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z758,(R (R Z4936 u63 63) u127 127),Z758,Z758⟩,⟨Z1765,(R Z5331 u90 90),Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3762,Z6789,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4184 u84 84),Z7055,(R Z164 u36 36)⟩,⟨Z1047,(R Z5047 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1992 7),Z5458,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6132 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4364,(R (R Z7254 u28 28) u75 75),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u30 Z1305 30),(R (R Z5153 u84 84) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2177,(R (R Z5580 u63 63) u127 127),Z2177,Z2177⟩,⟨Z3337,Z6352,Z3337,Z3337⟩⟩,⟨⟨Z628,(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7592 u28 28),Z628⟩,⟨(R Z1605 u127 127),Z5244,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2403,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2403,Z2403⟩,⟨Z3611,Z6658,Z3611,Z3611⟩⟩,⟨⟨(R Z806 u76 76),Z4955,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1848 100),(R (R Z5348 u90 90) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2629,Z5854,Z2629,Z2629⟩,⟨Z3808,(R Z6845 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z6895,(R u65 Z22 65)⟩,⟨Z873,Z4977,Z873,Z873⟩,⟨Z1876,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1876,Z1876⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5980,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z290,(R Z4260 u90 90),Z7099,Z290⟩,⟨Z1121,(R (R Z5075 u84 84) u90 90),Z1121,Z1121⟩,⟨(R Z2052 u36 36),Z5488,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6204 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4439 u109 109),Z7325,(R u12 Z452 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2236,(R (R Z5624 u63 63) u127 127),Z2236,Z2236⟩,⟨Z3428,Z6428,Z3428,Z3428⟩⟩,⟨⟨Z687,(R Z4716 u117 117),(R Z7755 u28 28),Z687⟩,⟨(R u65 Z1704 65),Z5296,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z5780,Z2463,Z2463⟩,⟨Z3675,Z6735,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,Z6932,(R u1 Z39 1)⟩,⟨Z917,Z5012,Z917,Z917⟩,⟨Z1924,(R Z5403 u90 90),Z1924,Z1924⟩,⟨Z2829,Z6026,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z317 7),(R Z4296 u90 90),(R Z7175 u75 75),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5102 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,(R (R Z5508 u63 63) u127 127),Z2080,Z2080⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6264,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4546,(R Z7445 u28 28),(R u12 Z499 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5205 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u12 Z2261 12),(R Z5643 u117 117),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3498,(R Z6538 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5317 u90 90),Z1744,Z1744⟩,⟨(R Z2505 u128 128),(R Z5807 u117 117),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3725,Z6764,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z87,(R Z4147 u84 84),(R Z6993 u28 28),Z87⟩,⟨(R Z968 u84 84),(R (R Z5032 u109 109) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1971,Z5426,Z1971,Z1971⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6084,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,(R Z4338 u109 109),(R (R Z7217 u28 28) u75 75),Z334⟩,⟨Z1235,(R (R Z5140 u84 84) u109 109),Z1235,Z1235⟩,⟨Z2136,Z5552,Z2136,Z2136⟩,⟨Z3317,Z6320,Z3317,Z3317⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4602,Z7543,(R (R u12 Z572 12) u28 28)⟩,⟨Z1580,Z5229,Z1580,Z1580⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5727 u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3564,Z6584,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z775 12),(R Z4941 u90 90),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1788 u36 36),(R Z5335 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2548 121),Z5838,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,Z6802,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4192 u90 90),Z7063,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),Z5462,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6148,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4383,(R Z7267 u75 75),(R u88 (R u71 Z370 71) 88)⟩,⟨(R Z1363 u28 28),(R Z5159 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2186,(R (R Z5586 u63 63) u127 127),Z2186,Z2186⟩,⟨Z3355,Z6366,Z3355,Z3355⟩⟩,⟨⟨(R Z649 u109 109),Z4654,Z7598,(R Z649 u109 109)⟩,⟨Z1638,Z5266,Z1638,Z1638⟩,⟨Z2412,Z5754,Z2412,Z2412⟩,⟨Z3632,Z6680,Z3632,Z3632⟩⟩,⟨⟨Z811,Z4959,Z811,Z811⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5363 u90 90),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2637 u52 52),(R (R Z5862 u63 63) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3825,Z6865,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z6880,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z4965 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5370 u90 90),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2649 116),(R (R Z5872 u63 63) u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4230,Z7074,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5060 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2016 71),Z5471,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z6172 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4404,(R Z7284 u75 75),(R u65 Z418 65)⟩,⟨Z1376,(R (R Z5165 u84 84) u109 109),Z1376,Z1376⟩,⟨Z2196,Z5611,Z2196,Z2196⟩,⟨Z3375,Z6380,Z3375,Z3375⟩⟩,⟨⟨Z654,(R Z4679 u117 117),Z7623,Z654⟩,⟨(R u1 Z1663 1),Z5275,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,(R (R Z5760 u63 63) u127 127),Z2432,Z2432⟩,⟨Z3644,Z6713,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3903 u84 84),(R (R Z6907 u28 28) u75 75),(R u65 Z27 65)⟩,⟨Z884,Z4984,Z884,Z884⟩,⟨Z1893,(R Z5387 u90 90),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),Z5996,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R Z4276 u90 90),(R Z7130 u28 28),Z295⟩,⟨(R u7 Z1145 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2059,(R (R Z5493 u63 63) u127 127),Z2059,Z2059⟩,⟨(R u57 Z3032 57),(R Z6218 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z460,(R (R Z4466 u63 63) u127 127),(R Z7401 u28 28),Z460⟩,⟨(R u30 Z1450 30),(R Z5193 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2241 u75 75),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3441,(R Z6456 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4731 u63 63) u127 127),(R Z7765 u28 28),(R Z699 u94 94)⟩,⟨Z1720,Z5301,Z1720,Z1720⟩,⟨Z2481,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2481,Z2481⟩,⟨Z3696,(R Z6749 u75 75),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4107 u117 117),Z6940,(R u1 Z45 1)⟩,⟨Z926,Z5018,Z926,Z926⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2850 u63 63),Z6040,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7193 u75 75),(R u71 Z322 71)⟩,⟨(R u88 Z1217 88),(R Z5117 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u57 Z2093 57),Z5516,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 Z3106 116),Z6284,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z548 12),Z4567,(R Z7450 u28 28),(R u12 Z548 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5212,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2273 100),(R (R Z5651 u63 63) u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3508,(R Z6550 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z733 71),Z4927,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1753 100),(R Z5322 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2515 57),(R (R Z5816 u63 63) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3739,Z6780,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4166 u84 84),(R Z7038 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5038 u117 117),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z1976,Z5436,Z1976,Z1976⟩,⟨(R u116 (R u88 Z2917 88) 116),Z6108,(R u116 (R u88 Z2917 88) 116),(R u116 (R u88 Z2917 88) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4350,(R Z7224 u75 75),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R Z5146 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5561 u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3323,Z6332,Z3323,Z3323⟩⟩,⟨⟨Z609,(R (R Z4620 u63 63) u127 127),Z7563,Z609⟩,⟨Z1590,(R (R Z5234 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u126 Z2390 126),(R Z5734 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3574,Z6620,Z3574,Z3574⟩⟩,⟨⟨Z788,(R Z4946 u90 90),Z788,Z788⟩,⟨(R u100 Z1796 100),(R Z5341 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5844,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3786,Z6817,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z6887,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4970,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1862 100),(R (R Z5374 u90 90) u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z5962 u75 75),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z267,Z4243,Z7087,Z267⟩,⟨(R u88 Z1105 88),(R Z5067 u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u71 Z2022 71),Z5476,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),(R Z6180 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4408 u117 117),(R Z7297 u28 28),(R u65 Z431 65)⟩,⟨(R Z1391 u75 75),(R (R Z5174 u84 84) u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2212,Z5615,Z2212,Z2212⟩,⟨Z3384,Z6398,Z3384,Z3384⟩⟩,⟨⟨Z663,Z4698,(R Z7735 u28 28),Z663⟩,⟨(R u65 Z1692 65),(R Z5281 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5769,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3651,Z6723,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4058 u90 90),(R Z6913 u75 75),(R u65 Z31 65)⟩,⟨Z909,Z4988,Z909,Z909⟩,⟨Z1898,(R (R Z5395 u90 90) u109 109),Z1898,Z1898⟩,⟨(R u126 Z2815 126),Z6004,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4280 u90 90),(R Z7134 u28 28),(R u7 Z304 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u100 Z2068 100),(R Z5499 u117 117),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z3047 121),(R Z6232 u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4515,Z7406,(R Z488 u76 76)⟩,⟨Z1487,(R Z5198 u90 90),Z1487,Z1487⟩,⟨(R u12 Z2246 12),Z5636,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3447,Z6472,Z3447,Z3447⟩⟩,⟨⟨(R Z704 u94 94),(R Z4908 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1734 u36 36),(R Z5308 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2487,(R (R Z5792 u109 109) u117 117),Z2487,Z2487⟩,⟨Z3712,(R (R Z6754 u28 28) u75 75),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4128 u84 84) u90 90),(R Z6949 u28 28),(R u65 Z65 65)⟩,⟨Z940,Z5022,Z940,Z940⟩,⟨Z1951,(R Z5415 u90 90),Z1951,Z1951⟩,⟨(R (R Z2873 u117 117) u127 127),Z6052,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4316,(R Z7202 u75 75),(R u71 Z327 71)⟩,⟨(R u88 Z1228 88),(R Z5121 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u57 Z2102 57),(R (R Z5520 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6300,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4582,Z7485,(R u12 Z555 12)⟩,⟨Z1553,Z5217,Z1553,Z1553⟩,⟨Z2280,Z5712,Z2280,Z2280⟩,⟨Z3517,(R Z6558 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),(R Z4933 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R Z5327 u90 90),Z1757,Z1757⟩,⟨(R u57 Z2522 57),(R Z5823 u109 109),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3758,Z6786,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4176 u84 84) u117 117),(R Z7049 u75 75),Z141⟩,⟨Z1038,Z5042,Z1038,Z1038⟩,⟨(R u7 Z1986 7),Z5440,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6118,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4358,(R (R Z7251 u28 28) u75 75),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u121 Z1280 121),(R Z5150 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2169,(R (R Z5576 u63 63) u127 127),Z2169,Z2169⟩,⟨Z3328,Z6346,Z3328,Z3328⟩⟩,⟨⟨Z621,(R (R Z4636 u109 109) u117 117),(R Z7589 u28 28),Z621⟩,⟨(R Z1602 u127 127),Z5240,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2396 u109 109),(R Z5743 u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3608,Z6644,Z3608,Z3608⟩⟩,⟨⟨Z800,(R Z4950 u90 90),Z800,Z800⟩,⟨(R u100 Z1845 100),(R Z5345 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2602 116),(R (R Z5851 u63 63) u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3803,(R Z6842 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z6892,(R u65 Z19 65)⟩,⟨Z859,Z4974,Z859,Z859⟩,⟨Z1871,(R (R Z5378 u90 90) u117 117),Z1871,Z1871⟩,⟨(R u116 (R u100 Z2704 100) 116),Z5972,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z271,(R Z4254 u90 90),Z7091,Z271⟩,⟨(R u88 Z1114 88),(R Z5071 u84 84),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2038,(R Z5481 u109 109),Z2038,Z2038⟩,⟨(R u121 Z2964 121),(R (R Z6196 u28 28) u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u12 Z444 12),Z4431,Z7303,(R u12 Z444 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5181 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2223,Z5620,Z2223,Z2223⟩,⟨Z3390,(R Z6412 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z682,(R (R Z4707 u63 63) u127 127),(R Z7751 u28 28),Z682⟩,⟨(R u65 Z1700 65),(R Z5290 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z5776,Z2454,Z2454⟩,⟨Z3670,Z6732,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,Z4068,Z6926,Z35⟩,⟨(R (R Z914 u84 84) u90 90),Z5007,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5400 u90 90),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2825,Z6014,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z312 7),(R Z4290 u90 90),Z7158,(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),(R Z5095 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,(R Z5503 u117 117),Z2072,Z2072⟩,⟨(R u121 Z3060 121),Z6248,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4531,Z7417,(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1498 u94 94),(R Z5202 u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2254,Z5640,Z2254,Z2254⟩,⟨Z3488,Z6492,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z713 7),(R Z4915 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),(R Z5313 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2501 u128 128),(R (R Z5801 u63 63) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3718,(R Z6760 u75 75),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4139 u84 84),(R Z6961 u28 28),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),Z5027,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1962,Z5422,Z1962,Z1962⟩,⟨(R (R Z2877 u117 117) u127 127),Z6072,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4330,(R Z7210 u75 75),(R u71 Z331 71)⟩,⟨(R u88 Z1232 88),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u121 Z2123 121),(R (R Z5541 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z6314,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4591 u109 109),(R Z7527 u28 28),(R u12 Z564 12)⟩,⟨(R Z1577 u63 63),Z5224,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2310,(R Z5717 u109 109),Z2310,Z2310⟩,⟨Z3524,Z6572,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z765 12),(R Z4937 u90 90),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1779,(R (R Z5332 u90 90) u109 109),Z1779,Z1779⟩,⟨(R u121 Z2541 121),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,Z6792,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7058 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1049,Z5048,Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z5459,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6136,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4366 u63 63) u127 127),(R Z7258 u75 75),(R u71 Z367 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5155 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2180,(R Z5581 u117 117),Z2180,Z2180⟩,⟨Z3339,Z6356,Z3339,Z3339⟩⟩,⟨⟨Z631,(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7593 u28 28),Z631⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨Z2405,Z5750,Z2405,Z2405⟩,⟨Z3613,Z6660,Z3613,Z3613⟩⟩,⟨⟨(R Z807 u76 76),Z4956,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1849 100),(R Z5349 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2632,(R (R Z5856 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3820,Z6852,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z6896,(R u65 Z23 65)⟩,⟨Z875,(R (R Z4978 u63 63) u127 127),Z875,Z875⟩,⟨Z1877,(R (R Z5382 u90 90) u109 109),Z1877,Z1877⟩,⟨Z2735,Z5984,Z2735,Z2735⟩⟩,⟨⟨Z291,(R Z4261 u90 90),Z7100,Z291⟩,⟨(R Z1127 u94 94),(R (R Z5077 u84 84) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u36 36),Z5489,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3018,(R Z6206 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z453 12),Z4443,Z7328,(R u12 Z453 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5188 u84 84) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2237 u75 75),(R Z5626 u109 109),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3430,Z6432,Z3430,Z3430⟩⟩,⟨⟨Z689,(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7758 u28 28),Z689⟩,⟨Z1706,(R (R Z5297 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2472,Z5781,Z2472,Z2472⟩,⟨Z3677,(R Z6738 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4086,Z6933,(R u1 Z40 1)⟩,⟨Z919,(R Z5013 u109 109),Z919,Z919⟩,⟨Z1925,(R Z5405 u90 90),Z1925,Z1925⟩,⟨Z2837,Z6028,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4299 u90 90) u117 117),(R Z7184 u75 75),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5105 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5510,Z2083,Z2083⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6268,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4552 u63 63) u127 127),(R Z7446 u28 28),(R u12 Z500 12)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5206 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2263 u36 36),(R (R Z5646 u63 63) u127 127),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3500,(R Z6540 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R Z4921 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z5318 u90 90),Z1746,Z1746⟩,⟨(R Z2506 u128 128),Z5809,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3733,Z6765,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4150 u84 84),(R Z6995 u28 28),Z88⟩,⟨Z969,(R Z5033 u109 109),Z969,Z969⟩,⟨Z1972,(R Z5427 u117 117),Z1972,Z1972⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z6092,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4339 u109 109),(R Z7218 u75 75),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R Z5141 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z5553,Z2151,Z2151⟩,⟨Z3318,Z6322,Z3318,Z3318⟩⟩,⟨⟨Z599,(R Z4608 u117 117),Z7549,Z599⟩,⟨Z1581,Z5230,Z1581,Z1581⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5728 u109 109) u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3568,Z6588,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z776 12),(R Z4942 u90 90),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1790 u36 36),(R (R Z5336 u90 90) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2556 u117 117),Z5840,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3780,Z6803,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4194,Z7064,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5055 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2007 71),(R (R Z5463 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),Z6152,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R Z4391 u109 109),(R Z7268 u75 75),Z387⟩,⟨(R Z1364 u28 28),(R Z5160 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2187,Z5603,Z2187,Z2187⟩,⟨Z3357,Z6368,Z3357,Z3357⟩⟩,⟨⟨(R Z650 u109 109),(R Z4659 u117 117),Z7601,(R Z650 u109 109)⟩,⟨(R u88 Z1640 88),(R (R Z5267 u63 63) u127 127),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2423,Z5756,Z2423,Z2423⟩,⟨Z3633,Z6688,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),Z4960,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1853 100),(R Z5364 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2642 116),(R Z5863 u117 117),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3827,Z6866,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R Z6884 u75 75),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4966,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1859 100),(R Z5371 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2658,Z5956,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4231,Z7075,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5063 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R (R Z5472 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z6174 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4405 u117 117),(R Z7287 u75 75),(R u65 Z421 65)⟩,⟨(R Z1388 u75 75),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2198,Z5612,Z2198,Z2198⟩,⟨Z3378,Z6382,Z3378,Z3378⟩⟩,⟨⟨(R u30 Z655 30),Z4683,Z7627,(R u30 Z655 30)⟩,⟨(R u1 Z1666 1),(R (R Z5276 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,(R Z5766 u109 109),Z2434,Z2434⟩,⟨Z3645,Z6716,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3915,(R Z6909 u75 75),(R u65 Z28 65)⟩,⟨Z885,Z4985,Z885,Z885⟩,⟨Z1894,(R Z5388 u90 90),Z1894,Z1894⟩,⟨(R u126 Z2809 126),Z5998,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z296,(R Z4277 u90 90),(R Z7131 u28 28),Z296⟩,⟨(R u7 Z1146 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2061 100),Z5494,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3033 57),(R Z6220 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,(R (R Z4467 u63 63) u127 127),Z7402,Z473⟩,⟨(R u30 Z1455 30),(R Z5194 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2242,Z5632,Z2242,Z2242⟩,⟨Z3443,Z6460,Z3443,Z3443⟩⟩,⟨⟨(R Z701 u94 94),(R Z4904 u84 84),(R Z7767 u28 28),(R Z701 u94 94)⟩,⟨Z1729,(R (R Z5302 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2482,(R (R Z5787 u63 63) u127 127),Z2482,Z2482⟩,⟨Z3707,(R Z6750 u75 75),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4119 u63 63) u127 127),Z6941,(R u65 Z62 65)⟩,⟨Z932,Z5019,Z932,Z932⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5412 u90 90) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2851 u63 63),Z6044,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7194 u75 75),(R u71 Z324 71)⟩,⟨(R u88 Z1222 88),(R Z5118 u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u57 Z2095 57),(R Z5517 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3107,Z6292,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z550 12),Z4570,Z7457,(R u12 Z550 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5213,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2274,(R (R Z5652 u63 63) u127 127),Z2274,Z2274⟩,⟨Z3509,(R Z6552 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z739 71),Z4930,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),(R (R Z5323 u90 90) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2516 57),(R Z5818 u109 109),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3753,(R Z6783 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4167 u84 84),(R Z7039 u75 75),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z5039,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1977,Z5437,Z1977,Z1977⟩,⟨(R u116 (R u88 Z2923 88) 116),Z6110,(R u116 (R u88 Z2923 88) 116),(R u116 (R u88 Z2923 88) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4352,(R Z7234 u75 75),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5562 u109 109) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3325,Z6334,Z3325,Z3325⟩⟩,⟨⟨Z615,(R Z4627 u109 109),(R Z7568 u28 28),Z615⟩,⟨Z1591,Z5237,Z1591,Z1591⟩,⟨(R u126 Z2391 126),(R (R Z5737 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3577,Z6628,Z3577,Z3577⟩⟩,⟨⟨Z794,(R Z4947 u90 90),Z794,Z794⟩,⟨(R u100 Z1797 100),(R Z5342 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5846 u63 63) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3787,Z6825,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,Z6888,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z4971 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5375 u90 90),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2697 116),(R Z5964 u75 75),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z268,(R (R Z4249 u63 63) u127 127),Z7088,Z268⟩,⟨(R u88 Z1106 88),(R Z5068 u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u71 Z2023 71),Z5478,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6184 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4418 u63 63) u127 127),Z7299,(R Z436 u75 75)⟩,⟨(R Z1392 u75 75),(R Z5176 u84 84),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2213,(R (R Z5616 u63 63) u127 127),Z2213,Z2213⟩,⟨Z3385,Z6400,Z3385,Z3385⟩⟩,⟨⟨(R u30 Z664 30),Z4700,(R Z7742 u28 28),(R u30 Z664 30)⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5771,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3663,Z6725,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u90 90),Z6918,(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4989,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z6008,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4282 u90 90) u109 109),Z7146,(R u7 Z305 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5089 u84 84),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u100 Z2069 100),Z5500,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z3048 121),Z6236,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4518,Z7407,(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1495 u94 94),(R Z5199 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2248,(R (R Z5637 u63 63) u127 127),Z2248,Z2248⟩,⟨Z3449,Z6476,Z3449,Z3449⟩⟩,⟨⟨Z705,(R Z4911 u84 84),Z705,Z705⟩,⟨(R Z1735 u36 36),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2489,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2489,Z2489⟩,⟨Z3713,(R Z6755 u75 75),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4130 u84 84),Z6953,(R u65 Z66 65)⟩,⟨Z943,Z5023,Z943,Z943⟩,⟨Z1952,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1952,Z1952⟩,⟨(R Z2874 u117 117),Z6056,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4319,(R (R Z7205 u28 28) u75 75),(R u71 Z328 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5122 u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u121 Z2112 121),Z5533,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3197 126),Z6304,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4585 u63 63) u127 127),(R Z7491 u28 28),(R u12 Z557 12)⟩,⟨Z1554,Z5219,Z1554,Z1554⟩,⟨(R u100 Z2282 100),(R Z5713 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3519,(R Z6560 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),Z4934,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R Z5329 u90 90),Z1758,Z1758⟩,⟨(R u57 Z2524 57),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3759,Z6787,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4178 u84 84),(R Z7050 u75 75),(R u12 Z155 12)⟩,⟨Z1044,(R Z5043 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6124,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4360,(R (R Z7252 u28 28) u75 75),(R u71 Z364 71)⟩,⟨(R u30 Z1293 30),(R Z5151 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2171,(R Z5577 u117 117),Z2171,Z2171⟩,⟨Z3333,Z6348,Z3333,Z3333⟩⟩,⟨⟨Z623,(R Z4642 u109 109),(R Z7590 u28 28),Z623⟩,⟨(R Z1603 u127 127),Z5241,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2401,Z5744,Z2401,Z2401⟩,⟨Z3609,Z6652,Z3609,Z3609⟩⟩,⟨⟨Z804,(R (R (R Z4951 u63 63) u90 90) u127 127),Z804,Z804⟩,⟨(R u100 Z1846 100),(R Z5346 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2611,(R (R Z5852 u63 63) u127 127),Z2611,Z2611⟩,⟨Z3805,(R Z6843 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,Z6893,(R u65 Z20 65)⟩,⟨Z864,(R Z4975 u117 117),Z864,Z864⟩,⟨Z1873,(R Z5379 u90 90),Z1873,Z1873⟩,⟨(R u116 (R u100 Z2706 100) 116),Z5974,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z287,(R Z4256 u90 90),Z7092,Z287⟩,⟨(R u88 Z1115 88),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2044,(R Z5483 u109 109),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6198 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z447,Z4434,Z7316,Z447⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2226,(R Z5621 u117 117),Z2226,Z2226⟩,⟨Z3425,Z6416,Z3425,Z3425⟩⟩,⟨⟨Z683,(R Z4711 u117 117),(R Z7753 u28 28),Z683⟩,⟨(R u65 Z1701 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z5777,Z2459,Z2459⟩,⟨Z3672,Z6733,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4078,Z6927,(R u1 Z36 1)⟩,⟨(R Z915 u90 90),(R Z5008 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5401 u90 90),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2826,Z6016,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),(R Z4291 u90 90),Z7163,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5097 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2073 100),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z3069 u127 127),(R Z6256 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4537 u117 117),Z7419,(R u12 Z496 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5203 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u12 Z2255 12),Z5641,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3491,(R Z6534 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4917 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1741 100),(R Z5314 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2503 u128 128),Z5802,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3719,(R Z6761 u75 75),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4145 u84 84),Z6967,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z5028 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,(R Z5423 u109 109),Z1963,Z1963⟩,⟨Z2878,Z6076,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),Z4331,(R Z7211 u75 75),(R u71 Z332 71)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5138 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u121 Z2125 121),(R (R Z5550 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),Z6316,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4595,(R Z7528 u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1578 u63 63),Z5226,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2313,Z5720,Z2313,Z2313⟩,⟨Z3525,Z6576,Z3525,Z3525⟩⟩,⟨⟨(R u12 Z770 12),(R Z4938 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1782,(R Z5333 u90 90),Z1782,Z1782⟩,⟨(R u121 Z2542 121),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,Z6793,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4187 u63 63) u84 84) u127 127),Z7060,Z194⟩,⟨Z1054,(R (R Z5050 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R Z5460 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z6140,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z4367 u63 63) u127 127),(R Z7261 u75 75),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1341,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1341,Z1341⟩,⟨Z2183,(R (R (R Z5583 u63 63) u117 117) u127 127),Z2183,Z2183⟩,⟨Z3351,(R Z6362 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z646,Z4650,(R Z7594 u28 28),Z646⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z5246 u63 63) u127 127),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨Z2406,(R (R Z5751 u63 63) u127 127),Z2406,Z2406⟩,⟨Z3619,Z6664,Z3619,Z3619⟩⟩,⟨⟨(R Z809 u76 76),Z4957,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5350 u90 90),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2634 u52 52),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3823,Z6857,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z6897,(R u65 Z24 65)⟩,⟨Z877,Z4981,Z877,Z877⟩,⟨Z1879,(R Z5383 u90 90),Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5990 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z292,(R Z4270 u90 90),Z7102,Z292⟩,⟨Z1129,(R (R Z5078 u84 84) u90 90),Z1129,Z1129⟩,⟨(R Z2055 u36 36),(R Z5490 u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3020 57),(R Z6208 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z454 12),Z4447,(R Z7357 u28 28),(R u12 Z454 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2238 u75 75),(R (R Z5628 u109 109) u117 117),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3433,Z6436,Z3433,Z3433⟩⟩,⟨⟨Z691,(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7759 u28 28),Z691⟩,⟨Z1712,Z5298,Z1712,Z1712⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5782 u63 63) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3689,Z6744,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4091 u109 109),(R Z6936 u28 28),(R u1 Z41 1)⟩,⟨Z921,Z5015,Z921,Z921⟩,⟨Z1928,(R Z5406 u90 90),Z1928,Z1928⟩,⟨Z2838,Z6030,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),(R Z4304 u90 90),(R Z7188 u75 75),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5106 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5511,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6272,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4554,(R Z7447 u28 28),(R u12 Z503 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2269,(R Z5648 u117 117),Z2269,Z2269⟩,⟨Z3501,(R Z6542 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),Z4922,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),(R (R Z5319 u90 90) u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2507,(R (R Z5810 u63 63) u127 127),Z2507,Z2507⟩,⟨Z3735,(R Z6769 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4154 u84 84),(R Z6996 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R (R (R Z5035 u63 63) u109 109) u127 127),Z973,Z973⟩,⟨Z1973,(R (R Z5430 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u116 Z2910 116),Z6100,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4340 u109 109),(R Z7220 u75 75),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5142 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5555 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z6324,Z3319,Z3319⟩⟩,⟨⟨Z603,Z4614,Z7557,Z603⟩,⟨Z1582,(R Z5231 u117 117),Z1582,Z1582⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,Z6592,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z777 12),(R Z4943 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1791,(R Z5337 u90 90),Z1791,Z1791⟩,⟨Z2560,Z5841,Z2560,Z2560⟩,⟨Z3782,(R Z6808 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4200,Z7068,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5056 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2010 71),Z5467,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),Z6154,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4392 u109 109),(R Z7278 u75 75),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R (R Z5161 u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2188,Z5606,Z2188,Z2188⟩,⟨Z3359,Z6370,Z3359,Z3359⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4670 u63 63) u127 127),Z7604,(R Z651 u109 109)⟩,⟨(R u88 Z1649 88),Z5271,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2425 u63 63),(R Z5757 u117 117),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3635,Z6692,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),Z4961,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5366 u90 90),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2643 116),(R (R Z5868 u63 63) u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3828,Z6869,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3837,Z6885,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4968,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2665,Z5958,Z2665,Z2665⟩⟩,⟨⟨Z247,(R Z4239 u117 117),Z7077,Z247⟩,⟨(R u30 Z1093 30),(R Z5064 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2019 71),(R Z5473 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z6176 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4406 u117 117),(R Z7289 u75 75),(R u65 Z422 65)⟩,⟨Z1389,(R Z5172 u84 84),Z1389,Z1389⟩,⟨Z2207,(R Z5613 u117 117),Z2207,Z2207⟩,⟨Z3380,Z6384,Z3380,Z3380⟩⟩,⟨⟨Z657,(R (R Z4689 u63 63) u127 127),Z7629,Z657⟩,⟨(R u1 Z1672 1),Z5278,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3647,Z6717,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3918,(R Z6911 u75 75),(R u65 Z29 65)⟩,⟨Z887,Z4986,Z887,Z887⟩,⟨Z1895,(R (R (R Z5389 u63 63) u90 90) u127 127),Z1895,Z1895⟩,⟨(R u126 Z2812 126),Z6000,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z297,(R Z4278 u90 90),(R Z7132 u28 28),Z297⟩,⟨(R u7 Z1148 7),(R (R Z5085 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,Z5496,Z2064,Z2064⟩,⟨(R u57 Z3034 57),(R Z6224 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z484,Z4513,Z7403,Z484⟩,⟨Z1461,(R Z5195 u90 90),Z1461,Z1461⟩,⟨Z2243,Z5633,Z2243,Z2243⟩,⟨Z3445,Z6464,Z3445,Z3445⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4905 u84 84) u90 90),Z7808,(R Z702 u94 94)⟩,⟨Z1730,(R (R Z5306 u63 63) u127 127),Z1730,Z1730⟩,⟨Z2484,(R (R Z5788 u63 63) u127 127),Z2484,Z2484⟩,⟨Z3708,(R Z6751 u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4123 u84 84),Z6942,(R u65 Z63 65)⟩,⟨Z935,(R (R Z5020 u63 63) u127 127),Z935,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5413 u90 90) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2857,Z6046,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7198 u75 75),(R u71 Z325 71)⟩,⟨(R u88 Z1223 88),(R (R Z5119 u84 84) u109 109),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u57 Z2097 57),Z5518,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u116 Z3117 116),Z6294,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4575 u117 117),Z7464,(R u12 Z551 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5215,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u100 Z2276 100),Z5710,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3512,(R Z6554 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z740 71),Z4931,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5324 u90 90),Z1755,Z1755⟩,⟨(R u57 Z2518 57),(R (R Z5819 u109 109) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,Z6784,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4170 u84 84),(R Z7040 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5040,Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5438,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6112,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4354 u117 117),(R (R Z7249 u28 28) u75 75),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5148 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,(R (R (R Z5565 u63 63) u109 109) u127 127),Z2166,Z2166⟩,⟨Z3326,Z6336,Z3326,Z3326⟩⟩,⟨⟨Z618,(R (R Z4633 u109 109) u117 117),Z7577,Z618⟩,⟨Z1600,Z5238,Z1600,Z1600⟩,⟨(R u126 Z2393 126),Z5738,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3579,Z6632,Z3579,Z3579⟩⟩,⟨⟨Z798,(R (R Z4948 u90 90) u117 117),Z798,Z798⟩,⟨(R u100 Z1799 100),(R Z5343 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2598 116),(R Z5847 u117 117),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3789,(R Z6840 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,Z6889,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4972,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5376 u90 90),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z5968,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z269,(R (R Z4251 u63 63) u127 127),Z7089,Z269⟩,⟨Z1108,(R (R Z5069 u84 84) u117 117),Z1108,Z1108⟩,⟨Z2024,Z5479,Z2024,Z2024⟩,⟨(R u121 Z2962 121),(R Z6188 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,(R (R Z4419 u63 63) u127 127),Z7300,Z440⟩,⟨(R Z1393 u75 75),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2217,Z5618,Z2217,Z2217⟩,⟨Z3386,Z6404,Z3386,Z3386⟩⟩,⟨⟨Z679,Z4704,(R Z7743 u28 28),Z679⟩,⟨(R u65 Z1695 65),(R (R Z5284 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u127 127),Z5772,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3665,Z6726,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4062,Z6924,(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4990 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1919 u109 109),(R Z5397 u90 90),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2818 126),Z6010,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4283 u90 90) u109 109),Z7147,(R u7 Z306 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5091 u84 84),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2070,Z5501,Z2070,Z2070⟩,⟨(R u121 Z3058 121),Z6240,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4523 u109 109),(R Z7413 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1496 u94 94),(R (R Z5200 u90 90) u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u12 Z2249 12),Z5638,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3472,Z6480,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R Z4912 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1736 u36 36),(R (R Z5311 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2495,Z5796,Z2495,Z2495⟩,⟨Z3715,(R Z6756 u75 75),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4136 u84 84),Z6955,(R u65 Z67 65)⟩,⟨Z954,Z5024,Z954,Z954⟩,⟨Z1954,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1954,Z1954⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6062 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4326,(R Z7207 u75 75),(R u71 Z329 71)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5123 u84 84) u117 117),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u121 Z2117 121),Z5537,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),(R Z6310 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4586 u63 63) u127 127),(R Z7522 u28 28),(R u12 Z559 12)⟩,⟨Z1559,(R (R Z5221 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u100 Z2285 100),Z5715,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3521,(R Z6566 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z754 u75 75),Z4935,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1763,(R Z5330 u90 90),Z1763,Z1763⟩,⟨(R u57 Z2525 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3760,Z6788,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4180 u84 84),Z7054,(R u12 Z158 12)⟩,⟨Z1046,(R (R Z5046 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z5457,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z6130 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4362,(R (R Z7253 u28 28) u75 75),(R u71 Z365 71)⟩,⟨(R u30 Z1294 30),(R Z5152 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2175,Z5578,Z2175,Z2175⟩,⟨Z3335,Z6350,Z3335,Z3335⟩⟩,⟨⟨Z625,(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7591 u28 28),Z625⟩,⟨(R Z1604 u127 127),(R Z5243 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2402,(R (R Z5746 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3610,Z6656,Z3610,Z3610⟩⟩,⟨⟨(R Z805 u76 76),Z4952,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5347 u90 90),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2613,(R Z5853 u117 117),Z2613,Z2613⟩,⟨Z3806,(R Z6844 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,Z6894,(R u65 Z21 65)⟩,⟨Z868,Z4976,Z868,Z868⟩,⟨Z1874,(R Z5380 u90 90),Z1874,Z1874⟩,⟨(R u116 (R u100 Z2709 100) 116),Z5976,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z288,(R Z4258 u90 90),(R Z7097 u28 28),Z288⟩,⟨(R u88 Z1118 88),(R (R Z5074 u84 84) u90 90),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2050,(R (R (R Z5487 u63 63) u109 109) u127 127),Z2050,Z2050⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6200 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z450,(R Z4438 u109 109),(R Z7322 u28 28),Z450⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5183 u84 84) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2232,Z5622,Z2232,Z2232⟩,⟨Z3427,Z6424,Z3427,Z3427⟩⟩,⟨⟨Z685,(R Z4712 u117 117),(R Z7754 u28 28),Z685⟩,⟨(R u65 Z1703 65),Z5292,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,(R (R Z5778 u63 63) u127 127),Z2461,Z2461⟩,⟨Z3674,Z6734,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,Z6928,(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5011 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2828,Z6020,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z316 7),(R Z4294 u90 90),Z7167,(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2074 100),(R (R Z5507 u63 63) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3071,Z6260,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z497 12),(R Z4539 u117 117),Z7422,(R u12 Z497 12)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5204 u90 90) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u12 Z2258 12),(R (R Z5642 u63 63) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3495,(R Z6536 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z716 7),(R Z4918 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5316 u90 90),Z1743,Z1743⟩,⟨(R Z2504 u128 128),(R (R Z5806 u63 63) u127 127),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3722,(R Z6763 u75 75),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4146 u84 84),Z6976,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R Z5031 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1966,Z5424,Z1966,Z1966⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6080,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4334,(R Z7212 u75 75),(R u71 Z333 71)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5139 u84 84),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R Z2131 u109 109),(R Z5551 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6318,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4598,Z7542,(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1579 u63 63),Z5228,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5724 u63 63) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3563,Z6580,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z771 12),(R Z4939 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1787 u36 36),(R Z5334 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2547 121),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,(R Z6796 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4190 u90 90),Z7061,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R Z5051 u117 117),Z1060,Z1060⟩,⟨(R u7 Z1996 7),Z5461,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z6144,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4380,(R Z7266 u75 75),(R u71 Z369 71)⟩,⟨Z1358,(R (R Z5157 u84 84) u109 109),Z1358,Z1358⟩,⟨Z2185,(R (R Z5585 u63 63) u127 127),Z2185,Z2185⟩,⟨Z3353,(R Z6364 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z647 u109 109),Z4651,(R Z7596 u28 28),(R Z647 u109 109)⟩,⟨(R u88 Z1637 88),Z5265,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2408,(R (R Z5752 u63 63) u127 127),Z2408,Z2408⟩,⟨Z3620,Z6672,Z3620,Z3620⟩⟩,⟨⟨(R Z810 u76 76),(R Z4958 u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1851 100),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2635 u52 52),(R (R Z5861 u63 63) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3824,Z6858,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z6898,(R u65 Z25 65)⟩,⟨Z879,Z4982,Z879,Z879⟩,⟨Z1885,(R Z5384 u90 90),Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5992 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4274 u90 90),Z7103,Z293⟩,⟨(R u7 Z1141 7),(R (R Z5079 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2057 100),Z5491,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3021 57),(R Z6212 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4453 u117 117),(R Z7358 u28 28),(R u12 Z456 12)⟩,⟨Z1447,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1447,Z1447⟩,⟨(R Z2239 u75 75),(R Z5629 u109 109),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3437,Z6440,Z3437,Z3437⟩⟩,⟨⟨Z693,(R (R Z4727 u63 63) u127 127),(R Z7760 u28 28),Z693⟩,⟨Z1717,(R Z5299 u117 117),Z1717,Z1717⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5783 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3690,Z6745,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4092 u109 109),Z6938,(R u1 Z42 1)⟩,⟨Z922,Z5016,Z922,Z922⟩,⟨Z1931,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1931,Z1931⟩,⟨Z2848,Z6032,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),(R Z4306 u90 90),(R Z7189 u75 75),(R u71 Z320 71)⟩,⟨(R u88 Z1210 88),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u57 Z2089 57),Z5514,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6276,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,Z4555,(R Z7448 u28 28),Z519⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5208,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u100 Z2270 100),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3503,(R Z6544 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),Z4923,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),(R Z5320 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2509 57),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3737,Z6775,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4162 u84 84),(R Z6997 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5036,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z1974,Z5433,Z1974,Z1974⟩,⟨(R u116 (R u88 Z2911 88) 116),(R Z6102 u75 75),(R u116 (R u88 Z2911 88) 116),(R u116 (R u88 Z2911 88) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4342,(R Z7222 u75 75),(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),(R Z5143 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5558 u63 63) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,Z6328,Z3321,Z3321⟩⟩,⟨⟨Z605,(R (R Z4618 u63 63) u127 127),Z7558,Z605⟩,⟨Z1584,Z5232,Z1584,Z1584⟩,⟨(R u126 Z2386 126),Z5732,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,Z6600,Z3570,Z3570⟩⟩,⟨⟨Z782,(R (R Z4944 u90 90) u109 109),Z782,Z782⟩,⟨(R u100 Z1792 100),(R Z5338 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5842 u63 63) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3783,Z6814,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4211,Z7069,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5057 u84 84) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2012 71),Z5468,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2954 121),Z6160,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4399,(R Z7279 u75 75),(R u1 Z392 1)⟩,⟨Z1369,(R Z5163 u84 84),Z1369,Z1369⟩,⟨Z2189,(R (R Z5607 u63 63) u127 127),Z2189,Z2189⟩,⟨Z3372,Z6374,Z3372,Z3372⟩⟩,⟨⟨Z652,(R (R Z4671 u63 63) u127 127),Z7608,Z652⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5273 u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2426 u63 63),Z5758,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3641,Z6700,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z823 1),(R Z4962 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5367 u90 90),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2645 116),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3829,Z6874,Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38972 ok38972)
