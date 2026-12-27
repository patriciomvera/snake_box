import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s11663 : Store4 := (node (node (node (node (node (lf 155653) (lf 1531963) (lf 3162391) (lf 972886381095862292)) (node (lf 1695883) (lf 44535120437257) (lf 119852807929880) (lf 108864000032838)) (node (lf 2214846487) (lf 1794139) (lf 8855473093253559795784) (lf 2214846487)) (node (lf 8633913991695749628042) (lf 131407411962027) (lf 7231799291609604079624) (lf 8633913991695749628042))) (node (node (lf 1597603) (lf 9371810785588751483038) (lf 3440993) (lf 8191237156723686408214)) (node (lf 11879456905) (lf 114912724082885) (lf 1116998272247398444) (lf 8191291225207982391364)) (node (lf 53330676293661) (lf 1679517) (lf 1008926177526284378) (lf 53330676293661)) (node (lf 12819226795) (lf 140203907735727) (lf 936849886690279432) (lf 12819226795))) (node (node (lf 319495) (lf 15235342531) (lf 123154362794008) (lf 999900283084193824)) (node (lf 99516339626117) (lf 14966972615) (lf 136354878357606) (lf 130856380121192)) (node (lf 12148056227) (lf 123710025179345) (lf 136354744451162) (lf 12148056227)) (node (lf 1532083) (lf 1859795) (lf 999917873659625480) (lf 1532083))) (node (node (lf 42334217805837) (lf 8412670172896167501956) (lf 16644735111) (lf 7305703380186586021930)) (node (lf 102815008792731) (lf 981901281160872082) (lf 981901280421822536) (lf 102815008792731)) (node (lf 11879637157) (lf 15369781444) (lf 108862389141536) (lf 11879637157)) (node (lf 855785096216887446) (lf 210015244632126) (lf 972886380558991372) (lf 855785096216887446)))) (node (node (node (lf 286739) (lf 102816283967642) (lf 3244321) (lf 936830093333495828)) (node (lf 1695903) (lf 972888033719779464) (lf 1144034160575987736) (lf 122060287705182)) (node (lf 6375596055) (lf 14967070875) (lf 9371999941716876279880) (lf 6375596055)) (node (lf 97318390243469) (lf 129207784521898) (lf 675614717875765256) (lf 97318390243469))) (node (node (lf 2483101701) (lf 106115288670369) (lf 3252619) (lf 8191246163922941165590)) (node (lf 14027202705) (lf 14027432077) (lf 116561924227148) (lf 999906876395864132)) (node (lf 123708011454621) (lf 69825364451415) (lf 1144034166347645018) (lf 123708011454621)) (node (lf 12953460911) (lf 8855513644349823500462) (lf 7305793433487435923464) (lf 12953460911))) (node (node (lf 1368199) (lf 1613893) (lf 136350985707564) (lf 882793494874718240)) (node (lf 954848892909928580) (lf 53331750395977) (lf 900822185827434554) (lf 954848892909928580)) (node (lf 12148121765) (lf 15101272225) (lf 136354878750822) (lf 12148121765)) (node (lf 12550824083) (lf 17114800375) (lf 828743704692031500) (lf 12550824083))) (node (node (lf 7526974222789667537028) (lf 8486430125394151096454) (lf 136354072715354) (lf 7305766433879904206896)) (node (lf 8043492070650799079562) (lf 14295802005) (lf 1144030867007455304) (lf 8043492070650799079562)) (node (lf 12416491657) (lf 61029942616135) (lf 14899937374) (lf 12416491657)) (node (lf 1107989974287171734) (lf 140204243140798) (lf 675621314945531924) (lf 1107989974287171734)))) (node (node (node (lf 1335429) (lf 12953575611) (lf 3293511) (lf 972865490508840982)) (node (lf 2214731789) (lf 58829979623499) (lf 136351522717724) (lf 972886383914434622)) (node (lf 10671579287) (lf 1794261) (lf 136353670594636) (lf 10671579287)) (node (lf 96768634421388) (lf 69826572574827) (lf 7305631303900850290696) (lf 96768634421388))) (node (node (lf 11074117765) (lf 869299194036617376) (lf 3416479) (lf 828750302701420570)) (node (lf 12013707411) (lf 6375989319) (lf 128657089003626) (lf 8191291226307494019142)) (node (lf 8265006124671624773776) (lf 1144037465621381278) (lf 136355147055210) (lf 8265006124671624773776)) (node (lf 132503030833297) (lf 16175186128) (lf 882780300735184904) (lf 132503030833297))) (node (node (lf 106507) (lf 125907571875973) (lf 136351925231674) (lf 999917875270238240)) (node (lf 86871553228934) (lf 8855446076609906966728) (lf 1117004870659440704) (lf 86871553228934)) (node (lf 15369281669) (lf 15772459235) (lf 1117021365884239974) (lf 15369281669)) (node (lf 101167217918100) (lf 2023655) (lf 828747003226963980) (lf 101167217918100))) (node (node (lf 81605370723245044590002182) (lf 1646665) (lf 16644866187) (lf 999917876343980080)) (node (lf 18143888236565) (lf 123709622493385) (lf 1144024264971305032) (lf 18143888236565)) (node (lf 101166882275464) (lf 1108016365720846502) (lf 828743704423596040) (lf 101166882275464)) (node (lf 16711622837) (lf 3227913) (lf 7305631310497920057364) (lf 16711622837)))) (node (node (node (lf 1335435) (lf 17114325179) (lf 3473755) (lf 118759605059606)) (node (lf 3288604689) (lf 8634004080183119200394) (lf 1117012564825030684) (lf 972886384317087812)) (node (lf 14966579351) (lf 1843405) (lf 119860995244118) (lf 14966579351)) (node (lf 11879702699) (lf 132507192090831) (lf 7674593206973476683784) (lf 11879702699))) (node (node (lf 13221798021) (lf 14161584323) (lf 9059893259) (lf 7674737332057157451802)) (node (lf 7748434236364146507923) (lf 16040730831) (lf 16644472918) (lf 999907975907491910)) (node (lf 11476967587) (lf 193520556818464) (lf 16644866134) (lf 11476967587)) (node (lf 1482931) (lf 16174940336) (lf 8191246156226359771144) (lf 1482931))) (node (node (lf 1155211) (lf 7822338331541218279556) (lf 125357748478024) (lf 118759605190694)) (node (lf 18143619751945) (lf 8855446076609906933904) (lf 1117015865775882304) (lf 18143619751945)) (node (lf 10847144907794593103878) (lf 15772442819) (lf 1117024664687607914) (lf 10847144907794593103878)) (node (lf 12819308711) (lf 136905708208312) (lf 7453250294686092181516) (lf 12819308711))) (node (node (lf 1433745) (lf 57729796874311) (lf 16644472856) (lf 107764488405060)) (node (lf 10537361557) (lf 136354476007636) (lf 1117015866312753224) (lf 10537361557)) (node (lf 90067113590792198824411146) (lf 62129454243913) (lf 972858892499451912) (lf 90067113590792198824411146)) (node (lf 12953526453) (lf 3162383) (lf 7305793440084505690132) (lf 12953526453))))) (node (node (node (node (lf 286725) (lf 105015911211163) (lf 3227927) (lf 8191246162823429537812)) (node (lf 1302663) (lf 57729259970569) (lf 123151745466392) (lf 936859785516154954)) (node (lf 6375612447) (lf 190221820584010) (lf 9371981927318366765128) (lf 6375612447)) (node (lf 1417261) (lf 130857656139978) (lf 7305586267904576503816) (lf 1417261))) (node (node (lf 7158066364012550996100) (lf 35738356162593) (lf 3391851) (lf 882787997316579350)) (node (lf 14026940553) (lf 112713566560397) (lf 136351925567546) (lf 936856481612562500)) (node (lf 53330676293657) (lf 53332690034775) (lf 1035947775290556506) (lf 53330676293657)) (node (lf 16040452267) (lf 140203773485287) (lf 118759604944904) (lf 16040452267))) (node (node (lf 581639) (lf 14161633475) (lf 126452897726488) (lf 7305793446681575456800)) (node (lf 117110136348821) (lf 16040714439) (lf 136355146793066) (lf 117110136348821)) (node (lf 15369281699) (lf 123710025179297) (lf 1144050659424714842) (lf 15369281699)) (node (lf 1466531) (lf 1859763) (lf 118756383457288) (lf 1466531))) (node (node (lf 81000833945388945089052676) (lf 56630687899719) (lf 126452897726550) (lf 118759605223466)) (node (lf 102814874558611) (lf 14564368581) (lf 1035944475950366792) (lf 102814874558611)) (node (lf 11208532105) (lf 15369781412) (lf 122056528871456) (lf 11208532105)) (node (lf 1107989974287270054) (lf 140204310257855) (lf 891789699013197836) (lf 1107989974287270054)))) (node (node (node (lf 548899) (lf 855786745484361882) (lf 3309863) (lf 118757188763668)) (node (lf 1695919) (lf 972891882211819656) (lf 136354475016216) (lf 14497022056)) (node (lf 10805829783) (lf 122610245066955) (lf 9372026963314640552008) (lf 10805829783)) (node (lf 96768634470564) (lf 1071985919098699946) (lf 6125039683181291503624) (lf 96768634470564))) (node (node (lf 10000343173) (lf 106115624272048) (lf 3449251) (lf 891795196571336726)) (node (lf 1543675923) (lf 5436465227) (lf 136353133527116) (lf 972888583474593862)) (node (lf 864779649745649808) (lf 1144037465621479630) (lf 136354475966560) (lf 864779649745649808)) (node (lf 16174686383) (lf 9372026984762097385646) (lf 7674728314962298044424) (lf 16174686383))) (node (node (lf 1630343) (lf 125907571876035) (lf 16644472967) (lf 7674737335355692335136)) (node (lf 954862087049461892) (lf 62128917192781) (lf 8043681238323460374586) (lf 954862087049461892)) (node (lf 15369347237) (lf 15101206689) (lf 136355147186282) (lf 15369347237)) (node (lf 99517816152213) (lf 16712130791) (lf 7305577262904345001996) (lf 99517816152213))) (node (node (lf 7527046280383705464964) (lf 1035937878814244998) (lf 1035951068658057312) (lf 7674737344151785357360)) (node (lf 8043618172539944263818) (lf 972894631594852500) (lf 981894675970048072) (lf 8043618172539944263818)) (node (lf 12416589961) (lf 61029942616103) (lf 130856782774366) (lf 12416589961)) (node (lf 1107989973884518550) (lf 3318163) (lf 828747003763834900) (lf 1107989973884518550)))) (node (node (node (lf 1597573) (lf 12953575599) (lf 3424599) (lf 882806692101259286)) (node (lf 2214731785) (lf 129206375243971) (lf 1116998271173656604) (lf 891817186803892286)) (node (lf 12819095707) (lf 1794253) (lf 1144030867275890764) (lf 12819095707)) (node (lf 3288719399) (lf 69826572574823) (lf 972865489569316872) (lf 3288719399))) (node (node (lf 13221601413) (lf 106115221553312) (lf 3359103) (lf 7305631313796454940698)) (node (lf 14161191059) (lf 14027448523) (lf 131955623886960) (lf 936857581124190278)) (node (lf 1008911880453079184) (lf 1843297) (lf 139654621462654) (lf 1008911880453079184)) (node (lf 12953460881) (lf 16175186096) (lf 8781532959386884407304) (lf 12953460881))) (node (node (lf 221195) (lf 125908377247941) (lf 1035933476472012864) (lf 7674737337554715590692)) (node (lf 18143619768341) (lf 8265082710607389065360) (lf 981901279884951616) (lf 18143619768341)) (node (lf 125905692565637) (lf 15369789635) (lf 9371999958209550696550) (lf 125905692565637)) (node (lf 828761849185206420) (lf 136905775325369) (lf 7305604284502109274124) (lf 828761849185206420))) (node (node (lf 1187979) (lf 44535120453701) (lf 136355146457194) (lf 118760007991358)) (node (lf 18143888236557) (lf 136904298930389) (lf 8265123239698251857992) (lf 18143888236557)) (node (lf 101166882259080) (lf 1071983720075411622) (lf 7231790284410349322248) (lf 101166882259080)) (node (lf 1581241) (lf 3293449) (lf 972865490374623252) (lf 1581241)))) (node (node (node (lf 1597579) (lf 140200551866527) (lf 3318163) (lf 999900282413105174)) (node (lf 11879456909) (lf 8634058123378647646346) (lf 1117015863359963164) (lf 8191246189211708604484)) (node (lf 14966841503) (lf 1843357) (lf 123159530176598) (lf 14966841503)) (node (lf 12819243183) (lf 132507192090799) (lf 7231916385199915925512) (lf 12819243183))) (node (node (lf 1105927) (lf 15235326147) (lf 109960223064088) (lf 891797395594592282)) (node (lf 1220629) (lf 13893198023) (lf 136354073051226) (lf 118761215295568)) (node (lf 11476983971) (lf 193520556703776) (lf 136355146186838) (lf 11476983971)) (node (lf 12550840499) (lf 2023651) (lf 891787499989942280) (lf 12550840499))) (node (node (lf 1269899) (lf 8412634141899923931268) (lf 136352864723016) (lf 7674737338654227218470)) (node (lf 1269787) (lf 8855446076609772716176) (lf 136354744238144) (lf 1269787)) (node (lf 1368227) (lf 15772442787) (lf 1144050660498456682) (lf 1368227)) (node (lf 12819308695) (lf 16711876792) (lf 7305793435686459179020) (lf 12819308695))) (node (node (lf 1695889) (lf 44535120453641) (lf 136352327270424) (lf 936857586492899398)) (node (lf 10805813397) (lf 136354006204616) (lf 9371954905720602493000) (lf 10805813397)) (node (lf 6862972516324592599178) (lf 61030076604459) (lf 8191020976244990836744) (lf 6862972516324592599178)) (node (lf 136902151184565) (lf 3244303) (lf 972885281584218132) (lf 136902151184565))))) (node (node (node (node (lf 286731) (lf 104466155454634) (lf 3293463) (lf 891794097059708948)) (node (lf 1695879) (lf 57729796874249) (lf 139646433148952) (lf 118760813297738)) (node (lf 2080595991) (lf 190221820583962) (lf 8855491107652069310536) (lf 2080595991)) (node (lf 97318390292645) (lf 130857656139946) (lf 7674521149379438624776) (lf 97318390292645))) (node (node (lf 872488965) (lf 106115691389089) (lf 3457387) (lf 7674737329858134196246)) (node (lf 11879587985) (lf 14027432133) (lf 116561655791688) (lf 999917877686157380)) (node (lf 87046200935750735069642768) (lf 69825498701915) (lf 1053962173800071258) (lf 87046200935750735069642768)) (node (lf 16040583343) (lf 9372026984762366017742) (lf 999900281473581064) (lf 16040583343))) (node (node (lf 1122439) (lf 15235375299) (lf 16644104216) (lf 7674728328156437577760)) (node (lf 117110136283269) (lf 16040845519) (lf 136355549446256) (lf 117110136283269)) (node (lf 125905692565667) (lf 123710025113761) (lf 136354744500320) (lf 125905692565667)) (node (lf 1466515) (lf 1728691) (lf 999873891047030792) (lf 1466515))) (node (node (lf 95118293082253) (lf 98531217821735768159698950) (lf 16644104278) (lf 7674737340853250474026)) (node (lf 102815008776339) (lf 14564368533) (lf 1053958874459881544) (lf 102815008776339)) (node (lf 12416589989) (lf 125909249589412) (lf 122059079008326) (lf 12416589989)) (node (lf 1107989974287270038) (lf 140204243271902) (lf 828744804740546580) (lf 1107989974287270038)))) (node (node (node (lf 1106053) (lf 1564735) (lf 3244331) (lf 999880488116797460)) (node (lf 7600842271574581133446) (lf 972891882211803272) (lf 1144037459110920216) (lf 130856380727406)) (node (lf 12819112095) (lf 122610245001371) (lf 981901280690257996) (lf 12819112095)) (node (lf 96768634470540) (lf 1957999) (lf 828750301493461000) (lf 96768634470540))) (node (node (lf 11074084997) (lf 106115624272032) (lf 3187075) (lf 936831192845123606)) (node (lf 1812127763) (lf 6376005711) (lf 119860995981402) (lf 909835983359918150)) (node (lf 1008894837821505680) (lf 1008928926708908190) (lf 1144037464882528352) (lf 1008894837821505680)) (node (lf 12953460909) (lf 9372022478413690945710) (lf 972885280778911752) (lf 12953460909))) (node (node (lf 9739988966106397196292) (lf 125908377182403) (lf 16644472971) (lf 972886381901168672)) (node (lf 10256524826167014998022) (lf 132505178595529) (lf 136354744188986) (lf 10256524826167014998022)) (node (lf 12148056197) (lf 123709622460577) (lf 136355549839472) (lf 12148056197)) (node (lf 101716973625493) (lf 2040055) (lf 7305586270103599759372) (lf 101716973625493))) (node (node (lf 7527046286980976582794) (lf 1035941177416278150) (lf 136354475335776) (lf 972886382974910512)) (node (lf 8043618172539877081226) (lf 52232641372183) (lf 1008916274136924232) (lf 8043618172539877081226)) (node (lf 96768164659336) (lf 57731273252903) (lf 5534689829625983565832) (lf 96768164659336)) (node (lf 12953526453) (lf 3178761) (lf 7305604288900155785236) (lf 12953526453)))) (node (node (node (lf 1204359) (lf 12953575583) (lf 3359067) (lf 891813891356016662)) (node (lf 3288473609) (lf 129206509461699) (lf 1117002669220233244) (lf 999917877283504190)) (node (lf 14966579355) (lf 1794205) (lf 136353132757068) (lf 14966579355)) (node (lf 3154468903) (lf 69826438324327) (lf 720650714149552136) (lf 3154468903))) (node (node (lf 11074183301) (lf 13356277955) (lf 3383707) (lf 118759605092378)) (node (lf 10403111059) (lf 14027448519) (lf 16644735156) (lf 999917877820375110)) (node (lf 1008911880453062800) (lf 53332689952801) (lf 136354072313942) (lf 1008911880453062800)) (node (lf 16174817457) (lf 132507124760752) (lf 7674737322161552801800) (lf 16174817457))) (node (node (lf 352267) (lf 125908377182341) (lf 136352327852096) (lf 8191246171619522560036)) (node (lf 13745439023113) (lf 8855378520966094717072) (lf 136353670496320) (lf 13745439023113)) (node (lf 125906229436549) (lf 15369789603) (lf 1117024664419172454) (lf 125906229436549)) (node (lf 99517749035156) (lf 16712122584) (lf 828750301761896460) (lf 99517749035156))) (node (node (lf 1187975) (lf 57729259987013) (lf 136349911056408) (lf 891820490707484740)) (node (lf 15944730714125) (lf 1117015867454554312) (lf 1117012567777820744) (lf 15944730714125)) (node (lf 1400875) (lf 1108012517094375590) (lf 7305577260705321746440) (lf 1400875)) (node (lf 16711688377) (lf 3195149) (lf 720657311219318804) (lf 16711688377)))) (node (node (node (lf 1335443) (lf 17114325167) (lf 3375457) (lf 7305793441184017317910)) (node (lf 14026940557) (lf 8634058124478159274122) (lf 1117021360918183964) (lf 891820485338775620)) (node (lf 35736342732825) (lf 1745101) (lf 128657088397398) (lf 35736342732825)) (node (lf 16040468655) (lf 140203907735783) (lf 882806691161735176) (lf 16040468655))) (node (node (lf 73735) (lf 13624729795) (lf 14228185112) (lf 891813892027105312)) (node (lf 10182728842672787832836) (lf 14966972619) (lf 136354475704416) (lf 122060287049822)) (node (lf 12013887651) (lf 15101321433) (lf 139654620758102) (lf 12013887651)) (node (lf 12148170915) (lf 2023635) (lf 972891877848776712) (lf 12148170915))) (node (node (lf 1400971) (lf 8412670170696942895236) (lf 136353133191244) (lf 972886382303821862)) (node (lf 50031738724379) (lf 14295916739) (lf 1144050657679884352) (lf 50031738724379)) (node (lf 1433767) (lf 8634112179769926238370) (lf 1144050660901109872) (lf 1433767)) (node (lf 12819161239) (lf 69826438225983) (lf 882782499758440460) (lf 12819161239))) (node (node (lf 1302667) (lf 57729259986953) (lf 136353132675096) (lf 118760544862278)) (node (lf 720662262378037388) (lf 136354476007624) (lf 136354744303688) (lf 720662262378037388)) (node (lf 8633859947400709554314) (lf 199018987479114) (lf 666607518621007880) (lf 8633859947400709554314)) (node (lf 16711622837) (lf 3293455) (lf 882786897804951572) (lf 16711622837))))) (node (node (node (node (lf 548875) (lf 104466155454618) (lf 3244315) (lf 972891878654083092)) (node (lf 1433759) (lf 936859236700815496) (lf 1008926169741606936) (lf 114361558171728)) (node (lf 4228112407) (lf 1558297154224209946) (lf 1117021363870974024) (lf 4228112407)) (node (lf 97318390292621) (lf 130857655943338) (lf 972859992011096072) (lf 97318390292621))) (node (node (lf 1409359877) (lf 106115691323553) (lf 3482023) (lf 972886381230080022)) (node (lf 14027071633) (lf 114912724033677) (lf 136352865091656) (lf 118760409989188)) (node (lf 106113677893777) (lf 69825498701911) (lf 136354073313370) (lf 106113677893777)) (node (lf 11879702701) (lf 9372026984762366017710) (lf 101164197412872) (lf 11879702701))) (node (node (lf 1237127) (lf 8338874188302428700867) (lf 136349911965724) (lf 8191237162221244547104)) (node (lf 810733704834072708) (lf 1712209) (lf 139654621200510) (lf 810733704834072708)) (node (lf 125906229436579) (lf 15101272273) (lf 1144050659827368032) (lf 125906229436579)) (node (lf 12550824099) (lf 135255098540210) (lf 1071931485487693832) (lf 12550824099))) (node (node (lf 6346382602072256233604) (lf 927851487757353094) (lf 136354072682586) (lf 891806191687614506)) (node (lf 6862900449933387776138) (lf 119311307415701) (lf 136353670561864) (lf 6862900449933387776138)) (node (lf 11879620745) (lf 15369535652) (lf 122059347443786) (lf 11879620745)) (node (lf 1107986675349635222) (lf 140204243271870) (lf 972859992816402452) (lf 1107986675349635222)))) (node (node (node (lf 1204357) (lf 69823350956091) (lf 3227975) (lf 828750302432985110)) (node (lf 1140957193) (lf 1663051) (lf 16644866072) (lf 7674737351848366751806)) (node (lf 14966595743) (lf 1843419) (lf 1008922878454530124) (lf 14966595743)) (node (lf 95119165653132) (lf 62129856929895) (lf 7231844327605877866504) (lf 95119165653132))) (node (node (lf 10000375941) (lf 106115624206496) (lf 3219847) (lf 118757322981398)) (node (lf 10134659219) (lf 6375989323) (lf 123159530864736) (lf 972891882009526342)) (node (lf 1008911880453079196) (lf 1144037465621479582) (lf 16644866260) (lf 1008911880453079196)) (node (lf 16174686381) (lf 132507191877809) (lf 8191237149027105013768) (lf 16174686381))) (node (node (lf 900799099506311300) (lf 125908377215173) (lf 1053944576715079738) (lf 972888580924456992)) (node (lf 84023517438318590189256710) (lf 132505178546321) (lf 8265042170506912530496) (lf 84023517438318590189256710)) (node (lf 15369412773) (lf 15504023779) (lf 139654621593726) (lf 15369412773)) (node (lf 101167217918116) (lf 2089207) (lf 6272586616372495335436) (lf 101167217918116))) (node (node (lf 7527046286980775231620) (lf 1035941177349128326) (lf 16644866183) (lf 891809490222497840)) (node (lf 1286173) (lf 188022797295686) (lf 136352864321608) (lf 1286173)) (node (lf 101166211170440) (lf 131407143297191) (lf 6124985639985762959368) (lf 101166211170440)) (node (lf 1515701) (lf 3211529) (lf 828750302298767380) (lf 1515701)))) (node (node (node (lf 1597575) (lf 17114341567) (lf 3391835) (lf 936849887629803542)) (node (lf 5435957257) (lf 8043708269824413548682) (lf 1117004868243521564) (lf 7674737355146901635140)) (node (lf 12819095703) (lf 1843413) (lf 136354744336460) (lf 12819095703)) (node (lf 4228243495) (lf 140203907735787) (lf 7231871349203642138632) (lf 4228243495))) (node (node (lf 13221666949) (lf 13624713411) (lf 3408255) (lf 7305793443383040573466)) (node (lf 14161207443) (lf 14966989007) (lf 139652205281406) (lf 118760544206918)) (node (lf 2617548835) (lf 193520556818512) (lf 136354475016278) (lf 2617548835)) (node (lf 16174686353) (lf 132507124760752) (lf 972886380290555912) (lf 16174686353))) (node (node (lf 614411) (lf 8412670172896167502018) (lf 116561655423048) (lf 891802893152731172)) (node (lf 18143619768329) (lf 8855446076609906966672) (lf 981890277923536960) (lf 18143619768329)) (node (lf 1324083581831888902) (lf 15772475619) (lf 1144050660230021222) (lf 1324083581831888902)) (node (lf 101167217803412) (lf 16712122552) (lf 7305631306099873546252) (lf 101167217803412))) (node (node (lf 1302673) (lf 40136939708425) (lf 136350984929304) (lf 936856486981271620)) (node (lf 18143888187405) (lf 123159866671304) (lf 9371927884122838220872) (lf 18143888187405)) (node (lf 58827831877675) (lf 1108016365720617126) (lf 7674512142180183867400) (lf 58827831877675)) (node (lf 2039993) (lf 3244301) (lf 118759605043220) (lf 2039993)))) (node (node (node (lf 1597587) (lf 17114325151) (lf 3408225) (lf 7674728322658879438870)) (node (lf 10805715081) (lf 1679437) (lf 136351522848812) (lf 972891881875308612)) (node (lf 53328528777241) (lf 1745053) (lf 139652204838998) (lf 53328528777241)) (node (lf 11745452199) (lf 140203907735759) (lf 891813890416492552) (lf 11745452199))) (node (node (lf 188423) (lf 14161600707) (lf 9060401176) (lf 118759605141536)) (node (lf 117110136283283) (lf 16040714443) (lf 16644866228) (lf 1071978771601277022)) (node (lf 15235113123) (lf 15101321425) (lf 1117015867520712794) (lf 15235113123)) (node (lf 12148170899) (lf 2023603) (lf 936823496263729160) (lf 12148170899))) (node (node (lf 1663115) (lf 8412670172895966150788) (lf 126458065379430) (lf 891803992664358950)) (node (lf 85231410240267290920763402) (lf 14295916691) (lf 1117004871196311624) (lf 85231410240267290920763402)) (node (lf 1892519) (lf 125909316706469) (lf 87970325725196) (lf 1892519)) (node (lf 16577454247) (lf 210015244632158) (lf 7674737324360576057356) (lf 16577454247))) (node (node (lf 1433739) (lf 57729796874309) (lf 119860995244056) (lf 999907981276201030)) (node (lf 2214846491) (lf 1117015867454554312) (lf 8634112164368642523208) (lf 2214846491)) (node (lf 8633913990596238000266) (lf 199018987479082) (lf 828744803935240200) (lf 8633913990596238000266)) (node (lf 16711688377) (lf 3195157) (lf 7674737328758622568468) (lf 16711688377))))))
set_option maxRecDepth 524288 in
private def p11663 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb4c18e82f486b70ccc385825304e2012c022835b05fa16da1b4c38d009601241b483730886048c37c84528b8f09d42d545b38b8e09d42d9435b84a60d6a395c34f06c50d6e138835b0e53021403a82d3063a1c9e00a800d0e3b0c84064435b819e01142de8045019e09c4385871d0b5609d42df425384a6033c138808500ea012c391872705060d6c34c83770d5d1c9e138804b0e161adc17282fe8e4709c4385827704fa1c8c17e86a68e4709f412980cf04e21c2c04280750e3a0ddc35d4253819e09c4042807504a609dc13e86090bfa0dde15282d284a7033c138870b010a01d402585ff0c0a0b4c14186010bf209c4237825305fd0dce1bb83bb06e519e60418075026519de33e827d0d1518ce319828304ee1a02319c67504fa19e22ebc67b04ee19da2e9c5d30c6603d42eb45d381ee03c42e940cf8e460a1406782710e16012c17e86b68e4b035c32147238096033c02287218b6e09c438fc70b05f9033e38580ce8e3b0b9c17f40cf808a09e413d80cf0b851c6e02580450b3e09e42d34719809601142be82790ae91c5e0258047008a162413c85828e2b012c022859504f21642389c04b0e2609ec14085f88e27012c022857504e615ca2f7c047008a17ba388c04b008e09ec31380d70c99170602285c08bdf17942f78571008e0114387c0d30afd17be02385e5008a16322f2c5ef01ae03642f245ef8bde0354307461781aa185a320c0d70c811c360fe80ca8e1707dc130463d8e0e097230ac04b008e011430a859f01ae18f221dc4430876098c21f47098092011c0dc81e68e0f012c0248705869e0dd2004c19300111c0608880d085d7004c00b801b00421b1417546fd811201ec09946c7879e0f9a212c245078d1066212841881ff0a2407f828c8bd70f3c10b83e88b931c041284435869e0d8201cc36306c200e437e4251864a0c0a125c24b04a2008a1e4c3c907ad10ae2f785eb01e61722203c29106050d1602f805d0d8d0ce6019806a827b04f409f83c6855f1b0c1918417083e0ce2014c057055e00a2101c09b030e01aa0ccc1130406039a052c0a5021a0232082c0a5021e0232047c2c304d901c60cc8185027205ea016c02d009d0096047802508560d1416980ef0869014e0828053080e00fa02ac07100a91c0e01c802286ff0f441e3420d8406106a0bac37f041a05d41024701883210941c8837c8dff05240e74261879a0f5a12bc2570026098237ec23704b11bee0dd82088df306d41d946f7829e075a11cc3c106c60d8401c823904b1074e0dc81d28deb0d441c146f3883e0cda378c24f06c110460da8232881f0d541a9802287f70e8404643eb879e0fa20acc14f039d01061a88362800b0104208840f07d60fec00281588ddf00cc034442b814e10aa1f9c10f014e0fca206c35707050d6e17282f684830d6c206423f848208fc1e346ed83c20962375c31900d11ba61cf83e48dc306e40e746dd87da0ab401446db86a20d82363c397070d10d614f8050885b0d2c169442b868a04c21fcc19b02360fe2160c2c104dd10a62148124884f08d41374269858608d413440ff856a09ba031c0ad01fe0fdc201806287e30fc401e4401813a0a9c0354265814e04b211dc401007907a618c813083c308ec11c83c681bf029c16940cf84e20bf2066c1e1077e07a2004c041001101360808434807b00f4026405380a6037a021c04304c900fe01f80ce80c700fc066405180a2018a209c42b082500a62168028884b109c212442f80ba1b7216dc05d05b5106e02e86da852f017c14b406f80b201ba035c05900d50a6602f82988537017c14d418180ba06020bdc05d02f505f602e817c85770174363417f80ba05fa134c04b04d1013e022804e80d30164034406780b2019a036c05900d9034602380d081d3016c07440e780b6039a135c04b04d509b6025826c847b08f415d440d86b2008a205c095085d09be025826e880b1b3c1984107820e00021fec1a307590566020815887f302a41f9c2b701190a7602e81990119055e02f829c80e30fc4206402987f201c2004c3fd02b1000e01e80290099000601e80010836102c0ab800900061b82000c03d07e6101400044078806101a372c04702320342218c19d07610c16125814682f30c8c182405580aa05e20c4c0590136062437244178862105a373c16103c510a620483f188520fc2217c041085d1b3601586cc885f009c02643f5885e0fd2372c03100cd0fee1fd8070881f10a42074001809a000406644038852100a21ac03f0052024c06b804d00e210d41f646e383e608ca075c05b01d51b86066804d0803100421683ec87ff10bc1ff43eb87d6102a21bc437084710c421143fd881601c41f583fc886b10b41fc40ed80b603b20fac3cd03ea0f5a1ecc1b903a107fe1e681ff07b1105621a84148dbf007400f835c8dbb04fc0d1817c8db706840bd42db833e05f2168c2d100f60b6a36cc00f003e096236bc2070412017409c81a102f91b562de82790b6d1b4e03b807b06591b4608c832c8d9f01ec044812c84cf012c13346cd808a027c02746cb8376073a170c081010a008a15dc04b0576099a09ac0b305c104be09a8077025d1b260ce83aa865f017c11b86c886570cbc044832a8d930a841598296828f05540a380228d8f04ec0bd4433886a10ca362c2dd05be008a361c3230605) (ReplayFast.packedGroup 6 0x10e0258271010a01d402a804300af10b42bd40438452010a02ac229010601d419081e880a315ec153860480870d2433c40038006012c2b0403d8c4a0a143154003807a0134003828500060014049802700a2010a026c333019d010e02580470c5500f60018043000e0014023804b0c4a02ac06c8093004e00f41f783ff0179000e0218007000a0364049808300ea012c0248047002a003407780f701e2013432d86250bbe18e4080806701ce060c10080570312061c3298665000604dc0ca805480af011c02586250092024432d404d800e012c02382850c56001c142804b0092197c00280ef000e0a1403180f70096178c041801501d2001c0028075001a01a403380990312061c14282810096065c0cc82a30206195c333805700990666142828106b5065e02582ad0556040c151830d0d35040e02586ac8133040406c80930123000402580150326065c0ca866903321982031c0f1009618ea026c1950099014608084288087014408080470096040c3148007000a0cfc023804b01b2024c0138271010a01d4169829f0c560a0c30e803d054e0fbc2e683f500850146003800501b2009c1388085010601d4025801500a20b4c14f809106420c4c15280e900c60a0c04c83f70086178a04cc0d90126009c1f840638096011c2ed861d0c6e018c0214091810a01d413882a905a50146003800501b2024c013805107e21022028c333000e001406c8093024a020c07780150096001402885d3061e03a2028c0ef00ea0034375404381ee0244028400b86420b4a003c0450096001c2db4009802e003418b85b8800f01140258007000a011c2c1800901a60d242c84009800e0c5c21e4007808a012c390400584e2021403a804b008a092419a825b04a615dc2eb82d3000a118c2ba400584e2021403a82d9009601240238045056215f42b985970b0216c4303810905da0db42c780050b360ebc1b985b306d211aa002c36d032602640028043000e002c004457d84e2021403a82d3008a09d4231857c8b3b012c022859c8baf096c129804b008a17a42eb85a88bd316242d882730b7d175e2da827f0b7516762ce859e8aef094c12d8335002a00341a38317063603242bb45c7808e01142c082730b09162613c85c68aef0114389857685cf160413a858884a70cd4173834704a5118e172872685cf118c141828105ce012c359442981ae10a401e446385ce096c02584630adf191c34b44638096096c17386750bf2011c30e84630ada035c30386428adb07dc22244638096096c1738675066a17e4023861d002a00341a6864301ae1114179870c86b7012c34e42e784fa09ec13b825b0d460cd4391834d06b609f413b825b05ce035c324435b8492096c13b827d05ce0bb421f42e7808e188a12dc335049209c40428075008e005c00685d706b60964173825b04f609f42f4860905da0b4c1a6843f01ae17d212dc04504e2005c006825905ce096c02480470ada15bc2be82ed06da118c1e8870686b70cd41ad85fb0bae17f413e82a50c1117f602282a50aed17ee2eb804504f609e42be45d7809601142eb85fb0bfe17f42ba45fb866a09c42fd45d7866a0d1c2eb45fb85ce19122ebc2710887021403a8376866b09c400b8015001a0cd418c831b062e096406485d6866b0cd4138808500ea0b4c15284430baf012c02285790c0209dc2fd444384e21ca419ac2490096175c30186070b82110c357864d0e220cd42204607810601d407dc0fb0259180e00a800d06360c5c06445d78096175c300827b0c0d175e02285788b83012c022860d0bad16ae13b827d0d4d110e02580450b6d092613884430c0609242d5860b04f609dc2e086a5067e1a7a306c27d04f61aea305c2490b56012c2bd860304920cfc02586b48b5709242d5804b008a175e36a85c28b83005c00682e90b730c6412c45ab8c06092419f85c0867b16dc2d682750b850926301844304e2012c0228017001a092419e83410b72171413a86210b5d0d6e1738726867b0924221804506b616ac2e2833d0c0516ae1388045002e003413c82750c4216aa1adc249088609c40258045002e00342da835b04fe18842d4435b8492011402585ba8493180c221835b0096011c3058281050609dc12482f30bae1ac431283430c96035c22245d780961832124c27705060a04124804b0bae18361a086b88baf012c0238015001a175c35886250686032c064864b039a03bc04980d702021834329460b8886180c1ad833d0c15191e142869c8c1709c400b800d0c16195413d86210d420d3432346558096005c006869b0c430b9c310460b8c16012c0238015001a024c34c869b0cfe18a41738101019603240e680ef0c1a195234cc27104fa1a6417386a88d331aa4322c017001a188639382588c1b10a4001460b84e2005c00a800d0c160b9c38e82588c17012c023860b04f61a6c30e83430e49182e30586a10c3e0d0c06b86448c170d041a6862101ae191a2cec5a704ea1672302c69905061ada301c35b08a515ee35782850d6d110e0258045088615d42bd85ff0bfb0a14302457b88860d6c02586030c020d04229c70b08d9110e138808500ea110c13d827704fa182c30485fd0c1a0d041bb4443808a15ec13884430e160bf42bc4443808a15e41a087190aed0d6e138808500ea011419980cf04a61c2c1ad85770af2)) (q (ReplayFast.packedGroup 6 0x36c0c4846d0031036e18f8099095d033e190831f019e14cc18f8099096d033e010831f019e06242308018819f0c9418f80990952033c148812d0656159a04cc1bb01b500660dd8019028e08a40be836101320d8a06dc1fd02b10266071830480430c8404c831f0a560c7c04c81890376008406d85330a4e14c42738511064a08da067c4a9095a12c4148810281330c8404c831f0a1e0c7c04c85130a1a0c9419582f70ad1026618f832b05ee026428d852d0a420ca42b44099853e0c7c08481bb0042038c06d8019013203e416480cf02f20a4428e40cf819e05e4073851e81f30a7c27284e908ae0a44192815709c60f2c07c4099863e07d408481bb09a61494270852908fe048c164833b083e1074211843302ea02642914147818205540ea40f981f208e40ea83c706a6051a084c4af095a12c425284b705220b24084409987960c7c04c4189863e12d20bec23b0312071c0e4824a82130c9408482508043090c36b817d0022008412c836484930d3c1bf424582a20d9a114c35506a608a2121c3c306aa05f200cc05b003205f211dc17d015a08220bcc1790646042211bc2910592033e19b80cf060d08be1168165045d08a6114802301c605f2002c19f01c6067c00280e101a108a60e381c9004507ae1488224800b070410c83cf000a07aa112c32302121b0a0bac39502ea0f82103c32709ad07a6148815683130d840c4836683430dd41b882c304cd067e0e08219040d066e0e082190409066619483250a6d0016002820482fb082410381a102f9065e1aa814306c505161aa814506c504ee1ca813b086e0f820cac1070535055e09d8437072a0f7a096c107025a055a0c9c1b50455062e21883b883130f0c36b4187879a02620c1c70b098500c6018806e827f090c212413b872a0df209bc1c10422081a088c1af022104b615982bf076102f615980bc824b08641f541118296062a000c00108b5042620b86f2820f091408340ad827e02b2081c4ad020612c2074c1e5016b044405a80e8820f08dc1b04103896e12cc2e484ae82030e441ca850081cf0c941938518801704d41e3400980160022067c415083902f615f83b48177083c2664025804a1412056c13906c502ae0a58366814b052c1b1409985ee0f5204bc1af077100a61638028812b09f42c440938b561812048c19b0149014e056805280d3042c0684067816a1c02031c1f90ded015e1c0842e80a3067c15d404d858a068c046404385960cda01fc2170d8d00f61e281e680770de42a4402984f60152013c0250a060e3c284402587260e4427f400b800e1b52004c5c3000f18342bd400582760b6a001c3a501160e9a000c0470002000c002800704fa18ba003c047008a161a002c00700060004002827704f609f4004804700160a94311400b808e18b2004c27104fa09ec023808500ea0b4c3164005800e000c0008271010a01d400b800d00120b4c01e80048013000c0238045000e00040678585054a0b9a003c347008e011400180070e2e1612003c0010006011c13d827d0c59001602385c704ee09ec30f40038002002413b827b04fa001c351800b04e2019c00582710e3e001400480d5000209f413b8027000e002c055827106660d043248093004a000a004c00700160014000800901a609c402285e9058e019c01f82750b1d002600582710e3e001c0058001008a17a421f834105da16bc13a85c4800f0024138800b00520004002803b000e03541718017001a0974021870707a60bea021c049008a00fc22f836d0b32019c2c5403f808a16fc03385948077002c138803b06661c7a01dc00501a6002c014800104e2005c006844100760f4c179863d087500ee00280d30889002613880050076034c0268009088100f617182588077002c00082e304f609c400b800d04b2020c03a8319064204b438a4003820202ac00184030812049407b85dc804b024c012823b0007000c354400b8016001406a80068017002c2b6802880170114000800504e2034c2c9803b0b5a09cc2de834b010a020c03a800a8077000413885c10012110a014c005008a001c014803b01aa168a01dc029008e1862014c0050176001c2f78045000209c4023803b0afe09dc13d86130052185a01dc005000e03542ce8045000e001406a80bb0bde09c401d8029810a01d4014403b8e361682012c08500ea0a9c00482d2800f1c2c222400382120bb401f40018096001c0008633004a001c0258001000609c404280750d020a1433d8029869a0dda012c007009619dc000c003000e012c02180010cda00040348003000a001c012804b04e2021403a805100ad009601e8271009615ec2f0809101aa0254042808300ea012c024803b0cba018c3558193081608941f683ef07ea009401486b48123005c00682a1065e0c4412c4029821200a201ec04b008e189a000c271000a001c00180670086012c024803d01aa10e404882250cf20d0c04b82850cb619ac3588193012a0424000409781aa012c024803b0cbe1acc33786b90326025c20581090db9024601e804b0092024432f86b30cde1a4c0c98097020d02460258049050a196c335868f03260254083403d8096011c01e40698006001c02582710c0a0154033c085010601d41a6800b801604b2031c0950096012402386270cba1a440c9810680ab15bc14082830d65) (ReplayFast.packedGroup 6 0x4ae025804505160a24152817c81fb012402280f902e101e603c80f983de0382077c14f008103b60a7816e80f301e4130844480f301e4130844a810b0c6c17c407984c21184076808300ea011c0228085026604ac17880c300f10216076826101f202140418049008e011406b861505e2114c091860f08ca0bb407780cd0e120f8c19840ed84c2000206cc24f0db500a601485bf01b21aca014c02903f616ea002c31501fa001407641a380fa080411040f383461b1a02ec26301e5013602e804c84e30c9419184f080f70f9c03d83e8849709cc138415382a605141254279829606bc1b383b9013a06420a9c361081e054c1b3427780761a2a11bc2230a8507ee13c8236813b02740fd427589d613dc19384f2807b0ef401e41c1851a109c145410f821e1012074c3cf033e070410c80e884e709cc2aa83950ab109ce1c883930aa109c62ab855d071e156a137c3a3081903d61e781e301ea079a136c21704b508160d98232803b08fc133401180220074064413180e601f409841a587fa069410242458446151a01dc4fd007615320eac39707cd06ae0d581d4814f029c0cb840f0496091212ec149037d096e0dc813b03da1b9c1154259803e004c06340d781ae18fa129c00307560afc1c44251858609ba126c04501420232124c1e10e0508e604680930dd20adc1da4035839e0f6401a80c881e303c421540bb8176136a11bc27b04e616c2114c1b502e503760af817080b707bc1ec405982ee017c02c805d00b601842ec85cf0522037422740e78522039c181420f835e0eca106c20d021211c4106815983de06e40ac420d8e1611320c6c05900ba063202ac27d00a903ce2e980f2840f017c02e838884070f24238420180ba016c37d41fd813e00b20fdc2a70ddd07561d083b2838f0b3c1dc40f783f2064a07ac21f01a102de185832c80df078c0f38117016e0342017c02f00dd01ee162807a81e303dc07a80f0837f07bc37040f781ee03c20d1c00307520b141f4419d834606020cac2b504d903ce2e585f101e617b2078c5d501e2174207ac0f50c61035e2d180d70c3104f609e841a831307ec1ed417b81860f620a8c14f0275051e0f683d8827707b4370410b86a20e12082c397076503e6385845481df186c32085a481c31c2c22540d984ee1a8a06ac311065902f6127843480d302bc03440b38056013a053c361032e092a049c39f07f501ee0ce810480f317dc2d180d50c31006600c814f06c60f0c0ea80c30642051a00cc321003100ce049833c803300640a581af06ce0d8c0c883c3077600cc18f86ec80ef0d4c126836080a70d9c1b1835304b100e612a8244806f0f0c1dd81e480330c7c18d8039046e006421a807b00320d841dd83c306ce00e40da81ab02c205940e34019863608e401c8315003202f4081807b00e601d4395834f0492057c0538151046a070a00cc03900a60c540db81ab006e054406c835f028601e40b3816102ca09640ca823500320ebc03b80a787a20dd203bc259046a04ec1d682f501120024344822109d203e4339401984b208d41d88373003207c411082f50d1a19640fe868b0d0a198c1b5837b0aa500de0db8339035600e402983150db21cac1b183c307760d44376803700ee06241d64077876208a437e82d280a706d408181270dc500e618f831b000a0d441b1815106c200e41c48053040e080c1dc4053863600141a880390dea0e641b0836302a2050c18d8005071206fc12c8235002e1b6418a82ff02f60cac0298103077201dc05380a301a203f4069820d01661374242848d09120c8c10740b385fe02cc10784d480a7059410080ef036e059c14e80e101fa043c08586190cfa1a242fb85a30c6a03541768052837f06d40818127042208ba0c4c0890dfa06220bdc037019504ee0f883b1058a0eb203cc071030201e404581a305a60eda09cc5e50b1a1c3c2b84107852204ea06cc1bf020e036409c817a828f051c1a983628487016c02e8208828f0d8c1b383c3028e096211bc237008102f605e8040803301dc00c407b820601ec1d940bd837e02f406c423b8376074205ec399017a1bd211bc351007206fa0bac53502ea14ea114c321062a0d8c1b383b107660d4c36c80a905a609640448037031105ee045817a81a7034c2f9857901ae179a083c351070a0e241cc80d9820e0a5a069c0d30b0e036430840d381a603542c94223833214d4193853e834b06941d641bf86a21bd41c48139037d083e3288695044619c20fec6730d120f743464103877207f41d940f981f2083c08140b783ce02dc1e341c584f20a142cf41bf87120e6c0bd41bd837a06fc01141c383860712103c033080101ee03c807b075907f615c82d2838b071401141f1856e0b4a07cc0f9099d071e0f181e7022e0882056c0ad0301040e2658329099102ce08184870652120a058c0b101660f1a0c4c0ed01f90196032818c82fb003400b80450096097c1444179846a09aa0bac2910a29055e0fc841082ab04b40e74005863e0012096c141029a008a002c70b000a14ba084c3cd03e20f5a081c325064e120207cc325040d039e20c837c81b707f41e440cf8772059c1434099847e09ba002c3150009006604482d2800b001400c402183de074200cc0190e160c7c2984019819e008404c818908ce006204cc31f013212b2067c0cf0042))) (q (q (ReplayFast.packedGroup 6 0xf3c001800b025e00840e9814f00aa058c1e4848f0272077436383e901e60e7c368400b862e056401081ef03720f3c02a815b00b6004c005402183720082027c0ef0a5d00860f7802101de0f242974021804207bc05f80c501de080c027406988f611dc23e84750196122a01dc12f0075019e28b85410a72152c04d85448077128424984d10076029a02fc0eb022604541f44055879e03d436f806e80170d740054045879e0e5c1a281d507ca0ec40228104806f01f403f820701a200da028c3cf043a05740f1404f879e00341e3806f02b6005a025c123023a126a014c0290076048c24d403d8a96145c2a4854f020e150201dc47b0052124a01ac50709be0a4427a4015802a11d2016c23f05c20262014c11f023a1362013c3c1040e005a00ac48b024211ea001c015000604ec0fa8005829e14ba001c317028e000c0fc8005036a10440c98215038e03ea002c005018607d40fc831505f20cac013400583ea04ec0a7852f000a08440144005863a0012014c13b03f208ac11781610265001605f82e50276052400283bb03fe07e40aa81410052084c20d8311032a094c195801f04961afa014c1ff005100160fc81550276072c0018005042a03440f38163005a01cc04082d7038100b60a08003009602340944029877600a4066816100a20574118819504a60c44087801f049615aa014c06904590016002806903c9009e344801f8446091411b8009864614f2003c269001100160f181610461000e00181f9000a02c40eb400383f2001400180c10d9a0814027400583ea001400181f902f60bea002c189000a000c0a88006800b00141908002800b000c18d8003063e001416884e7003705a400d827f0502170a00dc5bd05061aea003c31f0642095a002c00306360c840ab81b5024e040a001c1f9006a000c01681b3013e08ca001c03500060c740ab81b5062e001a001c003006a0ba40a340038276000c01a814d0282007c0b88027028e06e400d80bf00be003400283c703be08aa00dc1710db600ec00d8073010209ac18e82d50052116201dc147017e0014035800d048e06441c1402781ba007e0018027006a05040a6805f00d60a5436d823d052606cc16a8029012605840d48155003e00ec0388116804f05840a0814d000600d40a380af017e00ec038802700d204b406840278372079c01e83bb040e009c123806a807704dc10880670199009e11e81a6804b08f404786f4800700d418b813b006a000c18e8157036a001e36780df0771000e01a8027004a07d40a781a3007601542e1800302f2001a013c0dd02c202ba012c1f505f9000e04980030d82009c012405586220324049805506561af2035c06b031d00d60fc803501c2073c0eb83bf078600ac0be40e1806a07e4058c16703fa08ca01ac1bd006a055c07b810d01c20ee201ac1bd03f205cc0fa8035029e07e40808276806b00d41ab80b0837b04ec0b0814f036a07e40fa80af05f609da0d3c08f071506561298384822f045c364825306b20b8208bc385070e017c0064035822e00d40ca815703f21b340eb4195806a045c0fc822882d31a9c34f82850b5900d608b803502d207f4208403583f2045c07b81b5029e05340b88147006a03740ef86df02f906461b7808e820307d417d40e186960992058c1ed0161032635385c300660a040ca86ba8027007c00980c8815f06e41e881e3042a06e41e880ae80ab038413a827109f5009e013810080530154014402d805a013c06281d682ef05dc0c841a3863a0b420c8c5a70d0e09ec340418f81fa074208bc1f9002a07d417d8155022d02c60a3803507a202c20aac1b907a2096c10a815f015d0406080850a822f092c08b4025804a142208cc1550191045e001868c806b06e401a40e58322063c0d3818080ff01fc0d1400583f20f1416f82dd000902e61e083c3077602e408c811707d102560e4821b01ca082a02ac055012a16a413f85b482ef07142d0827d0cf50186148817700c217620d6c24f06cd011e1dc80470461068612882c107c905f605880c882df0d3c3828235034105b60b981d902d9027604e83b682ab1b7c0584153856e0ec2099c069019902be05781e6825b08541164041859a0b3c020412b843a0102057c1b903b6034405781d081fb031407e401d856a007201fc5eb058a00fa094c23f051103f605f802281f3057c1e881b903de078c0f3811701a202bc1ec40ed815e079a025c04b0275038613a8325065213b2065c121014f01842af409b85220aba049c093079213f2049c1f709f901b6061805a809b026c03640018002013203dc00100f502460008152811b00041244085800208e2041c001081d01e6000809280eb0004053406b800206f2031c0010385012e000812c80930004048404780020fca022c00107f10106000808c80470004011401780021b1200ac3cf04d900360008240800b0554000c70b008e012c00680f9002e0004190825e800301e400680f9002a000406581f9009201140764001809603e403c804701fa06b40418075002e0054006800100c60594042806b04be0c6c0208004810b0c840234063800217bc222400181f2000403c80470252038403182f90255012e000804b008a0a2407c8085008d03e618f804781fa01e40248047002a003409980c701f211142f78227019904ce03c815108dd) (ReplayFast.packedGroup 5 0x2f412781ad0342033c1d783e707ca046c06a400586220c7c009831d00b20f3c01a800507620e741c6800d0e16008417e8007014202ca009c311063a01641e78035000a0ec4385800d00ee099c00f8015041a0e34010800d063a01dc1e7803505320164002804d0762062c036817700be059c01f824d06ce0d5402b80950025007e02c83cf006a007c014401580b20f3c01a801f002a00a60148048802b003400f831d0e16005201ac39f02a61ba200ac07700b20bf4011831100d605940db816b05360d9c19c801b008e0c7c0698015016a00d432740278106025403c4021804e00da00fc05900420c4400f400d80b20032000c05900de000202ac111035602b2023c003008d00c60a1814b02fe073401882590536060c25584910976128c030849e804f137c27a8507004e13e201ac05502ea017401a406f833e0c24092406d81e2015424a849709360b243414029863e04c200ac029002901ae135817905d50126024807a80030f3c0cf82190336049408a800107cd01a600184c480cf065c0a580ab022206bc072819d013900460c283b300220ee202dc70b0979007e03e801e80b31c2c0274055893a1264148849680a3000c253404f862e012e00184b4808f1c2c23c403f8772059c1b1401b80061302003c007003500f6001818280770c04195402183e6008201bc70b09dd00ce385802f800612fa00ec01b003a00ca016c6d303e100ae12c80c700c603b2013c32301cd00361e7839703aa00341f286f5043e086409e82bd016d008e1e8843502be05ba010c1ab036a085c02385ea803f00fc19685ea80031b4c000401384aa008a008c2b907f900361cb810a8017087c095400581520b4a001c0f9021206fc0a7852f063a000c0ac870b0a5d000e03681ef0e160014365814f0a5e0c44385800503de1b2c0a7852f03de00140dd86ff0d96000c11d8031062e0b94097801101d20cac00f8026800b1c2c00583110009002e385800a800b00140df400b801a002c00181bf029e004c01e400d83de098402781ef001609740dc805b018a02fc0018037001a00841e6802f062e007c195812f002200ec0258562804f00ec0258650804301bc1e3815b004d004e05d854e8017036c02d8021001606e41e7831104ba00bc001830f025e07bc00882f902b2015408c800f005601ac0ee80d6802304bc034400b83de0f2402883cf004206e40058011002604d41e3815906b9002e010825d00b2014400183cf03de06e400580bf018a03d40ad802d01fa005c09f81e1048e0d4c033406b879e079437283e880cf123c26d804b00cd0166239844708a2112422e805908d101460f781b900a2)) (q (ReplayFast.packedGroup 4 0x6c02580d9004a00142b2400d8002131a005c02f009602f40114009863a012a000c00b0006012c004800d001e000420f8417005e12e4191840701b200f2000c00f00160004004800309720c8c021400f8026012a006c04b0016000c00080090972004c16581eb0646089401e8043051e10841378413003600141774001800201a2005c003009e016a004c0030955001e0cc80090a8d0016131801080031c2c017800b000a06340008045000a00341f5821f035602b400583cf001e001a005c045079e000c019870b000a003401a81b107d61134005401386221c2c00184ba80231c2c028400f80ca0212003c00700cd00360038145001a021c007400d801a001c0a280590662022c007c1810221003602a8007814a0f0c121800100b209e418f8007001e02440c38018800f00040038279063e0c841a7808901160f0c121808301c6082400880530082025a003c34f00020f0c0d2820e800b1c2c025820d079e0014003831d001a0ecc18886f100ae071c385831f00f202f403b86f1035a093c001803900ea009c02f80b905ca00c407f81630055001e188800507720c7402c810301460f3c01683e902da016400283b9063a040c051807307660e341e780770e16003401c8197002e018c1e3835f00420bf400e4005879e016403b8035000a) (ReplayFast.packedGroup 1 0x38580030096004c25c800900160034255800100b2001c01d801b000a07a401e4005805e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11663 : (runProg 5 (evenMask 217) (s11663,get4 s11663 0) p11663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s11663 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1447,Z3422,(R Z7154 u44 44)⟩,⟨(R u71 Z326 71),Z1831,(R (R Z4868 u76 76) u107 107),(R (R Z7752 u28 28) u116 116)⟩,⟨(R u7 Z710 7),Z2295,Z5699,(R u7 Z710 7)⟩,⟨Z1075,Z2758,Z6756,Z1075⟩⟩,⟨⟨(R u65 Z33 65),Z1603,Z3760,Z7269⟩,⟨(R u71 Z366 71),Z1951,(R Z5245 u60 60),Z7809⟩,⟨Z774,(R u126 (R u110 Z2394 110) 126),(R Z5761 u42 42),Z774⟩,⟨(R u71 Z1169 71),Z2860,(R Z6843 u28 28),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u65 Z1701 65),(R Z4022 u76 76),(R Z7450 u28 28)⟩,⟨Z483,(R u71 Z2021 71),(R (R Z5410 u26 26) u60 60),(R (R Z7851 u44 44) u116 116)⟩,⟨(R u84 Z892 84),Z2485,(R (R Z5826 u50 50) u60 60),(R u84 Z892 84)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u121 Z2961 121),(R Z6878 u44 44),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z267,Z1764,(R (R Z4582 u42 42) u60 60),Z7636⟩,⟨Z628,(R Z2131 u107 107),(R Z5664 u42 42),Z628⟩,⟨(R u84 Z997 84),(R (R (R Z2607 u116 116) u118 118) u122 122),(R u58 Z6321 58),(R u84 Z997 84)⟩,⟨(R u91 Z1388 91),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z7018 u44 44),(R u91 Z1388 91)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R Z1498 u94 94) u125 125),Z3471,(R Z7165 u116 116)⟩,⟨(R u71 Z331 71),(R Z1868 u116 116),(R Z4882 u76 76),(R (R Z7763 u28 28) u44 44)⟩,⟨(R u7 Z723 7),(R u110 Z2325 110),Z5704,(R u7 Z723 7)⟩,⟨Z1114,(R (R Z2770 u118 118) u125 125),(R Z6762 u116 116),Z1114⟩⟩,⟨⟨(R u1 Z38 1),Z1649,Z3854,Z7275⟩,⟨(R u71 Z370 71),(R u110 Z1965 110),(R (R Z5363 u26 26) u42 42),(R Z7815 u116 116)⟩,⟨Z800,Z2413,(R Z5767 u42 42),Z800⟩,⟨(R u84 Z1213 84),Z2874,Z6856,(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1712,(R Z4248 u60 60),(R Z7466 u116 116)⟩,⟨(R Z488 u76 76),Z2041,(R Z5523 u107 107),(R Z488 u76 76)⟩,⟨(R u84 Z901 84),(R u110 Z2493 110),(R (R Z5855 u50 50) u60 60),(R u84 Z901 84)⟩,⟨(R u121 Z1280 121),(R u121 Z3045 121),(R Z6891 u28 28),(R u121 Z1280 121)⟩⟩,⟨⟨Z295,Z1814,(R Z4644 u60 60),Z7698⟩,⟨Z647,(R u110 Z2180 110),(R Z5671 u42 42),Z647⟩,⟨(R u84 Z1010 84),Z2619,(R u58 (R Z6689 u44 44) 58),(R u84 Z1010 84)⟩,⟨(R u91 Z1392 91),(R (R Z3260 u125 125) u128 128),(R Z7051 u116 116),(R u91 Z1392 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1580 91),Z3649,(R Z7198 u44 44)⟩,⟨(R u7 Z336 7),Z1879,(R (R Z4950 u26 26) u60 60),(R Z7778 u44 44)⟩,⟨(R u71 Z742 71),(R u126 (R u110 Z2380 110) 126),(R (R Z5715 u42 42) u60 60),(R u71 Z742 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z2827,Z6786,(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1657 u128 128),Z3875,(R Z7297 u28 28)⟩,⟨(R u65 Z421 65),(R u7 Z1995 7),(R (R Z5378 u26 26) u42 42),Z7824⟩,⟨Z808,(R Z2452 u107 107),(R (R Z5784 u42 42) u60 60),Z808⟩,⟨Z1224,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z6861 u116 116),Z1224⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1754,(R Z4416 u60 60),(R Z7483 u44 44)⟩,⟨(R (R Z541 u76 76) u107 107),Z2077,(R Z5606 u60 60),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z906 84),(R u121 Z2538 121),(R Z5864 u60 60),(R u84 Z906 84)⟩,⟨(R (R Z1337 u94 94) u122 122),(R u121 (R u91 Z3059 91) 121),(R Z6922 u28 28),(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z1818,(R (R Z4688 u50 50) u60 60),(R Z7727 u44 44)⟩,⟨Z653,Z2279,(R Z5679 u107 107),Z653⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z2661 u116 116),(R Z6738 u28 28),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u91 Z1424 91),Z3353,Z7075,(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u91 Z1592 91),Z3738,(R (R Z7253 u28 28) u44 44)⟩,⟨(R u7 Z342 7),Z1920,(R Z5034 u60 60),(R Z7799 u44 44)⟩,⟨(R u71 Z749 71),(R u126 (R u110 Z2388 110) 126),(R (R Z5753 u42 42) u107 107),(R u71 Z749 71)⟩,⟨(R u71 Z1158 71),Z2854,Z6813,(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z71 65),(R u65 Z1694 65),(R Z3895 u76 76),Z7378⟩,⟨Z436,(R u71 Z2013 71),(R (R (R Z5388 u26 26) u60 60) u107 107),(R Z7830 u116 116)⟩,⟨(R u65 Z843 65),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u65 Z843 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z2930 u116 116) u118 118) u128 128),Z6866,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1760,(R Z4492 u50 50),(R (R Z7593 u28 28) u44 44)⟩,⟨Z557,Z2081,(R Z5636 u60 60),Z557⟩,⟨(R Z940 u20 20),(R u121 Z2550 121),(R Z5869 u60 60),(R Z940 u20 20)⟩,⟨(R u91 Z1372 91),(R (R Z3120 u122 122) u128 128),Z6976,(R u91 Z1372 91)⟩⟩,⟨⟨(R u71 Z321 71),Z1824,(R (R (R Z4797 u26 26) u60 60) u76 76),(R (R Z7746 u28 28) u116 116)⟩,⟨(R u110 Z685 110),(R (R Z2291 u76 76) u107 107),(R Z5691 u60 60),(R u110 Z685 110)⟩,⟨Z1044,Z2672,(R Z6744 u44 44),Z1044⟩,⟨(R u84 Z1431 84),Z3382,Z7145,(R u84 Z1431 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1487,Z3425,Z7155⟩,⟨(R u71 Z327 71),Z1834,(R (R Z4869 u76 76) u107 107),(R Z7754 u28 28)⟩,⟨(R u7 Z714 7),(R (R (R Z2316 u41 41) u46 46) u61 61),Z5701,(R u7 Z714 7)⟩,⟨Z1076,(R (R Z2766 u118 118) u125 125),Z6757,Z1076⟩⟩,⟨⟨(R u65 Z34 65),Z1614,Z3803,(R Z7270 u116 116)⟩,⟨(R u71 Z367 71),Z1957,(R (R Z5338 u26 26) u60 60),(R Z7810 u116 116)⟩,⟨Z777,Z2402,(R Z5763 u42 42),Z777⟩,⟨(R u71 Z1171 71),Z2862,(R (R Z6844 u28 28) u44 44),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u65 Z1703 65),(R Z4030 u76 76),Z7461⟩,⟨Z485,(R u71 Z2022 71),(R (R Z5413 u26 26) u60 60),Z485⟩,⟨(R u84 Z894 84),Z2487,(R Z5837 u60 60),(R u84 Z894 84)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u121 Z2962 121),(R (R Z6879 u44 44) u116 116),(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨Z269,Z1773,(R Z4602 u107 107),(R (R Z7648 u28 28) u44 44)⟩,⟨Z631,(R u110 Z2173 110),(R Z5667 u42 42),Z631⟩,⟨(R u84 Z999 84),(R (R (R Z2608 u116 116) u118 118) u122 122),(R u58 Z6337 58),(R u84 Z999 84)⟩,⟨(R u91 Z1389 91),Z3256,(R Z7020 u116 116),(R u91 Z1389 91)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R Z1499 u125 125),Z3505,(R (R Z7168 u44 44) u116 116)⟩,⟨(R u71 Z332 71),(R Z1869 u116 116),(R (R Z4887 u60 60) u76 76),(R (R (R Z7764 u28 28) u44 44) u116 116)⟩,⟨(R u71 Z736 71),Z2332,Z5706,(R u71 Z736 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z2771 u125 125),Z6780,(R (R Z1124 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1654 u94 94) u128 128),Z3861,(R Z7276 u116 116)⟩,⟨(R u1 Z389 1),(R u7 Z1981 7),(R (R Z5371 u26 26) u60 60),(R Z7819 u44 44)⟩,⟨(R Z805 u76 76),(R Z2448 u107 107),(R (R Z5772 u42 42) u60 60),(R Z805 u76 76)⟩,⟨(R u84 Z1215 84),Z2876,Z6858,(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1741,(R (R Z4306 u26 26) u60 60),Z7469⟩,⟨(R Z490 u76 76),Z2044,Z5524,(R Z490 u76 76)⟩,⟨(R u84 Z903 84),(R u110 Z2495 110),(R (R Z5858 u50 50) u60 60),(R u84 Z903 84)⟩,⟨Z1322,(R u121 Z3046 121),Z6894,Z1322⟩⟩,⟨⟨Z296,(R Z1815 u107 107),Z4654,Z7713⟩,⟨Z649,(R Z2186 u122 122),(R Z5672 u107 107),Z649⟩,⟨(R u84 Z1013 84),Z2620,(R u58 Z6705 58),(R u84 Z1013 84)⟩,⟨(R u91 Z1393 91),Z3326,(R Z7058 u28 28),(R u91 Z1393 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1584 91),Z3719,(R Z7249 u28 28)⟩,⟨(R u7 Z339 7),Z1903,(R Z4989 u60 60),(R Z7780 u116 116)⟩,⟨(R u71 Z745 71),(R u126 (R u110 Z2382 110) 126),(R Z5716 u42 42),(R u71 Z745 71)⟩,⟨(R u7 Z1135 7),Z2830,(R Z6789 u44 44),(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1658 u94 94) u128 128),Z3880,Z7300⟩,⟨(R u65 Z422 65),(R u71 Z2007 71),(R (R Z5379 u26 26) u42 42),(R Z7825 u116 116)⟩,⟨(R Z809 u76 76),Z2454,(R (R Z5788 u42 42) u60 60),(R Z809 u76 76)⟩,⟨(R u84 Z1225 84),(R (R (R Z2926 u116 116) u118 118) u128 128),Z6862,(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1755,Z4450,Z7547⟩,⟨Z547,Z2078,(R Z5609 u42 42),Z547⟩,⟨Z909,(R u121 Z2541 121),Z5865,Z909⟩,⟨(R Z1338 u122 122),Z3107,Z6925,(R Z1338 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z1819,(R Z4716 u60 60),(R (R Z7737 u28 28) u44 44)⟩,⟨Z654,Z2280,Z5680,Z654⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z2662 u116 116),Z6740,(R (R u84 Z1022 84) u116 116)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z3357,(R Z7078 u44 44),(R u91 (R u84 Z1425 84) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1595,Z3756,(R Z7254 u28 28)⟩,⟨(R u71 Z363 71),Z1922,(R Z5040 u60 60),Z7800⟩,⟨(R u71 Z751 71),(R u126 (R u110 Z2390 110) 126),(R (R Z5754 u42 42) u107 107),(R u71 Z751 71)⟩,⟨(R u71 Z1163 71),Z2855,Z6831,(R u71 Z1163 71)⟩⟩,⟨⟨Z88,(R u65 Z1695 65),(R Z4002 u76 76),(R Z7381 u116 116)⟩,⟨Z440,(R u71 Z2016 71),(R (R Z5395 u26 26) u60 60),(R (R Z7844 u44 44) u116 116)⟩,⟨(R u65 Z849 65),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5812 u60 60) u107 107),(R u65 Z849 65)⟩,⟨(R u121 Z1268 121),(R u121 Z2955 121),(R Z6867 u116 116),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1761,(R Z4506 u60 60),Z7613⟩,⟨Z599,Z2082,(R (R Z5641 u50 50) u60 60),Z599⟩,⟨(R u91 (R u84 Z945 84) 91),(R u121 Z2551 121),(R Z5871 u60 60),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u91 Z1373 91),(R (R (R Z3123 u116 116) u122 122) u128 128),Z7009,(R u91 Z1373 91)⟩⟩,⟨⟨(R u71 Z322 71),Z1825,(R (R Z4836 u60 60) u76 76),(R Z7749 u28 28)⟩,⟨(R u110 Z691 110),(R (R Z2292 u76 76) u107 107),Z5692,(R u110 Z691 110)⟩,⟨Z1070,Z2735,Z6745,Z1070⟩,⟨Z1433,Z3385,(R Z7148 u44 44),Z1433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z1495 u94 94) u125 125),Z3428,(R Z7156 u116 116)⟩,⟨(R u71 Z329 71),Z1837,(R (R Z4875 u76 76) u107 107),(R (R Z7755 u28 28) u44 44)⟩,⟨(R u7 Z716 7),(R (R (R Z2318 u41 41) u46 46) u61 61),Z5702,(R u7 Z716 7)⟩,⟨Z1103,(R (R Z2767 u118 118) u125 125),Z6759,Z1103⟩⟩,⟨⟨(R u1 Z36 1),Z1638,Z3806,Z7273⟩,⟨(R u71 Z368 71),(R u110 Z1961 110),(R (R Z5353 u26 26) u42 42),(R Z7812 u44 44)⟩,⟨Z780,Z2404,(R Z5764 u42 42),Z780⟩,⟨(R u71 Z1175 71),Z2872,(R Z6845 u28 28),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u65 Z1704 65),(R (R Z4042 u60 60) u76 76),Z7463⟩,⟨Z486,(R u71 Z2023 71),(R (R Z5415 u26 26) u60 60),Z486⟩,⟨Z897,Z2489,(R (R Z5841 u50 50) u60 60),Z897⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u121 Z2963 121),(R Z6881 u116 116),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z287,Z1791,(R (R Z4614 u60 60) u107 107),Z7668⟩,⟨Z637,(R u110 Z2175 110),(R Z5668 u42 42),Z637⟩,⟨(R u84 Z1007 84),(R (R Z2610 u116 116) u122 122),(R u58 Z6641 58),(R u84 Z1007 84)⟩,⟨(R u91 Z1390 91),(R (R Z3258 u125 125) u128 128),(R Z7043 u28 28),(R u91 Z1390 91)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1553,Z3521,(R Z7170 u116 116)⟩,⟨(R u71 Z333 71),(R Z1870 u116 116),(R Z4888 u76 76),(R (R Z7765 u28 28) u44 44)⟩,⟨(R u71 Z739 71),Z2336,(R Z5709 u42 42),(R u71 Z739 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2825,(R Z6783 u28 28),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1655 u94 94) u128 128),Z3866,(R Z7285 u116 116)⟩,⟨(R u1 Z398 1),(R u7 Z1986 7),(R (R Z5374 u26 26) u42 42),(R Z7821 u116 116)⟩,⟨(R Z806 u76 76),(R Z2449 u107 107),(R Z5773 u42 42),(R Z806 u76 76)⟩,⟨(R u84 Z1219 84),Z2877,(R Z6859 u44 44),(R u84 Z1219 84)⟩⟩,⟨⟨(R Z162 u20 20),Z1746,(R (R Z4308 u26 26) u60 60),(R Z7470 u44 44)⟩,⟨(R Z514 u27 27),Z2062,(R (R Z5575 u50 50) u60 60),(R Z514 u27 27)⟩,⟨(R u84 Z904 84),Z2498,(R (R Z5860 u50 50) u60 60),(R u84 Z904 84)⟩,⟨Z1328,(R u121 (R u91 Z3048 91) 121),Z6910,Z1328⟩⟩,⟨⟨Z297,(R Z1816 u107 107),(R Z4666 u60 60),(R Z7714 u44 44)⟩,⟨Z651,Z2207,(R Z5673 u107 107),Z651⟩,⟨(R (R u84 Z1019 84) u116 116),Z2623,Z6731,(R (R u84 Z1019 84) u116 116)⟩,⟨(R u91 Z1421 91),Z3351,Z7061,(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1585 91),Z3733,(R Z7250 u28 28)⟩,⟨(R u7 Z340 7),Z1909,(R Z5000 u60 60),(R Z7791 u44 44)⟩,⟨(R u71 Z746 71),(R u126 (R u110 Z2384 110) 126),(R (R Z5723 u60 60) u107 107),(R u71 Z746 71)⟩,⟨(R u7 Z1141 7),Z2836,(R Z6791 u116 116),(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z69 65),(R u65 Z1689 65),Z3881,(R (R Z7358 u28 28) u44 44)⟩,⟨(R u65 Z424 65),(R u71 Z2010 71),(R (R (R Z5380 u26 26) u42 42) u60 60),(R Z7827 u44 44)⟩,⟨(R Z810 u76 76),Z2463,(R (R Z5794 u60 60) u107 107),(R Z810 u76 76)⟩,⟨(R u84 Z1226 84),(R (R Z2928 u118 118) u128 128),Z6864,(R u84 Z1226 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1758,(R Z4462 u60 60),Z7549⟩,⟨Z548,Z2079,(R (R Z5615 u42 42) u60 60),Z548⟩,⟨Z910,(R u121 Z2542 121),(R Z5866 u60 60),Z910⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6936 u28 28),(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z1821,(R (R Z4749 u60 60) u76 76),(R Z7741 u28 28)⟩,⟨Z657,(R Z2289 u107 107),(R Z5685 u60 60),Z657⟩,⟨Z1023,(R Z2663 u116 116),Z6741,Z1023⟩,⟨(R u91 Z1427 91),Z3373,(R Z7080 u116 116),(R u91 Z1427 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1597 91),Z3758,Z7265⟩,⟨(R u71 Z364 71),Z1923,(R Z5052 u60 60),(R Z7801 u116 116)⟩,⟨Z770,(R u126 (R u110 Z2391 110) 126),(R (R Z5757 u42 42) u107 107),Z770⟩,⟨(R u71 Z1165 71),Z2856,(R Z6840 u28 28),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u65 Z1698 65),(R (R Z4010 u42 42) u76 76),(R Z7446 u28 28)⟩,⟨(R Z462 u42 42),(R u71 Z2018 71),(R (R Z5401 u26 26) u60 60),(R (R Z7849 u44 44) u116 116)⟩,⟨(R u65 Z854 65),(R u110 Z2481 110),(R (R Z5816 u60 60) u107 107),(R u65 Z854 65)⟩,⟨(R u121 Z1270 121),(R u121 Z2956 121),(R Z6874 u44 44),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1762,(R Z4548 u60 60),(R Z7614 u44 44)⟩,⟨Z609,(R u121 Z2117 121),(R Z5652 u60 60),Z609⟩,⟨(R u91 (R u84 Z948 84) 91),Z2556,(R Z5872 u60 60),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u91 Z1384 91),Z3231,(R Z7014 u116 116),(R u91 Z1384 91)⟩⟩,⟨⟨(R u71 Z324 71),Z1828,(R (R Z4857 u60 60) u76 76),(R (R Z7750 u28 28) u44 44)⟩,⟨(R Z699 u94 94),(R (R Z2293 u76 76) u107 107),(R (R Z5696 u50 50) u60 60),(R Z699 u94 94)⟩,⟨Z1072,(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z6746 u116 116),Z1072⟩,⟨(R u84 Z1435 84),Z3388,(R Z7150 u116 116),(R u84 Z1435 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1496 u94 94) u125 125),Z3445,(R Z7163 u44 44)⟩,⟨(R u71 Z330 71),(R Z1867 u116 116),(R Z4876 u76 76),(R (R Z7761 u28 28) u116 116)⟩,⟨(R u7 Z722 7),(R (R Z2319 u46 46) u61 61),(R Z5703 u60 60),(R u7 Z722 7)⟩,⟨Z1105,(R (R Z2769 u118 118) u125 125),(R Z6760 u44 44),Z1105⟩⟩,⟨⟨(R u1 Z37 1),Z1640,Z3830,(R Z7274 u44 44)⟩,⟨(R u71 Z369 71),Z1963,(R (R Z5361 u26 26) u60 60),(R (R Z7813 u44 44) u116 116)⟩,⟨Z798,Z2407,(R (R Z5766 u42 42) u60 60),Z798⟩,⟨(R u84 Z1209 84),Z2873,(R (R Z6846 u28 28) u116 116),(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1706,(R Z4116 u60 60),Z7465⟩,⟨(R Z487 u76 76),Z2030,(R (R Z5417 u26 26) u60 60),(R Z487 u76 76)⟩,⟨Z899,(R u110 Z2491 110),(R Z5852 u60 60),Z899⟩,⟨(R u121 Z1279 121),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6883 u116 116),(R u121 Z1279 121)⟩⟩,⟨⟨Z294,(R Z1813 u107 107),(R Z4642 u60 60),(R Z7671 u116 116)⟩,⟨Z646,Z2177,(R (R Z5670 u42 42) u60 60),Z646⟩,⟨(R u84 Z1008 84),(R (R (R Z2612 u116 116) u118 118) u122 122),(R u58 Z6661 58),(R u84 Z1008 84)⟩,⟨(R u91 Z1391 91),(R (R Z3259 u125 125) u128 128),(R Z7049 u44 44),(R u91 Z1391 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1557,Z3645,(R Z7192 u28 28)⟩,⟨(R u7 Z335 7),Z1871,(R (R (R Z4892 u50 50) u60 60) u76 76),Z7777⟩,⟨(R u71 Z740 71),(R u126 (R u110 Z2377 110) 126),(R Z5710 u42 42),(R u71 Z740 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2826,Z6785,(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1656 u94 94) u128 128),Z3868,(R (R Z7288 u44 44) u116 116)⟩,⟨(R u65 Z415 65),(R u7 Z1992 7),(R (R Z5375 u26 26) u42 42),(R Z7823 u44 44)⟩,⟨(R Z807 u76 76),(R Z2450 u107 107),(R (R (R Z5777 u42 42) u50 50) u60 60),(R Z807 u76 76)⟩,⟨(R u84 Z1221 84),Z2914,Z6860,(R u84 Z1221 84)⟩⟩,⟨⟨(R Z189 u76 76),Z1752,Z4408,(R Z7475 u44 44)⟩,⟨Z515,Z2075,Z5591,Z515⟩,⟨(R u84 Z905 84),(R u121 Z2535 121),(R (R Z5862 u50 50) u60 60),(R u84 Z905 84)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u121 (R u91 Z3057 91) 121),Z6920,(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨Z298,(R Z1817 u107 107),(R (R Z4686 u50 50) u60 60),(R Z7716 u116 116)⟩,⟨Z652,(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R Z5678 u60 60) u107 107),Z652⟩,⟨(R (R u84 Z1020 84) u116 116),Z2658,Z6735,(R (R u84 Z1020 84) u116 116)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z3352,(R Z7072 u28 28),(R u91 (R u84 Z1422 84) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1586 91),Z3735,(R Z7252 u28 28)⟩,⟨(R u7 Z341 7),Z1919,(R Z5010 u60 60),Z7798⟩,⟨(R u71 Z748 71),(R u126 (R u110 Z2386 110) 126),(R (R Z5741 u50 50) u60 60),(R u71 Z748 71)⟩,⟨(R u7 Z1146 7),Z2853,Z6810,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z70 65),(R u65 Z1692 65),Z3882,Z7370⟩,⟨(R u65 Z428 65),(R u71 Z2012 71),(R (R Z5381 u26 26) u42 42),(R (R Z7828 u44 44) u116 116)⟩,⟨(R u1 Z814 1),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5800 u60 60) u107 107),(R u1 Z814 1)⟩,⟨(R u84 Z1227 84),(R (R Z2929 u116 116) u128 128),(R Z6865 u44 44),(R u84 Z1227 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1759,(R Z4474 u42 42),(R Z7550 u116 116)⟩,⟨Z551,Z2080,(R Z5617 u107 107),Z551⟩,⟨(R (R Z938 u20 20) u27 27),(R u121 Z2544 121),(R Z5868 u60 60),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z3119 u116 116) u122 122) u128 128),Z6939,(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z1822,(R (R Z4782 u60 60) u76 76),(R Z7743 u28 28)⟩,⟨Z663,(R (R Z2290 u76 76) u107 107),Z5686,Z663⟩,⟨Z1032,(R Z2664 u116 116),Z6743,Z1032⟩,⟨(R u91 (R u84 Z1429 84) 91),Z3375,(R (R Z7133 u28 28) u44 44),(R u91 (R u84 Z1429 84) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1598 91),Z3759,Z7267⟩,⟨(R u71 Z365 71),Z1924,(R (R Z5206 u26 26) u60 60),(R Z7808 u44 44)⟩,⟨Z771,(R u126 (R u110 Z2393 110) 126),(R (R Z5760 u42 42) u107 107),Z771⟩,⟨(R u71 Z1167 71),Z2859,(R Z6841 u28 28),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u65 Z1700 65),(R (R Z4014 u76 76) u107 107),(R (R Z7449 u28 28) u44 44)⟩,⟨Z476,(R u71 Z2019 71),(R (R (R Z5406 u26 26) u50 50) u60 60),(R Z7850 u44 44)⟩,⟨(R u65 Z856 65),(R u110 Z2482 110),(R Z5821 u60 60),(R u65 Z856 65)⟩,⟨(R u121 Z1271 121),(R u121 Z2957 121),(R Z6876 u116 116),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1763,(R Z4570 u42 42),(R Z7616 u116 116)⟩,⟨Z620,(R u121 Z2119 121),(R Z5661 u60 60),Z620⟩,⟨(R u91 (R u84 Z952 84) 91),Z2596,(R u58 Z6041 58),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u91 Z1385 91),(R (R (R Z3232 u59 59) u61 61) u64 64),Z7017,(R u91 Z1385 91)⟩⟩,⟨⟨(R u71 Z325 71),Z1830,(R (R Z4860 u42 42) u76 76),(R Z7751 u28 28)⟩,⟨(R u7 Z707 7),(R Z2294 u76 76),Z5698,(R u7 Z707 7)⟩,⟨Z1074,(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z6754 u28 28),Z1074⟩,⟨(R u84 Z1438 84),Z3413,Z7153,(R u84 Z1438 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11663 ok11663)
