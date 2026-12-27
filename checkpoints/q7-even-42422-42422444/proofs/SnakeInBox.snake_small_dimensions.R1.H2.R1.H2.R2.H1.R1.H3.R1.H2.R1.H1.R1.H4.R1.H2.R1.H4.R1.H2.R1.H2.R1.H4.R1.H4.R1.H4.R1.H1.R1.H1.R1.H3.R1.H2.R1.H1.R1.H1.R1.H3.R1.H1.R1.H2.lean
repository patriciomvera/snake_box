import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105563317338136) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 9150593986731289870426) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 107762877497376) (lf 16040714443) (lf 16040714443)) (lf 1720444884563640414)) (node (node (lf 1269899) (lf 1671196) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 1103473179177041956) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 127556100358206) (lf 53332287348809) (lf 53332287348809)) (lf 3260711)) (node (node (lf 12013756563) (lf 7822320306140008218676) (lf 12013756563) (lf 12013756563)) (node (lf 12953575607) (lf 134703731114058) (lf 12953575607) (lf 12953575607)) (lf 1585320401457315920) (lf 3318163)) (node (node (lf 2214846491) (lf 13691846728) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874311) (lf 130851279847436) (lf 57729796874311) (lf 57729796874311)) (lf 909393) (lf 112163071459339))) (node (node (node (lf 1597579) (lf 8043735262827291246616) (lf 1597579) (lf 1597579)) (node (lf 15637815461) (lf 16644030584) (lf 15637815461) (lf 15637815461)) (node (lf 941365585509941392) (lf 999887084515426336) (lf 941365585509941392) (lf 941365585509941392)) (lf 3514795)) (node (node (lf 139271) (lf 1117015860944044060) (lf 139271) (lf 139271)) (node (lf 1499315) (lf 1103492970520854566) (lf 1499315) (lf 1499315)) (node (lf 103971162662587912732344344) (lf 127556905664586) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3359031)) (node (node (lf 84023517546408279848181766) (lf 8265123228703135580212) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115557105825) (lf 8559982879317617229832) (lf 106115557105825) (lf 106115557105825)) (lf 6913024067) (lf 3473785)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (node (lf 128107132035269) (lf 91264163037204) (lf 128107132035269) (lf 128107132035269)) (lf 2007267) (lf 14362435670))) (node (node (node (lf 9463472261) (lf 9150593950447406153752) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 134699301928968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 114360350015526) (lf 14430134419) (lf 14430134419)) (lf 3244303)) (node (node (lf 1433759) (lf 12886310976) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 134701986283568) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867162) (lf 104459510792254) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227975)) (node (node (lf 18143619768329) (lf 116560447045686) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 882780299661443080) (lf 1613893) (lf 1613893)) (lf 131407277777063) (lf 10201686040)) (node (node (lf 123705863905425) (lf 16644669560) (lf 123705863905425) (lf 123705863905425)) (node (lf 129206375243971) (lf 122052099637268) (lf 129206375243971) (lf 129206375243971)) (lf 8121147479) (lf 900803493189877784))) (node (node (node (lf 79791760533807327459983364) (lf 12080021532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 16442900502) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 127554758180906) (lf 52232775721031) (lf 52232775721031)) (lf 3277083)) (node (node (lf 10805715085) (lf 14362706006) (lf 10805715085) (lf 10805715085)) (node (lf 104466222497946) (lf 134702925807678) (lf 104466222497946) (lf 104466222497946)) (node (lf 123710025195735) (lf 114355115524166) (lf 123710025195735) (lf 123710025195735)) (lf 3424597)) (node (node (lf 1269787) (lf 7896161332227578953792) (lf 1269787) (lf 1269787)) (node (lf 954875284410613892) (lf 84671790792716) (lf 954875284410613892) (lf 954875284410613892)) (lf 129207851638955) (lf 116559775957003)) (node (node (lf 15235063971) (lf 126458065109076) (lf 15235063971) (lf 15235063971)) (node (lf 990906280989720716) (lf 82469278236694) (lf 990906280989720716) (lf 990906280989720716)) (lf 206716307161176) (lf 1035922482496585752)))) (node (node (node (node (lf 155659) (lf 864774699795087384) (lf 155659) (lf 155659)) (node (lf 12282355879) (lf 14630764634) (lf 12282355879) (lf 12282355879)) (node (lf 6510223433) (lf 10738139168) (lf 6510223433) (lf 6510223433)) (lf 17249018049)) (node (node (lf 9887580933094851559428) (lf 14227767324) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702701) (lf 1103489671851704356) (lf 11879702701) (lf 11879702701)) (node (lf 48934106505241) (lf 114362363281476) (lf 48934106505241) (lf 48934106505241)) (lf 3195179)) (node (node (lf 29139004497941) (lf 13691682868) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115691372703) (lf 1103503968455868496) (lf 106115691372703) (lf 106115691372703)) (lf 123710025212065) (lf 3490145)) (node (node (lf 2080595991) (lf 116561655005256) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 10066509844) (lf 57729259986953) (lf 57729259986953)) (lf 7449747505) (lf 12886040640))) (node (node (node (lf 7158066364012550996100) (lf 9150539907251877609496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555161342116) (lf 1103458883646619656) (lf 127555161342116) (lf 127555161342116)) (node (lf 1728595) (lf 107763145932836) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 385031) (lf 16643981340) (lf 385031) (lf 385031)) (node (lf 1466515) (lf 1103512761730449446) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 130855843250256) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 118208171548823) (lf 1008905281033994292) (lf 118208171548823) (lf 118208171548823)) (node (lf 1153027620231151776) (lf 107761266884616) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 15504007331) (lf 3219847)) (node (node (lf 1318945) (lf 15705112648) (lf 1318945) (lf 1318945)) (node (lf 127557309112516) (lf 13153894420) (lf 127557309112516) (lf 127557309112516)) (lf 2023635) (lf 15033171979))) (node (node (node (lf 13221601413) (lf 136349643374616) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059277) (lf 1103478675124649996) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972254741) (lf 130853024677926) (lf 48933972254741) (lf 48933972254741)) (lf 3195157)) (node (node (lf 1187857) (lf 109962706534472) (lf 1187857) (lf 1187857)) (node (lf 855784546461073558) (lf 16443228222) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853205) (lf 936853182003937342) (lf 14832853205) (lf 14832853205)) (lf 3457353)) (node (node (lf 48930482233365) (lf 119858981978166) (lf 48930482233365) (lf 48930482233365)) (node (lf 1459212463588810756) (lf 1044909887320539144) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1108013067185963174) (lf 105557411463179)) (node (node (lf 1008894837821472912) (lf 8265105231896812109908) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634004080183119200394) (lf 91269531746326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523800631) (lf 1008889885857382424))) (node (node (node (lf 10268778629) (lf 954863182198259740) (lf 10268778629) (lf 10268778629)) (node (lf 4228243495) (lf 16442933274) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 11811881008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522845)) (node (node (lf 11879456905) (lf 128657491591258) (lf 11879456905) (lf 11879456905)) (node (lf 1548469) (lf 1103492972534120516) (lf 1548469) (lf 1548469)) (node (lf 122610245099727) (lf 1044946171204403274) (lf 122610245099727) (lf 122610245099727)) (lf 3424599)) (node (node (lf 10671579283) (lf 123158187999296) (lf 10671579283) (lf 10671579283)) (node (lf 56630687899719) (lf 87970325725196) (lf 56630687899719) (lf 56630687899719)) (lf 129207784521898) (lf 864790088797028363)) (node (node (lf 15235113123) (lf 1035944470984310868) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 7231844337501482516506) (lf 6376005711) (lf 6376005711)) (lf 1153058410315284712) (lf 8043591147639215128600)))) (node (node (node (node (lf 548899) (lf 8043681219631762702360) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 15033417824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573325) (lf 7674701306558673305632) (lf 123709085573325) (lf 123709085573325)) (lf 3187075)) (node (node (lf 95117487743109) (lf 1008923970718318620) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751766673) (lf 1103503965503078436) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 130855037943876) (lf 53332287332377) (lf 53332287332377)) (lf 3178801)) (node (node (lf 46732801187861) (lf 9150539922645040398388) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 134706147213400) (lf 1581121) (lf 1581121)) (lf 123709890896033) (lf 3482023)) (node (node (lf 6375596055) (lf 8043744296414825070664) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745221) (lf 882790193923571732) (lf 57730333745221) (lf 57730333745221)) (lf 7047094321) (lf 116561923440651))) (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (node (lf 127555161325704) (lf 1103473177297993736) (lf 127555161325704) (lf 127555161325704)) (node (lf 6107586627) (lf 122056797306916) (lf 6107586627) (lf 6107586627)) (lf 3178765)) (node (node (lf 1187979) (lf 112162267037748) (lf 1187979) (lf 1187979)) (node (lf 169328347742228) (lf 1103492970789290026) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558295504352788506) (lf 127558247841886) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522881)) (node (node (lf 7895918115861830975622) (lf 12080627764) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1597507) (lf 9127526408) (lf 1597507) (lf 1597507)) (lf 1892455) (lf 3408255)) (node (node (lf 53330676293657) (lf 1035944476218802260) (lf 53330676293657) (lf 53330676293657)) (node (lf 127557309112456) (lf 14898937876) (lf 127557309112456) (lf 127557309112456)) (lf 1728691) (lf 1916939))) (node (node (node (lf 188423) (lf 105564659515420) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 1103496267310956556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522401300) (lf 8781505954281794551846) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211543)) (node (node (lf 5435957261) (lf 136353133461624) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220062870) (lf 16443375696) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832804045) (lf 8781695118660283990078) (lf 14832804045) (lf 14832804045)) (lf 3342667)) (node (node (lf 10330573015638421454856) (lf 15704965174) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 117111747322053) (lf 999873890375893000) (lf 117111747322053) (lf 117111747322053)) (lf 8121032807) (lf 119852807454731)) (node (node (lf 1008911880453030032) (lf 9150548947436481200212) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 121509793849541) (lf 10066903062) (lf 121509793849541) (lf 121509793849541)) (lf 16712130775) (lf 1116976278524887064))) (node (node (node (lf 13490135177) (lf 1035933474257109020) (lf 13490135177) (lf 13490135177)) (node (lf 11879702695) (lf 1103503964831989786) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951382) (lf 882802289893998640) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277089)) (node (node (lf 14027202705) (lf 1917100) (lf 14027202705) (lf 14027202705)) (node (lf 12685058221) (lf 1103512763743715396) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708908190) (lf 1044957166320730200) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342681)) (node (node (lf 18143888236565) (lf 126456722931776) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 91268860657676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407411994831) (lf 963869282075574283)) (node (node (lf 1315079680977813508) (lf 123159664394326) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7449731147) (lf 107762474844186) (lf 7449731147) (lf 7449731147)) (lf 2105589) (lf 810731504266543128)))) (node (node (node (node (lf 1335429) (lf 900803496814116888) (lf 1335429) (lf 1335429)) (node (lf 11879637129) (lf 136354877866086) (lf 11879637129) (lf 11879637129)) (node (lf 123709085556881) (lf 882793493800976416) (lf 123709085556881) (lf 123709085556881)) (lf 3260675)) (node (node (lf 918813498284261508) (lf 1008926169741606940) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 1103478676869480486) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 14898937926) (lf 66526963769417) (lf 66526963769417)) (lf 3375413)) (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (node (lf 1441187619047604256) (lf 9126969352) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1153045214564941984) (lf 3375481)) (node (node (lf 12819112095) (lf 963880279876485192) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852041) (lf 882793492458504212) (lf 48933703852041) (lf 48933703852041)) (lf 811059) (lf 14227767307))) (node (node (node (lf 4630618117) (lf 119856968712216) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 1103489669972656136) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 104464745218086) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 1302667) (lf 1116991675178090548) (lf 1302667) (lf 1302667)) (node (lf 134153036538020) (lf 16443113520) (lf 134153036538020) (lf 134153036538020)) (node (lf 121510733373595) (lf 7674728344649111994430) (lf 121510733373595) (lf 121510733373595)) (lf 3227973)) (node (node (lf 1253401) (lf 8265042165009354391606) (lf 1253401) (lf 1253401)) (node (lf 13624713411) (lf 855758700689211400) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 9328361479)) (node (node (lf 106113677910169) (lf 15034056800) (lf 106113677910169) (lf 106113677910169)) (node (lf 1486230763019452426) (lf 5906153492) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2007221) (lf 1032203))) (node (node (node (lf 1237127) (lf 1409052) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 134701985955860) (lf 1433647) (lf 1433647)) (node (lf 134154714497220) (lf 111062083518506) (lf 134154714497220) (lf 134154714497220)) (lf 3326231)) (node (node (lf 3288604689) (lf 14228488276) (lf 3288604689) (lf 3288604689)) (node (lf 12819194011) (lf 16443621486) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701911) (lf 936856480538820676) (lf 69825498701911) (lf 69825498701911)) (lf 3260753)) (node (node (lf 10738671766) (lf 7822320312737077985344) (lf 10738671766) (lf 10738671766)) (node (lf 954875284611965122) (lf 76970511728652) (lf 954875284611965122) (lf 954875284611965122)) (lf 15638257865) (lf 15703703563)) (node (node (lf 2886000675) (lf 981901275455766612) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 127553416003606) (lf 121509793800333) (lf 121509793800333)) (lf 16577650871) (lf 900814493675225112))) (node (node (node (lf 221195) (lf 954873077803057180) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 1103496268653133856) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 12751257662) (lf 53332287348821) (lf 53332287348821)) (lf 3309861)) (node (node (lf 1812127763) (lf 126455380951142) (lf 1812127763) (lf 1812127763)) (node (lf 69823216672815) (lf 134705073340486) (lf 69823216672815) (lf 69823216672815)) (lf 53332690018385) (lf 3490139)) (node (node (lf 1279039888305635348) (lf 1053968769527627840) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166964805) (lf 114358605185036) (lf 48933166964805) (lf 48933166964805)) (lf 1076488969238724782) (lf 12080021515)) (node (node (lf 12148056197) (lf 136353804124246) (lf 12148056197) (lf 12148056197)) (node (lf 14027448523) (lf 1044919782925336602) (lf 14027448523) (lf 14027448523)) (lf 2007229) (lf 7379562404179991855128))))) (node (node (node (node (node (lf 155653) (lf 8486367048604578218008) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 126458467762266) (lf 11745419427) (lf 11745419427)) (node (lf 16040845519) (lf 10737991712) (lf 16040845519) (lf 16040845519)) (lf 1720444884563640382)) (node (node (lf 1400971) (lf 126457528238108) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 1103475378200330276) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 130854635290686) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 14161240211) (lf 8265042163909842763828) (lf 14161240211) (lf 14161240211)) (node (lf 12953575599) (lf 1103503968053215306) (lf 12953575599) (lf 12953575599)) (lf 1585320401457315872) (lf 3342687)) (node (node (lf 2214846487) (lf 1117004871196672072) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 882782498684698636) (lf 44535120453641) (lf 44535120453641)) (lf 909361) (lf 954868679756480523))) (node (node (node (lf 1335443) (lf 8265096191712208519192) (lf 1335443) (lf 1335443)) (node (lf 15637717129) (lf 1117021365884354662) (lf 15637717129) (lf 15637717129)) (node (lf 1008921229322190992) (lf 1044923081460219936) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3383707)) (node (node (lf 253969) (lf 123153758814236) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 134701315194918) (lf 12282388643) (lf 12282388643)) (node (lf 103972048137830297584173080) (lf 13959364688) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3424567)) (node (node (lf 100615582834835) (lf 119858847760436) (lf 100615582834835) (lf 100615582834835)) (node (lf 141300197630113) (lf 87970057289736) (lf 141300197630113) (lf 141300197630113)) (lf 6913024035) (lf 3506553)) (node (node (lf 12819095703) (lf 9150593976835685220424) (lf 12819095703) (lf 12819095703)) (node (lf 114912455598217) (lf 96761721258004) (lf 114912455598217) (lf 114912455598217)) (lf 2007251) (lf 117656200593419))) (node (node (node (lf 11074084997) (lf 1008889887871205400) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 1103503963624030216) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 11140792358) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 1695903) (lf 954873083708735560) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 1103503966308384816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253801626) (lf 999903577189695550) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260743)) (node (node (lf 48930482233367) (lf 8265105215404137693238) (lf 48930482233367) (lf 48930482233367)) (node (lf 11953868501719538221060) (lf 8560172030501967134728) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1108016365787996386) (lf 11542953995)) (node (node (lf 123708011454617) (lf 1671294) (lf 123708011454617) (lf 123708011454617)) (node (lf 129207314784459) (lf 84672461881366) (lf 129207314784459) (lf 129207314784459)) (lf 8121147447) (lf 954846689523630104))) (node (node (node (lf 9740205138888510980100) (lf 1035926877187244060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 1103489670912180246) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 107763951239216) (lf 52232775720983) (lf 52232775720983)) (lf 3326235)) (node (node (lf 11879456909) (lf 1035945573582946390) (lf 11879456909) (lf 11879456909)) (node (lf 103366039781530) (lf 1103503967247908926) (lf 103366039781530) (lf 103366039781530)) (node (lf 123710025195727) (lf 1044949469739221062) (lf 123710025195727) (lf 123710025195727)) (lf 3490133)) (node (node (lf 10404098780955983101962) (lf 116561118134336) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 954875284611965060) (lf 7231817308207136849932) (lf 954875284611965060) (lf 954875284611965060)) (lf 130857656139978) (lf 1409035)) (node (node (lf 11476983971) (lf 15705210964) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1044917583901933590) (lf 1695823) (lf 1695823)) (lf 206716307046488) (lf 1116987275789402136)))) (node (node (node (node (lf 548875) (lf 918844285347495960) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 126458870415456) (lf 15503581351) (lf 15503581351)) (node (lf 53331750363153) (lf 122056528871456) (lf 53331750363153) (lf 53331750363153)) (lf 17248821441)) (node (node (lf 9887580933094851559428) (lf 1035944469373550620) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460911) (lf 134701180829732) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882073) (lf 13154058308) (lf 66526426882073) (lf 66526426882073)) (lf 3244331)) (node (node (lf 46731190542357) (lf 8043735278220454035508) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292335) (lf 1103509466014089296) (lf 12819292335) (lf 12819292335)) (lf 141302345490641) (lf 3514795)) (node (node (lf 4228112411) (lf 8486457146985404858440) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 82468069883924) (lf 48933703852101) (lf 48933703852101)) (lf 860241) (lf 128655745875979))) (node (node (node (lf 1089541) (lf 954846692342661144) (lf 1089541) (lf 1089541)) (node (lf 1044931881714614408) (lf 134699301371912) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5839167571) (lf 11006427172) (lf 5839167571) (lf 5839167571)) (lf 3260681)) (node (node (lf 647199) (lf 1032220) (lf 647199) (lf 647199)) (node (lf 1482805) (lf 16443064362) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 14898937944) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375425)) (node (node (lf 118209782161559) (lf 126455917625396) (lf 118209782161559) (lf 118209782161559)) (node (lf 9445602264933595480224) (lf 9127378952) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15772442819) (lf 3416479)) (node (node (lf 35736342732825) (lf 136352864600136) (lf 35736342732825) (lf 35736342732825)) (node (lf 114362699776136) (lf 573460) (lf 114362699776136) (lf 114362699776136)) (lf 2023603) (lf 15033524320))) (node (node (node (lf 13221798021) (lf 10201579544) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 16442818572) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522516036) (lf 855775193363628070) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227925)) (node (node (lf 1140957193) (lf 116561924161620) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161190) (lf 16443277380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853197) (lf 8191291221909447508030) (lf 14832853197) (lf 14832853197)) (lf 3162443)) (node (node (lf 48929945329673) (lf 123157516910646) (lf 48929945329673) (lf 48929945329673)) (node (lf 112713432342723) (lf 8560199052099731406856) (lf 112713432342723) (lf 112713432342723)) (lf 1108016365787996326) (lf 13690437643)) (node (node (lf 1008911880453079192) (lf 117661971955796) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8634058124478159274122) (lf 96767089967126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986798679) (lf 10200776728))) (node (node (node (lf 13490004101) (lf 12214255644) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 134700509741082) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038389123694614) (lf 122057602613296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178785)) (node (node (lf 14026940553) (lf 15033794656) (lf 14026940553) (lf 14026940553)) (node (lf 1548461) (lf 134703328460868) (lf 1548461) (lf 1548461)) (node (lf 1008928926708973774) (lf 999913472794493008) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490135)) (node (node (lf 14698143899) (lf 8486511185782886891584) (lf 14698143899) (lf 14698143899)) (node (lf 98530627489893313900199942) (lf 7231844329804901122060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1957999) (lf 112162266054667)) (node (node (lf 8338730055520019054755) (lf 119861129461846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 720660607472500762) (lf 7449747535) (lf 7449747535)) (lf 140754200477940) (lf 98966247473176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265042148516679974936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 1053968771675111520) (lf 11879637157) (lf 11879637157)) (node (lf 123709085573321) (lf 855771896036704288) (lf 123709085573321) (lf 123709085573321)) (lf 3195139)) (node (node (lf 112711552868493) (lf 14362001436) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953460881) (lf 1103509463061299236) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 13556596806) (lf 66526426865737) (lf 66526426865737)) (lf 3211569)) (node (node (lf 46732801122309) (lf 954862085505450036) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356162593) (lf 1103509466953613406) (lf 35738356162593) (lf 35738356162593)) (lf 141302345375905) (lf 3391859)) (node (node (lf 6375858207) (lf 8265105225299742343240) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 84667093172244) (lf 48933166948361) (lf 48933166948361)) (lf 974931) (lf 1671179))) (node (node (node (lf 4630585349) (lf 9150548914451132366872) (lf 4630585349) (lf 4630585349)) (node (lf 1342097980609806346) (lf 1103478674856214536) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6107586579) (lf 855774095059959844) (lf 6107586579) (lf 6107586579)) (lf 3195149)) (node (node (lf 1302673) (lf 954862088592457780) (lf 1302673) (lf 1302673)) (node (lf 1098981675319574692) (lf 1103503965905731626) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12765570287405265141786) (lf 130856782774366) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 8265006136212335362102) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4765294659) (lf 122054918258696) (lf 4765294659) (lf 4765294659)) (lf 61029942616135) (lf 3441023)) (node (node (lf 87045020344130017658339344) (lf 14362968150) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1044949476249731208) (lf 15570108436) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1108019663920054450) (lf 1917067))) (node (node (node (lf 319495) (lf 116559775957020) (lf 319495) (lf 319495)) (node (lf 846773498580123788) (lf 1103503963892465676) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510330785989) (lf 91265371258918) (lf 121510330785989) (lf 121510330785989)) (lf 3227927)) (node (node (lf 2214731785) (lf 13691617406) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 2007128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 936856480001867844) (lf 1826911) (lf 1826911)) (lf 3178833)) (node (node (lf 88520954929289) (lf 136351656640566) (lf 88520954929289) (lf 88520954929289)) (node (lf 112713432342661) (lf 1044909887320686600) (lf 112713432342661) (lf 112713432342661)) (lf 7047274569) (lf 123151744991243)) (node (node (lf 1335331) (lf 963886876946251860) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 114359276273686) (lf 112713566560397) (lf 112713566560397)) (lf 16712130743) (lf 83571339657240))) (node (node (node (lf 7379382255801213173892) (lf 128655745875996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 1103509462390210586) (lf 12819243183) (lf 12819243183)) (node (lf 135254360342678) (lf 96762929397808) (lf 135254360342678) (lf 135254360342678)) (lf 3178789)) (node (node (lf 1204243) (lf 16644407416) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 134703730999366) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 1071978764487606360) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3359067)) (node (node (lf 18143888236557) (lf 15705047104) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 96766418878476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407411994799) (lf 963869285632622644)) (node (node (lf 11611185315) (lf 9150593984532266614870) (lf 11611185315) (lf 11611185315)) (node (lf 6375989319) (lf 114359544709146) (lf 6375989319) (lf 6375989319)) (lf 2105565) (lf 7896026202248525037592)))) (node (node (node (node (lf 1597573) (lf 1008918476918358040) (lf 1597573) (lf 1597573)) (node (lf 15637815463) (lf 15436071014) (lf 15637815463) (lf 15637815463)) (node (lf 123709085524113) (lf 87966836375584) (lf 123709085524113) (lf 123709085524113)) (lf 3293443)) (node (node (lf 7527046280383705464964) (lf 14630469660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 16443031590) (lf 3557187603) (lf 3557187603)) (node (lf 53332287234073) (lf 15570108486) (lf 53332287234073) (lf 53332287234073)) (lf 3391797)) (node (node (lf 84022336846697872777953286) (lf 8486466143189543338036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926222913568) (lf 5903633718300100444168) (lf 175926222913568) (lf 175926222913568)) (lf 1153045214564843680) (lf 3408249)) (node (node (lf 14966595743) (lf 8265123239698251857992) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874249) (lf 87965628104724) (lf 57729796874249) (lf 57729796874249)) (lf 679987) (lf 14228217940))) (node (node (node (lf 2483200005) (lf 981868290106933272) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 134699301781512) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 107763280150566) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 1433739) (lf 12215222326) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1103486374122078256) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 882809986475393086) (lf 122610245001371) (lf 122610245001371)) (lf 3342661)) (node (node (lf 18143619768341) (lf 109963377180726) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 855758701897170952) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798918) (lf 900803493189845003)) (node (node (lf 123705863954585) (lf 1117015866581385312) (lf 123705863954585) (lf 123705863954585)) (node (lf 12175256455500754599946) (lf 122052099489812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023543) (lf 1138814))) (node (node (node (lf 1368199) (lf 126455380754460) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 2007060) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653364932) (lf 114360618450986) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3490073)) (node (node (lf 5436088337) (lf 1035944474071318612) (lf 5436088337) (lf 5436088337)) (node (lf 12013887643) (lf 1103489673596534846) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701903) (lf 8560226106682844512324) (lf 69825498701903) (lf 69825498701903)) (lf 3342673)) (node (node (lf 10268885128) (lf 7896107289032050409536) (lf 10268885128) (lf 10268885128)) (node (lf 7822338331541218279556) (lf 76971719688204) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16712016073) (lf 8455946251)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (node (lf 990906280989769924) (lf 130851950936086) (lf 990906280989769924) (lf 990906280989769924)) (lf 2039929) (lf 954857689203769368))) (node (node (node (lf 352267) (lf 13422362652) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 134700912541728) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 114361960628286) (lf 48934106603593) (lf 48934106603593)) (lf 3162407)) (node (node (lf 10403111059) (lf 15704883326) (lf 10403111059) (lf 10403111059)) (node (lf 69823216672799) (lf 134705744511046) (lf 69823216672799) (lf 69823216672799)) (lf 53332690018337) (lf 3539291)) (node (node (lf 1279039888305635340) (lf 1035933475868033088) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729259987013) (lf 9395961868) (lf 57729259987013) (lf 57729259987013)) (lf 131407344681134) (lf 98964502642699)) (node (node (lf 810742502000967812) (lf 14362329174) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14966989007) (lf 91270202834976) (lf 14966989007) (lf 14966989007)) (lf 1810621) (lf 7822284261949826400280))))) (node (node (node (node (node (lf 286725) (lf 1053947876122034200) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 15705260122) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 111061412429856) (lf 1712209) (lf 1712209)) (lf 1720444884563509310)) (node (node (lf 1663115) (lf 136353133035548) (lf 1663115) (lf 1663115)) (node (lf 4362477615) (lf 1103478676735262756) (lf 4362477615) (lf 4362477615)) (node (lf 53332287348761) (lf 13153910852) (lf 53332287348761) (lf 53332287348761)) (lf 3326247)) (node (node (lf 29139004465171) (lf 109963242962996) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953575583) (lf 1103509465611436106) (lf 12953575583) (lf 12953575583)) (lf 1585320401054597152) (lf 3408225)) (node (node (lf 4228128799) (lf 7896161336625625464904) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745223) (lf 76971720097804) (lf 57730333745223) (lf 57730333745223)) (lf 7449944145) (lf 981890277923356683))) (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (node (lf 15637815433) (lf 1117019159881777254) (lf 15637815433) (lf 15637815433)) (node (lf 1008921229322158224) (lf 8560289137286418513952) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3178761)) (node (node (lf 385041) (lf 15435874332) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 1103503965637296166) (lf 12282388627) (lf 12282388627)) (node (lf 103972048106303450790821912) (lf 122059750096976) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3244351)) (node (node (lf 118207768879251) (lf 981883683269722164) (lf 118207768879251) (lf 118207768879251)) (node (lf 869299194305052832) (lf 91268592222216) (lf 869299194305052832) (lf 869299194305052832)) (lf 15772475619) (lf 3539321)) (node (node (lf 14966579351) (lf 1008916276150272072) (lf 14966579351) (lf 14966579351)) (node (lf 128106595131529) (lf 999895880608120852) (lf 128106595131529) (lf 128106595131529)) (lf 2007219) (lf 14630469643))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 1103509461182251016) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 122056931524646) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 1695919) (lf 13423181896) (lf 1695919) (lf 1695919)) (node (lf 105015642841239) (lf 1103509463866605616) (lf 105015642841239) (lf 105015642841239)) (node (lf 990912328639266970) (lf 1044939574134489150) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293511)) (node (node (lf 48929945346057) (lf 117659958689846) (lf 48929945346057) (lf 48929945346057)) (node (lf 1459205866317692932) (lf 936823494653034504) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 9076870068535266394278) (lf 98959536390155)) (node (node (lf 123708011454609) (lf 128658297159782) (lf 123708011454609) (lf 123708011454609)) (node (lf 129207314800843) (lf 87970996813846) (lf 129207314800843) (lf 129207314800843)) (lf 8523800679) (lf 963853888912588824))) (node (node (node (lf 9740205143286557491204) (lf 1116991671687872540) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243499) (lf 1103503964563554326) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 11811733552) (lf 48934106488855) (lf 48934106488855)) (lf 3375389)) (node (node (lf 14026940557) (lf 1117010366875762774) (lf 14026940557) (lf 14026940557)) (node (lf 104465551409306) (lf 1103509464806129726) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025162959) (lf 127550328864838) (lf 123710025162959) (lf 123710025162959)) (lf 3539285)) (node (node (lf 85232590831888008332066826) (lf 117660629778496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56629748359235) (lf 693631313126834188) (lf 56629748359235) (lf 56629748359235)) (lf 130857656139946) (lf 15704883339)) (node (node (lf 12013854883) (lf 136353669906516) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 999881586957287446) (lf 5436465227) (lf 5436465227)) (lf 141303956300009) (lf 7379508360984463310872)))) (node (node (node (node (lf 286739) (lf 7822320290746845429784) (lf 286739) (lf 286739)) (node (lf 15503646887) (lf 15705309280) (lf 15503646887) (lf 15503646887)) (node (lf 12396644407632502259728) (lf 127554087092256) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 141303889002688)) (node (node (lf 1206973497100812292) (lf 1117009263874179100) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12953460909) (lf 1103492970386636836) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332425) (lf 122058944790596) (lf 53332287332425) (lf 53332287332425)) (lf 3309867)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292319) (lf 134705073340504) (lf 12819292319) (lf 12819292319)) (lf 123710025113761) (lf 3424615)) (node (node (lf 6375596059) (lf 9150539933640156676168) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874309) (lf 999881586956746772) (lf 57729796874309) (lf 57729796874309)) (lf 860209) (lf 105561572507659))) (node (node (node (lf 872488965) (lf 8043744270026546003992) (lf 872488965) (lf 872488965)) (node (lf 127554490237064) (lf 1103469878763061256) (lf 127554490237064) (lf 127554490237064)) (node (lf 6107603027) (lf 114360215797796) (lf 6107603027) (lf 6107603027)) (lf 3293449)) (node (node (lf 647215) (lf 128658296324124) (lf 647215) (lf 647215)) (node (lf 169328347856932) (lf 1103489672254357546) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558297154224275482) (lf 15570108504) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408193)) (node (node (lf 118209782145171) (lf 15704948788) (lf 118209782145171) (lf 118209782145171)) (node (lf 1153027620231053472) (lf 111059801817096) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15772442787) (lf 3359103)) (node (node (lf 53328528777241) (lf 13422805064) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044949476249731208) (lf 13959299092) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1859795) (lf 15435874315))) (node (node (node (lf 882795696314450053) (lf 1035911485635477528) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103915728511117) (lf 1103489670241091596) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531272257522515988) (lf 855775194571587622) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326229)) (node (node (lf 2214731789) (lf 1671340) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161174) (lf 2007110) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305045) (lf 999903577189843006) (lf 15101305045) (lf 15101305045)) (lf 3195211)) (node (node (lf 48930482233353) (lf 8486511180285328752694) (lf 48930482233353) (lf 48930482233353)) (node (lf 117111478853827) (lf 936823495189987336) (lf 117111478853827) (lf 117111478853827)) (lf 1108016365720846502) (lf 117656804573212)) (node (node (lf 1008911880453079184) (lf 8486466160781729382484) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912724082885) (lf 104463671476246) (lf 114912724082885) (lf 114912724082885)) (lf 7986667575) (lf 1035911484024258584))) (node (node (node (lf 10268844169) (lf 963875879145439260) (lf 10268844169) (lf 10268844169)) (node (lf 7449600047) (lf 1103492969715548186) (lf 7449600047) (lf 7449600047)) (node (lf 135254830145746) (lf 127555160834096) (lf 135254830145746) (lf 135254830145746)) (lf 3211553)) (node (node (lf 11879587985) (lf 1117015864433901664) (lf 11879587985) (lf 11879587985)) (node (lf 12953559221) (lf 1103503967650562116) (lf 12953559221) (lf 12953559221)) (node (lf 8265145767599913156766) (lf 1044949469739286608) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178841)) (node (node (lf 14698111123) (lf 9150593972437638709312) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 720652910891106316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523735143) (lf 954862082686615563)) (node (node (lf 1351717) (lf 1053962173934157910) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 720660608680460314) (lf 5302214727) (lf 5302214727)) (lf 136905708437736) (lf 8486313005409049673752)))) (node (node (node (node (lf 1138821) (lf 109961363914776) (lf 1138821) (lf 1138821)) (node (lf 11208532105) (lf 1035951068054077536) (lf 11208532105) (lf 11208532105)) (node (lf 123709085556937) (lf 8191210140623480274976) (lf 123709085556937) (lf 123709085556937)) (lf 3219847)) (node (node (lf 112711552835717) (lf 1035945568885194780) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 1103512761596231716) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972287513) (lf 13959299142) (lf 48933972287513) (lf 48933972287513)) (lf 3260721)) (node (node (lf 83418980732527781374738436) (lf 8043744285419708792884) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175926223028272) (lf 1103512765488545886) (lf 175926223028272) (lf 175926223028272)) (lf 1153045214564942032) (lf 3424627)) (node (node (lf 10805829787) (lf 117661166649416) (lf 10805829787) (lf 10805829787)) (node (lf 57729259970569) (lf 84668301131796) (lf 57729259970569) (lf 57729259970569)) (lf 974899) (lf 963886877550231636))) (node (node (node (lf 1409392645) (lf 963853891597418520) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 16442785800) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430150867) (lf 93469628776486) (lf 14430150867) (lf 14430150867)) (lf 3244301)) (node (node (lf 1433745) (lf 12081004596) (lf 1433745) (lf 1433745)) (node (lf 134153036538034) (lf 1103509463463952426) (lf 134153036538034) (lf 134153036538034)) (node (lf 122610379350219) (lf 130857453863016) (lf 122610379350219) (lf 122610379350219)) (lf 3178821)) (node (node (lf 7896026205551489900678) (lf 105565330604086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 5033730115) (lf 127552476479496) (lf 5033730115) (lf 5033730115)) (lf 61029942616103) (lf 3506559)) (node (node (lf 87046200935750735069642768) (lf 1035945575730430038) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 15972810772) (lf 1663051) (lf 1663051)) (lf 2040053) (lf 16643981323))) (node (node (node (lf 581639) (lf 117659287601180) (lf 581639) (lf 581639)) (node (lf 846771849111306380) (lf 1103509461450686476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653364932) (lf 1044926379994955814) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3277079)) (node (node (lf 3288473609) (lf 963886880033259604) (lf 3288473609) (lf 3288473609)) (node (lf 12819341467) (lf 16443490398) (lf 12819341467) (lf 12819341467)) (node (lf 53332690034775) (lf 107758045675588) (lf 53332690034775) (lf 53332690034775)) (lf 3211601)) (node (node (lf 87971199107208) (lf 12214845494) (lf 87971199107208) (lf 87971199107208)) (node (lf 117111478853765) (lf 8560289124092278980616) (lf 117111478853765) (lf 117111478853765)) (lf 8121032777) (lf 229387)) (node (node (lf 2617548835) (lf 8265123246295321624660) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301381) (lf 10067050518) (lf 121510062301381) (lf 121510062301381)) (lf 16577781975) (lf 810742501127651352))) (node (node (node (lf 1138699) (lf 1116998268757737500) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 1103478676466827296) (lf 16040468655) (lf 16040468655)) (node (lf 135254830145686) (lf 1044931877553094704) (lf 135254830145686) (lf 135254830145686)) (lf 3195173)) (node (node (lf 1543675923) (lf 1409150) (lf 1543675923) (lf 1543675923)) (node (lf 35738356211743) (lf 134704133701702) (lf 35738356211743) (lf 35738356211743)) (lf 1004422578034032798) (lf 3391835)) (node (node (lf 15944730714125) (lf 136352327729216) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 792710504929165324) (lf 1646665) (lf 1646665)) (lf 131407344877774) (lf 981883680853491723)) (node (node (lf 12148121765) (lf 126458199326806) (lf 12148121765) (lf 12148121765)) (node (lf 7449731143) (lf 10335485978) (lf 7449731143) (lf 7449731143)) (lf 2105533) (lf 8264961083723387158552)))) (node (node (node (node (lf 1204363) (lf 13691453464) (lf 1204363) (lf 1204363)) (node (lf 15637733513) (lf 16644915320) (lf 15637733513) (lf 15637733513)) (node (lf 1008921229322191048) (lf 1044923081460072480) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3318163)) (node (node (lf 918828891648401546) (lf 15033171996) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282405043) (lf 1103489671985922086) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 15972810822) (lf 66526963769369) (lf 66526963769369)) (lf 3424565)) (node (node (lf 84023517438318590189256710) (lf 9150548929844295155764) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691421857) (lf 82472499068936) (lf 106115691421857) (lf 106115691421857)) (lf 1153045214430625952) (lf 3424633)) (node (node (lf 10671579287) (lf 119860189937736) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745161) (lf 87966836064276) (lf 57730333745161) (lf 57730333745161)) (lf 1666396739890462770) (lf 116556688949259))) (node (node (node (lf 4630683653) (lf 123155503644696) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 1103492968507588616) (lf 15772016811) (lf 15772016811)) (node (lf 14698602707) (lf 11140644902) (lf 14698602707) (lf 14698602707)) (lf 3162383)) (node (node (lf 1695883) (lf 1035927981396901942) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 1103489672657010736) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 8781532989073698357310) (lf 120410684874907) (lf 120410684874907)) (lf 3162439)) (node (node (lf 13745439023113) (lf 900819989488533558) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 882780298453483528) (lf 15235326147) (lf 15235326147)) (lf 108203214782563847118798886) (lf 10201653272)) (node (node (lf 123708011454623) (lf 15436709990) (lf 123708011454623) (lf 123708011454623)) (node (lf 120410416455883) (lf 114355115524116) (lf 120410416455883) (lf 120410416455883)) (lf 8523817079) (lf 136355146457208))) (node (node (node (lf 1122313) (lf 900818886352863260) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 134705744510996) (lf 3288719399) (lf 3288719399)) (node (lf 134155184283844) (lf 11409227818) (lf 134155184283844) (lf 134155184283844)) (lf 3195163)) (node (node (lf 5436219409) (lf 1117009267364134996) (lf 5436219409) (lf 5436219409)) (node (lf 104466222563498) (lf 134702925660222) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825364451415) (lf 999906875724726340) (lf 69825364451415) (lf 69825364451415)) (lf 3375445)) (node (node (lf 87971199107208) (lf 109964048269376) (lf 87971199107208) (lf 87971199107208)) (node (lf 918844288368394372) (lf 675616914617319436) (lf 918844288368394372) (lf 918844288368394372)) (lf 136355080093896) (lf 98967589650443)) (node (node (lf 11476967587) (lf 9150593983432754987092) (lf 11476967587) (lf 11476967587)) (node (lf 990906280989769868) (lf 855766397270605846) (lf 990906280989769868) (lf 990906280989769868)) (lf 1693419988264484952) (lf 1008900884732313624))) (node (node (node (lf 614411) (lf 117661435084828) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1103503965234642976) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 12751405118) (lf 66526426882133) (lf 66526426882133)) (lf 3211559)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (node (lf 11732417495893667069982) (lf 134706147213382) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 53332689952801) (lf 3162463)) (node (node (lf 1279038238836817932) (lf 128655746383936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 122055186694156) (lf 40136939708425) (lf 40136939708425)) (lf 131407076245678) (lf 12214255627)) (node (node (lf 1368103) (lf 1035945570495938646) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 96767761055776) (lf 16040730831) (lf 16040730831)) (lf 140753864720572) (lf 7896071238244798824472))))) (node (node (node (node (node (lf 548869) (lf 9150449835259330035736) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 136354072559706) (lf 15503515811) (lf 15503515811)) (node (lf 6510223439) (lf 114359947362336) (lf 6510223439) (lf 6510223439)) (lf 17249018081)) (node (node (lf 1155085) (lf 981901273039798300) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430800) (lf 16443015204) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526426882121) (lf 111063828348996) (lf 66526426882121) (lf 66526426882121)) (lf 3162411)) (node (node (lf 46732801122323) (lf 963882482523619380) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691372719) (lf 1103512764146368586) (lf 106115691372719) (lf 106115691372719)) (lf 123710025212113) (lf 3440993)) (node (node (lf 6375612447) (lf 8265096218100487585864) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 999876089399148556) (lf 48933166964745) (lf 48933166964745)) (lf 7449944113) (lf 12885426187))) (node (node (node (lf 1597603) (lf 8486457120597125791768) (lf 1597603) (lf 1597603)) (node (lf 96768164659336) (lf 136355146350712) (lf 96768164659336) (lf 96768164659336)) (node (lf 1008921229187940496) (lf 91270471270436) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211529)) (node (node (lf 647185) (lf 1916956) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 1103509463195516966) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 127557308317776) (lf 1794139) (lf 1794139)) (lf 3309887)) (node (node (lf 100615985504407) (lf 123157382692916) (lf 100615985504407) (lf 100615985504407)) (node (lf 1153027620231151792) (lf 104462731952136) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15504007363) (lf 3187075)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (node (lf 128107132035209) (lf 12751192084) (lf 128107132035209) (lf 128107132035209)) (lf 2023651) (lf 119855223881739))) (node (node (node (lf 11074117765) (lf 15704719384) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1103512759717183496) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 127554489745446) (lf 1744981) (lf 1744981)) (lf 3326223)) (node (node (lf 7600842271574581133446) (lf 1117002670294368328) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 1103512762401538096) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 1071961172301365310) (lf 15101305051) (lf 15101305051)) (lf 3342663)) (node (node (lf 18143619751945) (lf 963870384271835190) (lf 18143619751945) (lf 18143619751945)) (node (lf 11953868501719538221060) (lf 74772696842248) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1071984270166999206) (lf 100059182235659)) (node (node (lf 864779649745617040) (lf 8043744303011894837332) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8043708269824413548682) (lf 8191075027137100775446) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523800663) (lf 981868287690506264))) (node (node (node (lf 9740205143287027277830) (lf 98964502642716) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468971) (lf 1103509462121775126) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 114361021104176) (lf 52232641372183) (lf 52232641372183)) (lf 3391773)) (node (node (lf 10805715081) (lf 14631141466) (lf 10805715081) (lf 10805715081)) (node (lf 1581245) (lf 134703328313412) (lf 1581245) (lf 1581245)) (node (lf 123710025162911) (lf 130849266401350) (lf 123710025162911) (lf 123710025162911)) (lf 3359063)) (node (node (lf 10404368998033136959498) (lf 119859653066816) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 56630151028807) (lf 693631314334793740) (lf 56630151028807) (lf 56630151028807)) (lf 130857655943338) (lf 819754091852234763)) (node (node (lf 12013887651) (lf 14228111444) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 87971265249306) (lf 5436465223) (lf 5436465223)) (lf 1153058410315284712) (lf 7896017195049270280216)))) (node (node (node (node (lf 548883) (lf 7896107267041817853976) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 136354475212896) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912858317001) (lf 130852622024736) (lf 114912858317001) (lf 114912858317001)) (lf 3162371)) (node (node (lf 1206980094371930122) (lf 116556688949276) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11879686289) (lf 134701180977188) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 127556503011396) (lf 66526963769429) (lf 66526963769429)) (lf 3326251)) (node (node (lf 29139004465157) (lf 8486457135990288580660) (lf 29139004465157) (lf 29139004465157)) (node (lf 864796144030826654) (lf 134705744511064) (lf 864796144030826654) (lf 864796144030826654)) (lf 141302345490593) (lf 3285391)) (node (node (lf 4228112407) (lf 954873080621727816) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 10334978068) (lf 44535120437257) (lf 44535120437257)) (lf 663601) (lf 13422911560))) (node (node (node (lf 1409359877) (lf 8265105198911463276568) (lf 1409359877) (lf 1409359877)) (node (lf 127555161342088) (lf 1103472077786349576) (lf 127555161342088) (lf 127555161342088)) (node (lf 6107619411) (lf 11006574628) (lf 6107619411) (lf 6107619411)) (lf 3326217)) (node (node (lf 81605370723245044590002182) (lf 126452293746716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856916) (lf 134701583482922) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558297154224209946) (lf 15972810840) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440961)) (node (node (lf 6715326495144419672198) (lf 136351522422836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1153027620096835744) (lf 114358336749576) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 1053968771877191842) (lf 3383707)) (node (node (lf 53330676293661) (lf 14228750420) (lf 53330676293661) (lf 53330676293661)) (node (lf 127556839309448) (lf 720916) (lf 127556839309448) (lf 127556839309448)) (lf 1859763) (lf 15436177510))) (node (node (node (lf 73735) (lf 98967589650460) (lf 73735) (lf 73735)) (node (lf 846773498580123812) (lf 134699570216972) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531270608053633044) (lf 8560145025396877279270) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391)) (node (node (lf 3288473613) (lf 126457528811622) (lf 3288473613) (lf 3288473613)) (node (lf 1107986125593821334) (lf 16443326538) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305037) (lf 1071961172301512766) (lf 15101305037) (lf 15101305037)) (lf 3244363)) (node (node (lf 10330573015638421454868) (lf 126456051843126) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 117111747289283) (lf 8560226073697495678984) (lf 117111747289283) (lf 117111747289283)) (lf 1908841) (lf 117657073008668)) (node (node (lf 8265006124671624741008) (lf 1053959974776651860) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114912724082829) (lf 107762206408726) (lf 114912724082829) (lf 114912724082829)) (lf 16712130791) (lf 128653061226520))) (node (node (node (lf 13490069641) (lf 12885426204) (lf 13490069641) (lf 13490069641)) (node (lf 11879702699) (lf 1103496268250480666) (lf 11879702699) (lf 11879702699)) (node (lf 122060220809366) (lf 130853695766576) (lf 122060220809366) (lf 122060220809366)) (lf 3244321)) (node (node (lf 14027071633) (lf 15436447846) (lf 14027071633) (lf 14027071633)) (node (lf 12953559213) (lf 1103509465208782916) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708973726) (lf 8560289163674697580624) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277145)) (node (node (lf 981871590588432522) (lf 1008911878103760960) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217821732469624815622) (lf 720652912099065868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8523735119) (lf 963869285364187188)) (node (node (lf 160531180961796) (lf 9150566962934502342742) (lf 160531180961796) (lf 160531180961796)) (node (lf 6375989323) (lf 91269800181786) (lf 6375989323) (lf 6375989323)) (lf 140754200461544) (lf 9150395792063801491480)))) (node (node (node (node (lf 1204357) (lf 9150485864056349065240) (lf 1204357) (lf 1204357)) (node (lf 15637733541) (lf 15705358438) (lf 15637733541) (lf 15637733541)) (node (lf 114912724066449) (lf 882793492593016864) (lf 114912724066449) (lf 114912724066449)) (lf 3227907)) (node (node (lf 774698310208405636) (lf 1117010363385823260) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 1103475378334548006) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 720966) (lf 66526426865689) (lf 66526426865689)) (lf 3309873)) (node (node (lf 1237015) (lf 8265105214304626065460) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 1103512766159634536) (lf 175926223028256) (lf 175926223028256)) (lf 1013431976714698912) (lf 3252619)) (node (node (lf 10805829783) (lf 9150548940839411433544) (lf 10805829783) (lf 10805829783)) (node (lf 57730333810761) (lf 10737680404) (lf 57730333810761) (lf 57730333810761)) (lf 811091) (lf 963886877818667092))) (node (node (node (lf 2483134469) (lf 8265123213309972791320) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 1103486371437723656) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 96768163708966) (lf 14698586323) (lf 14698586323)) (lf 3260685)) (node (node (lf 1695889) (lf 128654941454388) (lf 1695889) (lf 1695889)) (node (lf 134152566751396) (lf 1103512761998884906) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610379350171) (lf 882809985267433534) (lf 122610379350171) (lf 122610379350171)) (lf 3195205)) (node (node (lf 7896026205551422750854) (lf 8486367065097252634678) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 7231979435594699227144) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 3539327)) (node (node (lf 87046201075363972919787536) (lf 14631403610) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12175256455500754599946) (lf 107758045659156) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007253) (lf 16644137080))) (node (node (node (lf 1122439) (lf 123156845821980) (lf 1122439) (lf 1122439)) (node (lf 846773498580074636) (lf 134701180551188) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 134155184283858) (lf 11409080362) (lf 134155184283858) (lf 134155184283858)) (lf 3293463)) (node (node (lf 5435957257) (lf 1008922876307046484) (lf 5435957257) (lf 5435957257)) (node (lf 12684976283) (lf 16443572328) (lf 12684976283) (lf 12684976283)) (node (lf 69825498701915) (lf 1044942872669372484) (lf 69825498701915) (lf 69825498701915)) (lf 3244369)) (node (node (lf 87971199107208) (lf 1035927978309894198) (lf 87971199107208) (lf 87971199107208)) (node (lf 117111747289221) (lf 9395404812) (lf 117111747289221) (lf 117111747289221)) (lf 16712016103) (lf 1138716)) (node (node (lf 2885984291) (lf 119860995244116) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 122055857782806) (lf 114912724033677) (lf 114912724033677)) (lf 16577781943) (lf 864785696656195608))) (node (node (node (lf 106507) (lf 105561572507676) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 16442982432) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951382) (lf 107764890763326) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227941)) (node (node (lf 1812111379) (lf 128658296897638) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956087) (lf 16442392646) (lf 69823350956087) (lf 69823350956087)) (lf 1843297) (lf 3440987)) (node (node (lf 18143888187405) (lf 12885934144) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453701) (lf 9395814412) (lf 44535120453701) (lf 44535120453701)) (lf 131407344877742) (lf 12080021511)) (node (node (lf 11611185285) (lf 15705227350) (lf 11611185285) (lf 11611185285)) (node (lf 7449862223) (lf 122056126218266) (lf 7449862223) (lf 7449862223)) (lf 2007261) (lf 100065759117336)))) (node (node (node (node (lf 1335435) (lf 7896161310237346398232) (lf 1335435) (lf 1335435)) (node (lf 11879620745) (lf 1917054) (lf 11879620745) (lf 11879620745)) (node (lf 8265082710607389065360) (lf 8560226086891635212320) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3449251)) (node (node (lf 139275) (lf 1035951066443415580) (lf 139275) (lf 139275)) (node (lf 1482931) (lf 134701315047462) (lf 1482931) (lf 1482931)) (node (lf 66526426767385) (lf 114362765934666) (lf 66526426767385) (lf 66526426767385)) (lf 3522869)) (node (node (lf 84023517546404981246148614) (lf 963869284760207412) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115691323553) (lf 84671522357256) (lf 106115691323553) (lf 106115691323553)) (lf 1859683) (lf 3449251)) (node (node (lf 12819095707) (lf 981894678385999944) (lf 12819095707) (lf 12819095707)) (node (lf 99135754527527676485861384) (lf 11140382740) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2023669) (lf 14362001419))) (node (node (node (lf 4630814725) (lf 8486511163792654336024) (lf 4630814725) (lf 4630814725)) (node (lf 15771984035) (lf 1103496267042521096) (lf 15771984035) (lf 15771984035)) (node (lf 14430134467) (lf 111061815083046) (lf 14430134467) (lf 14430134467)) (lf 3211535)) (node (node (lf 1695879) (lf 1008911881190768704) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 134701986136112) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 936853181466984510) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211591)) (node (node (lf 48929945346069) (lf 13691699254) (lf 48929945346069) (lf 48929945346069)) (node (lf 1017928978064244931) (lf 7674728314962298044424) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 108203214782563847118569510) (lf 10200743947)) (node (node (lf 106113677861009) (lf 1917132) (lf 106113677861009) (lf 106113677861009)) (node (lf 129206509478091) (lf 999913472794427412) (lf 129206509478091) (lf 129206509478091)) (lf 8121147495) (lf 94568200765464))) (node (node (node (lf 9739988966106397196292) (lf 981883680853491740) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 1103478675795738646) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 122057199960106) (lf 1761367) (lf 1761367)) (lf 3244315)) (node (node (lf 9731940489) (lf 116559776301140) (lf 9731940489) (lf 9731940489)) (node (lf 104466222563482) (lf 1103492972131467326) (lf 104466222563482) (lf 104466222563482)) (node (lf 105784551419033653416149022) (lf 1044942872669519940) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391829)) (node (node (lf 10738671752) (lf 13691781184) (lf 10738671752) (lf 10738671752)) (node (lf 954873085387358340) (lf 6125012663782550487052) (lf 954873085387358340) (lf 954873085387358340)) (lf 131407411765419) (lf 13691617419)) (node (node (lf 12013838499) (lf 1008922873220038740) (lf 12013838499) (lf 12013838499)) (node (lf 990904631520952460) (lf 855766398478565398) (lf 990904631520952460) (lf 990904631520952460)) (lf 206716307161192) (lf 11543969816))) (node (node (node (lf 1155211) (lf 123158993305628) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 1103509462792863776) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603545) (lf 122058542137406) (lf 48934106603545) (lf 48934106603545)) (lf 3227943)) (node (node (lf 14161207443) (lf 105565196386356) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719070564040734) (lf 1103496271471706186) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 53332287299617) (lf 3211615)) (node (node (lf 1302559) (lf 954875284611039304) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 127552744914956) (lf 48933703852103) (lf 48933703852103)) (lf 909417) (lf 12214951990)) (node (node (lf 10846928735012479320070) (lf 123159932829786) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972619) (lf 104464342564896) (lf 14966972619) (lf 14966972619)) (lf 69826438225983) (lf 8265006119719660945432))))))
set_option maxRecDepth 524288 in
private def p24008 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ce02c813282630164098445d8b6e117222cc5b708b1116e2db845a856b16e415a42b98b720ae22f4c5b50bd117b62da85ec99ff020467f416f810205ba159c5b9056533de02d8cf69c2b0a046de4e13829a06d2708c07901ee05c40b14e0f8a5600a2706c3d70841179e2e885e69c17097c06c8e0a977714345dd4e0b86260a1a704c4f109e610f42624dcd81de1082353c7010d4d0cb62f985fb064d0c9619685f506491b4635486d0811301dc0678037011119de38b867703dd1a0e0098dcd0d05381e01283609c0b009400b83a306bd34560228d149c07033c6c246439b5e08060298200815f190c0574e0181e237fe1fd80c68c6318c40464dfd8516031a0d9c313036537ee35e8624876f0cdc1db4d8784c6361a366c7290d993696041826f018d1b0607681c88c8302bc6d2811c8c7b02bc31e86410e4e1c5c31286c100c2001c1b54df5815e18f432087270e2e18943608df506d50f2e04283ca8da71b4c2064df980b609c40634df7871e10326fac00700c537ce1fd84f49be300b40464def809e0e0c1b64ded850215ea6f5c27b0af5191e32380ae85ff17fc17f4de9815e18f4393862500c5379e31486d69b1318f405747139b1208022cec72b0e2616726f2c04f1bc9019e02780669bcb00c402f46578282034c12e86569b2b013c019839500c1195e02780030e021a0c0ff800d000a3652001c04f0c5a195c0014de38ca6197a6cdc013015e366c30946b98e2e1ae26f0c1dd04a51b1e35486c68c6318c4057463f8c7e02ba6efc6af0635377602780cb011201846edc6290c69376621784d50959375e329866e9bab1b6c354863a8d1b1a3438086389ba716f46e8c4d71a91365e03f80e30496365a6e7c1c30a391abe38e86ae9b9b1c0430d4dcb885a125c6bf46218c421b8a213c4270a0537262de85de9b8f1cc437ac72b0de91c7638f871c8c8b191405746eb8dd61c2c39a46df8e561b7a6e2c2090595370e10682ca9b8335d4156472f8b8e1364302472d8e5e1cb46bc46498c921ca43134dbf880615ea6dec3fd018d36ee20184f08c3b037c30e4689846602bc6cd86888d0f1c9c343467f8e2e19fa6dcc66f0c531c5c3144db79aea177a6dacd770bbd18ce39486328c2b01ec02986149b57014c6d54da180fe039404b461583b218546d5467b830205cc057808b0c6318f439386308c3b01fc02080968c2319ec34186110c3a18943628da09b6719040574da19b42018a6d8c7170d8136be34187010d8936b61ff84f49b57076410046158cfa185434482328007017c001811a8d27022414386330e521a4a6d4c0851b4f0fe40634da39b4602ba329c7170ca5369632987170c81368e3218d2f02351a5e30e86969b43001c1b6464f8e4e193a6cfc05f1b0702bc6c186248d230a1c34886110d0e08ca330c70f0cc136466c8867a9b3b1c9c33d465d8e52197235ec7270d79366e394863e9b3319ac0da4d97808e025a32ac6550e1e1a026cac11b00be364e3278d918e4e18926c7c66d1b1b1ca43244d2b810a34aa6c5c61d0d05362634180af0c3a19126c3c1d903fd361614380af0d22360e393863c9b0334142ee4d098b7a34226a4c499081215546a444558b6e0d4426884548bd716dc2f54d7f889a1b8c2f086218c421c8a311c6230e5935f60d685029af704ac1674d798b7a18126bbc2af1aeb1c6c34dc72b0d3535c62dc8d708c3f1c7430f86af0629188e31187190bc135ce14183149ae30a7415a4d6f818a13ca6adc5d31ab535b62cd82ae9ad716f42f046e18dc211326b4c5c90c091aae35586a18e5e1a826afc5b51abd359e36f872b0e091a7634e83170c3e1aba6b2c72d0e5e1a626b1c299055d358603883b09abf0a7c15a4d5d899617f2160c1190581356e3048d598b6a17aa38ac7150b391b8638f86e08de71bcc39786648cb7188432d46dd8dba355e39786f29aab1bcc39787189aa7187c35182c08dcf1b7439786e69aa31c7c34e4d4f83d209ec1204d4d84ee0902219c42d08660d0c00986b50e4e183a6a5c4cb07860f6a6a4c5dd1a8f1404213c71d0e3e1c1a20ec41d016e109a6a2c017004a0d6a6a1c1df03ba0b8a6a0c2df05c6020c0ee8279048134fe2f985fb099a072c0e48199064d34f64e0855113792d165a28b4d07022d1a2f7c6070bdd2d166998b4f070a2d1269dc2eb05c534e605980b709e134de17785fc9a6b02dc06181c89a670e5c1bf8b489a631b0c697c70f0ca90ace174829f056534b60cd84f0817f02f405f802883c3077c0f085b29a570ffc1e54d2981ce065c0a981c69a4f100c0634d25899e0f725ddc3fb1a492e365e08b8d08ca2eea692c19b09d9348e30485ee9a43173c2f64d1f81ce065c0a981c88dfb1c9c37e41d1899e0f820e5c1d10166072a68ec5b50bdd346e2868d1987f6109268bc0c10399344e07682948a27103435e87270da511d613a857c88df11d42d4846e8a17144c28885fc8a0f142c28385fc89df021419c8d1289d713bc06184ea9a2b015c07583a300e5344e1e683f9078d34462e1849d0bc1343e2d184cf0bf934362d885a9041a0b3a209c4130836031a685c5bd0a9215342a7856b1a13177c683c6031a0b1c64681c72f0e5934062e0848b0bc133fe081816e99fb170c2f04cfb887210ec0144cf98b2a0ab267bc1e304ee084267ac4d5085e12aa4ddc4091375) (q (ReplayFast.packedGroup 6 0x3ca2797c0711e5b15641d74b8f972e2e3c0b98b568ecb15a43b24f2b892e04347934f2987be0f7420a835e9e4f0abc34f87250bc13c9614c8109055d3c8e2ea84729e4313347524f19885a11322e6c0850102132478c42c18b9a0b0278fc42b08fe1132373c5cd023211fc08584690dce113278ec44d0dcb0abc34f86e49e3701fc04182529e3310dc2624f1780fe020c12a4f15805a39d61f68e749aa7354c3994ea38b723a8a789c42507b93c4601680611bb61c2a787c62108993c362e88d589d930bbc7644f0b8bf60cba5b7c17516dd3c265d78bf502ea2dea6cacd951e0f364c08d4f05825607a621a847283cf079c0f485b28e0b33d424184d50dea1c142814f0389e602cc2114f0181e2108a77fc0f90c813bf603e83ef0d95026e071824501353bee2e286029df303b477bc199018d3bd60768ef38336031a778c04300e51cb639687189cd339a41b54eef9b8e12b2776c3e7070639c41b84eeb8c0e17f2771c1991dc5388e01e8e229dd3020c13c80c69dcf035402f4ee588921282324c393089219240304ee384e60c3a324c6490229378e0cc830e8c830144320416381ea05d40c481631bc60472770c04b00513b7e29385d70b653b7605b80b50af50a4614882ef0126094a76dc25b03ae08ca76cc3f50a660db276bc19d01f604da76ac5d31ab13b4e071809a9da30c0415082dc88eb100c23a4ecf8352140a766c5031d971be439a4ec9851a0cba763c6090bf93b16266845a9d8710dc22a4ec184f20c3a75fc4030af90d8e072842286b30d6400d83629d7b01241e9833906b53aee3038d589d73135c2814eb7899210dc22b4eb58786398a259c4dd09653ace21586df08953ac621b845a9d5f17641664ead886a1162755c4d90906140a754c60b0a293a9e038815e9d4b10d422b4ea385da17f215bc29d056d3a8617682b49d3f176409582cc9d3b08ec69d4d7f88fa35fa74dc2f305bd3a6626583c3097d3a5e38285008def135c25743b380e20eca370c6e10ded3a5633a86d49d2710dc25f4e9185d617f20bec11102f93a3e1e185a10ac53a3611d85649d1708ec16e4e89851a0c9a743c07900ee3a160d7817a9d07376437b871d0bc13a0621684b09cff01f41f886ca9cfb01fc07080c69cf7132c2624e7980920262701c0ef1c0539de31986be9ceb0cdc1c48e7386da39c66fd80629bff066c0778dfe9cdf05dc0454e6d8a4a158a735c03306fa0db4734cdfb00c1399e02080988a3713a421e84be8a2f146c2f985169ccb063c15e811a9cc710f426384e1097d398606284209cbf00c40314e0f8a5a383a297c52f0b65397606081c69cb709cc14a4e59899e0f6a6c3c2bd01ea361c32a811a86430c8c19085fc8e071c0c37b84aa9b2336440ff4e5780b2068c0634e55834a04ba729c27505291aae35583149b33193c6cc4729819600b43944e51819600b402f4e4f89a217f2726c30f05420b8a182c305018d392e13981a71c0139260d38d269c8f15f42bd8e458a4a15a2721c43508a9390627f840c9c7f0ccc1b54e158346016470a4e3d836a022c319866c9c7736241af4e398806385a693c2811a4d38de32586349c6b379c206468d81b205dc01a868c8e531ca402f4e33811619de33b86349c63134422b4e2f82ea022a716c2ad0d361ab418a4e2b89fe06d2714c11d1a5e1862713c02706b938963658d989c47112408a4e218ad214b40fd4e1f83c207ea70ec0631c3736446c34e198c52018a70bc2810af9380e28681cc9bef008c07e82b503f537c607283d701351a36045868d04651a4603d81d70d2137be1f9846106d5377635883169b130cf419d85b29a670a041874b458332071a395c6f90a011a4e06780370d250b4616881308e53189c319808a8e4f18b434b8e0a85a3176416542c9859216ac168471f9b5e0db2348c25b0d211a4e03b86928e2f01dc701463180ee18c2389c0530e2519ee066867a886710c4219461180aa184238ac0d71bed0ede03e83b68e2301dc6ee470f8a9e2d1232bc1830cad1c361f38dee8e1701dc6f8461584c61852384c3991a65018e027806280bf013c02f4065809e0192030c04f00c1058e03c816283ff014c0ff408d80ee0232119c07b0465059603c816482cf01e40b3436f80aa0dba1b6c05506d90ee603e83b886d701541b5437380aa0dca1b8c05506e10476028811c823f014408f412180a2048208dc0510235022e03b808a811f01dc04743bb80fa0eea2f3c5b50bcd1c0e38f87148e031c7c38646e98e3e1ba2351c71f0d45199e39586668c2f1c5c30b464b8e2e192a365c7271b11183e393860e8d671c9c36546b18d661ac234fc6b30d3d19a635986688df31c2c38446f18e161be2371c70b0dc51b2638886c88d531aa438146ef8d521bc236dc6a90db51aee35486ba8cf31c0433c46b78e1e1bba338c70f0ce1184e39486128ceb1ca435b461b8e5219d2009c61b0025186630c80128c2f185c00946138c26004a307c60f0025361e0298d869c23060470845eb8ba217aa6afc2e91abd353e0418d4e9a9b020c6a645ef8b6a17ba690c5b51a41348e2da8d229a3703bc68d43c7810a0f1a04dc07f01350ade2dc82b6879302141e4421180b60842120c0830481115e2db8456825f0164097413580b204d209bc059026d01ce02b8072813301fc04c409780fe025a04ec07f0139) (ReplayFast.packedGroup 6 0x2052823c0c3061d1f3e0d787cea08b05bc05b80250795410e26c89eaa0830bbc7634e978dea3a5a81fc2f3057d40f620b80c69dd716d47754ddf9bbe178281dc12b08dd40e62e482f70c051bc637887350c0140de2ea846c8e3b1c743995035888200a2819c5ad0b4e11b2818c5550bb940be166902d833a40ae07d816ea05317847fcc71b0d361b7c7fc502781de1092812c58d06291a7634e8d629c6f171471b50238ba211b2810c30d0599090e11782430459407e2e78542a03b319c5fe84fd18d5271e26b84d9138d406e088810d0fa540062489000a033120c24c89848a97152c38d470f885a3d02384c4410b651b763878708889710b474086dd0895405e26b8f9c86370c6c35785dea01f10ac80750158216372a6bfc42b1afd404e7f5815c9d8f16d4763472d8e5a1782371c6e30e463d12808c28d04ad403e0888d7f8b8235fa806c47d1aed3e467c88cfc9aef0a640888d7719f91c7638e8dc89df715b477d500b832a031a3e4c10d02221f22804c1ad1001401e2ac8546a00b272c2408988a00712342478479132d40062468479101d3ffe241881e9ffb06540e64ffb87ee18c2586c28f04ad29f658684f909fe29f27fccd6d08992c3653d84fd16193ef638e8f449c33035c70c4fb5819a3ed229dc5c50a753d9e06b8f669eaf0cd47ab4e1381a6384a781c3fb1e053bb606b8eec9b0f063c6c3468d84b61a326a7c5af1a9d2d3e2028b4e9a4f01fc6934fb981ee3ee2046c03701193e9e0298fbc9f4b3e947d34f498b6e3d227fbc0d101153be61398ef88dcf10ac37344b3885e12ca1dbc3ed076d3f760d08fdc9f9306847e44fd781c63f5a7ddc0351f753ca62678f289feb0bdc6b44e038336380a385c0cb0e1518f614f863c9fe7181c78640118a7200427f8c40304f6031a7f7c5510bbd3fb615082ca9cd3043478f4d238ab6348a31ec2e905b9000631e8001001639a26a7c2df05ca0bac6a7436f86660dba7f5c15f02693fa6072809c8c23100413d855f0af1004600886109fcf100c5f6c1a709e12dbe2a88a1696cf2d9c5b78bec9f87133422b4a258b9617042e38a249f1f154c2aa8a18969f0e0c7e1470f9f1e1c3a384cf8f169e1c245a94fa3920a2624088887a9f1f3e8c7c74fe5935615444d34d2780ae037c69346558caa04827f1c1d504d207fa733c0df1ccd3f8621b84c09fbf14a40144d818b7a36043004d4d83c635327eec3ff097613c27edc52b0782158a773c02f1dcd3f660d1830e8aef076c10845758aea03142bb45998476093a29ec56d0c061ccc3518701057e166429e4fd7848a3f5602480969d2b0e2c01c80d107ce0ccc74a8f610d7e36c433a86d7068612442064e95871600e4068847f090a0d0c74a840c9fa711fc242848b13b93f4602283a500e53f3e0e48d37038d3d7629c8f5c9f9b134422d4fcb885a112a311c6230c013ed601a8fb49f9312ec0b74b6782ee05c45b34fc78cf207ba7e2c19108ce04721adc3cd09de3adc1ad4fc39f860e3c1ca8ce29f87334c1cd8cd69f830e545734fbf89960f727ddc1771f753ef603d81d90c253eee066808a9f7300d40ba81149f6f192c32f4fb582ee38f25b6c035019a2db27d9c5d50a91195e15e86568d53137c35486589f6307540ff453b8ada14ea7d7c56d05ee3bea5decb19177a2eaa7d6cfad16560e4c6424fad870e0de45944fab8b82178259ec38507222cf27d4c38319453e9e7d38cd5073a335a7d3c393072a33927d2c37d07120e1c66f4fa3870e0e0c1c48cec9f430e6464a4dab84c636aa7cfc56d19393c162ec8f049f3b1cb46e44f9b96920de45a14f9994760de451c4f978b863e566db8d629f27301c1c18c029f231c6c34d8d629f1f3e3c1cc839b19c93e3e670839d19c52ef61c3838317793e3675b84f480131b0c6d88d2f1b66002408e4f8b8b5a169c239467b80f219ea71bc56d0c01152e34d82b08a8f152c2d385469b3f13447524beb805a367a5b6c1771c6d2d965b28beb02ea2db25b2c17702e22d927c4c5bd0c013e1e1e185629f0b07543894eff83123bfa7bfc13b0a0538de0458e37022939ce7bf8b2a802300440028e729f070d147c0c6750c4d3dfe1c1838f190939de73b808a8573174c15c4f7d870632627bdc55b076138b614c8e2c9cd70ccc7354f798cea0d0a7bbc55b0bd93dd6598814316393dce7b98141028e2e227b9cb97027a2f127b8cc990a7232ca7b7c6050e571cac39a4f6d85ee35a47b5c3151ed31ac439b4d519aa21c1a7b3c62b0d860e0c1b5800700c11c4e12e87128c2318441004f658b5a16c40f54f6385d60b7a7b0c33306f20daa7afc1d51ebb09ac1004f5b86da02b41004e19881a386436b4f598082037c0394f5787ca0eec1a18f558d721b3a7a9c3d31ea30ce41e342ff832609b417f4f4f81c2025a7a6c0ef0a313b461738ed08de71bcc7a687cb021a22227a6c10902222092379c7eb10c2042c486417b8de605ea7a5c2e70bf93d2621a8f1d8bb216ca69bc60b1a6d164e2c985951e393d1e0cc8ee89e8b16f42ee4f438bb211b27a0c4d70955381e00b8e069e7f0bdc18b4e45810a020c7224f3d8b9e0ae630485e883eb07d415c4f3b810a020c2d385689e7316a46ac4d9b866e366a789c0bd0162021403f8f129e6f070c0ac4f3583860cba799c4150a393cc6038815c9e53021403f8021002a))) (q (ReplayFast.packedGroup 6 0x314e233846318a53c3e78785dc9d170bac74551279d1a08ec8484fe385e235c2341c1d50d063f8a7b3c3e71ecd449609d9124a1a315648684d27834e349a2ccc2eb0b310236067808c853f0ba414f4da380a2368a004c05100111c7e29c871f1eb944960c190f6a2470e3c01980609dff01e477f5121899a147288fc0ef1b7944760848f26a23709d477a511980e204ac0ad5117975e2cc409e8bd4a22b135c6b44b5380fe02141ef4b479f4a2d045a38b52a22704b47c55111825a11ca876d0e721d9443e09182ce99a708140f54a018cba189a4e3ccd3138e2802861c2a1219d28962ec90c28e3b289438e510d83323b027bac29d1dbd3dce7b98f7516451c262ea8708a217020404182e2a1f3021487c510989e23f74883c1a705bd44161fd84f2a20716a42a44f1d887a3c72880ce09098543fe13782750ac9107e059841ea1fb0bcc6844ff7833a04c215ac0391fed0a7e14f82b4a1f7067407d812ea1f30ce401450f781ea047287ac2cf0596068c098433f8b6216bc19f50d981664362801d003098943ce237892485a30b441644f939f262c8a5a3c37b168d17fe63e8cab0bfe32ba665c5d721ce16ca60acccb182943c616790ef81fe16ca876c5d90e11439e15190e69be301246f848c7918e23b424688dca1d706940ae50e7854a00a2683c5bd1a0d188e2de862293df31ec27f8bfe938f13644f74837938e20da85ecb310e522dea7a1cf430bb240062d882ca93ab31f46348313181120de4e484dd13a920b6416883709ba20ba4fed001217920ee41d883589aa20d2000c05500012586351873292b70a94165471d8b7e27f2182c71d1f110c0e181830492b32564873849508f620d24acc9d3105612244c747f992b21fe424a847b0ff925664b0895909121fea3fcc7f908fe256a873c99908fe20624c6c12b1e61230e4c690e7092a11fc4cb47d99186124c24b87d89187230c24f87daa1d3124c24f881e931b274441484891319439e40b847b1065239646e88e508fe1f8a72ac4731caa11b2872cc0d18da0c4c64050e38c0e3b52870c0b501660c3a19fc33f21513a8e3058ea2a1bf0bdc18a50dd81a6018a234c5c708d2180286dcf690c053bbe2e384dd085e3bbc30050d9816e13d286bc4190822031a86ac1170585434e24189ca9fbf17542d985278a4e3f7a103c529040d425684a80288dd70d3c22d44698dd611a274dc71b0e321bd46818e9b09591cb62de872c91ab120c24788d49d07120c74150d18bae08342938548a19f17646bd50cd80e20eba865c49708fa20ba864c5c7085e137477786049d9b3b34302482d89ae136441644ed87fe13b281ec40f2079179e2ad85e68a07135428150bda17a2614242880ca17f42fc4c9847f1025341e68385e09d071704741441f8186107a863cf0101e2031414a413381fe04ca862c0c30845430e21f85b2a183363435f50bf88f6125441750bd8902126c40f50bb89b238da760c2e31d820b7a85cc48d08f22662372c10d0dc942de1798efa87930ffc1e450b5880a134c2804207840e1522840c497210142ce30786b5068942c62eb85489a8f351c2f0501993be1274415453d8b9214f2801c3ff09e527762758caa924b277480190191249308e6768c2309fa33c2857d0a905b927764ee90b1215d27764e489dd090e261a858c47d0926264a857c9a308f627ca492c9d10902263248fc5bd0b8616fc4ab457b8a92150c105857a922b245449284d5123d245626c84d7122942b616f82e1010642a2855c08101060b82665c49d090612644074c15982a122c24f8992982b204c243882e9823304466584ff1829304627d84f91821304e6098cc909fa3332854c2a7055200a2853c3df01ca1092852c0c509d9363e08a8d8f0369428e19c83c8a14316f47934e9789aa3a5c67a472b89b2120c3958f889b87175c6e14f6b9ed6180a84fc3011fd9427681c82f71ed5360626c84831b01412e217904a9e7b155c79e509b8aae3482734ced1060239a2758c4c91d61408e21a9022a13315544d45097835e140a821c4d720851cbe17b872ea12b175c29485b299a7137426b89f2863706bc18d4391872e0e441c28cd2a12713744f850918b5e0b72213c4270bc1423e24389f0a11b17542d94f8581b23e12845c4c9086e4226025845a9d3735e40b08e9a8c3f187c2ef4f459a8e3d12843c2a105c94216086844ca107012c1af5065841a4192840c10d1d091a760d7869c8fe3042c3f8507f8b3e16842a14e4d82de3934170507d89b2180283dc5d3059535ce1798d72a0f3175c16750778bae40a283ac10d0f8137066e08cfc9cd335347f646e58dca39a2839c56b207141c60e18518a0df0a64156506d88fa123c4f8506ba0c62842834c401018d419e17382a106020b7a832c5d71fd9418e247906182223a1282fc047013141761fc8514a05308342a44e858b2640a234ec2f70d390c6633486b1035e0bac69d82dd02c20bcc7428319010e0a0c1294d6d8222164c2a5444f9ada113a82dca0f08f227e282cc5d50a85415e1d48045076137766ee87369c9b05bc72645c58b7a171450c505585ba067c0b74dc185323702829c0871d0941160599044a0a3121c2ee504f835e06ac41e501185de40422a5c54b0bc141362c183149aeb35d42f1504b89ba12aa804d00910dd412682489a1093e20f2824c499093a) (q (ReplayFast.packedGroup 6 0x29ac8a0836b15fe2c1c56f8a6d0016035c136818b1bd129ae0278af515e62bf456e8a6b01ae09b40c58e7e94a32b342a180710002225c224813906ea019431286bd15da0e842ac862f0db6189c31985a30b3e11cc88c8a63236217dc2db81cd016a032407080ed224646841b083dd227646945288e2f14dd46961f3840d091e466a8d0d14106620ce41b583e715fd448e00c804b0422089a7b3c6bd22822b3a576c37515de46b41d88afb01de108c8a083cd16092ba60c790f694c7225c2cf85a308d9225e2db89cb000216d44f8848f13f11e5e06b91228e9f16d42dc889680031d3c35b80710002143409c8acd15a23d9c51a474f800206ec27b83750272167c2d285f90b4612848d0911909c211cc8168ec080031d3c12c87e700e20dd409c85430bee167c2f885a30a2a10543cb83a11cf2291457d8a55162611b41f980cb000206340c8819314e6299c572830b1dad1e5e2fb85f10a2a10543a780c500e20dd409c859f0b461e5c2248a3915da00bc2368ae700ca0fcc31286bd0c9e45041b5914915d20cc453183c709823b5c1858dc48f2f167c2db85a308da272a3a7c1bb0f2e1d3c038850d07551e5e3a681bb0fce16842db874f234a39f473c83d309ca100c2b189cb112616e43b9c11112591d3e3a685f70b3e17c42db85b90b46145423684130ee61d3c0888796a34b1f9c0dd874d0bee168428691a5018e0ffc20183dd2253158c4df474da2521d328d2c021234937162cf85a51b8946a62fb85f1037624760d38518912f24742da85b713a2044444b5151a252167c2d19150918f16d42db88c6911b124c8d445438a8622328d4c49913b5223644691aaa33716d42dc91a8911b466c2aa888ca33716dc2dc84931f4540f624b8814911b16dc4c44543a336153c2da85b9235e150c81e888d237316d42db89e4a07b46d424b85511089223681e892e90cb22340868864a07b16d408688488a8744a42d0859f0b6e168c2a1854908e611b4106827f034a100c09791a7002e0094063806f07620ebc81e8360a35f153c2d0859f235e46e41058548a37346e48dd85b5143146ee2dc91b51256044445251b98aa246aa8dbc24f11e146be8d7919a90db154443651b58b6e46ce2a889e0a363167c2d1812908e2066c0ab51af8a9e01c4894859f0b4611b41d891a71bfe057a8d6c59f0b4611b41fd83b0a35716d42db85b913ca46a649781111151469e2d285f9221544a62cf85a3225146962fb85b7002a02148d1c3dd06c1466e8cd91a18b72467e48c919d8222224a8cdc5b7139520ee24b8830903f039406f83b08fcf17dc2f8841b038214723e2c7e70f8a044440f4795807a37aa3b7c5b70b72224448b811113911d362db85b90f2a1d34088876e905b20b441d8842a33314942b2511f89a23b1a88dc1950d81389e00c8e26a20f039c0e450eda1da00a2800c40322353e260d091068d270c4c12f86929eab17647a6c12b08e5363e26b8f88973b03d40c18d8e96c3131c0b74345866a0ee47aa83448cf32e7433c8b609e7f020c13d911e97d3123c6e04b9d82ee2d825afc17702e22d7a5cdc5a9200100461fa80109733032c0314647830a036c3234b9589a211725c9cf691e7d2dae7a6851496c72d8c0ba817116d52d8e5b1817717d12d665c98b5896b72d6c5ca817317392e465c8817317312e4e5cd817317252d865b4817116c119e60ba8be68cef00dc33b808c8c7319e431c46958ce21a528cbc0f9023946561ff8f50a327115c21d8130a32300b4045518f894e05ba8c6c3f90841462e19b83ed06d946260168060a30f02cc0618420a30b03fc09b50a387f2428a8c0c0172301188e2bf8622a307069409a5181804a0d728bfc07b04b636128bec3d71ccd45ee5b891799f762e7a8bbc3fb084145d61e68420a2e70cdc1f683b8a2e330f415e8c78a2df1aec31d516d8ba63dda8b5c55b1eb121c644f87cd036221c20e7c0e7032e073a19fc33f05b938ae303851c9827036c7154c119822304a7fbcd97048a07aa4b7c0fb1fed21de07381ce90db282c4f0848f1431202626c87fd8ffa06c40d787c48ffb1ff40d6886c8fa71f4c4b78809035a21da3e9c7d3114606ac42147d3836206bc3e94e4186fe390273dc3f707d61402161c05100a60b0a2b7c3c31cf5136e2b784db0c0145a60d18134a0bb138c82e84bea2cf04ac0ae516584fe15da4b0cf8912c20b0a8b1c04b03f545862e885ec9edb16347b6515f89a612fa371c42b08fa1b8c22648d791ae1f7424787da91db237447684910fc5235e24e849711ad3dd62dc8f74a2bb137c0b2865d0dfd0c261848324a2b70a342cc5159888211ca8abc04b21f10d8e1e783628bd3181c2f451558a7214d464d4d538b92354c6b451538ac628728a8cdff08d9369e0ca808101de369a8a7c1c9038e133c1904619866a00fc30c4de9809e37a28a6c5ef0849452e01780f702e2034c0b28a0100c145260c8846321ed451e1f98f60a28b0f9c2328f60a287020c13b80c6a2830fb419b836aa27f03dc0c08164a27b13ec0c38e12a27703ec7e44649805e19226f5c33306f211241a1455f8abe37aa89cc0e507f20f3c04c801b078d3f862648fe0a26f310c15e8c7ca26b035403151338a4a3a32898c58f0a091c7e1fa81d50e3d44be1da8562a25b04446b14427891e109a895c05900ae056a894c05908e5) (ReplayFast.packedGroup 6 0x72469a80c9208a03841e3859907c20d440a2882d109e2d447888b86828b445c0a28b8902962c720a2c145027e2c627ffcfff2196208a7ffc48f1ffd370e1508dc2a37f0c9415082e71d5e0c9c3058d3509e546f62d485b1059941ee164821b064914fe1b4853e9b87370c173907b0ab946ee292855ca0f7182415c907b04360c9a8d8c299223946be1a88b94a35b069c27951ab847615a28d3c0290a5a08fc8d2c3c30ad13bde2d785a7059535c61f481930d951a4e1408ef68d0705dc349466381ea0af4341463787d2034425481650cc6198436886370776001c04542ed85da35c26f2c5750afa10042b44d93877e39b208dc11b1b2637928d0c3f92341468e01880630c4a1a1c76d51a1874245d28cdc421099e10926dec0f11b7907fe15e81fe84833d8c120518d8d9a0eea8a8cf631a9a0b92720c3e71c81448e1f2840c9b7b09d46de510181a6053403050ef84ce08ca004c00906d5428e1bb8e3ea11b14cc1c48a7906e140ae0d18136a0530cd41dc501b84320c92800c0fd21dd3fd60c2825f0d953b866c48ee0969b00340ff46c5969a14e43628d8b1ebd2e3e1e690a2969b14e419983f506e52d065a68b41070633625a6c37706fa2d32476c497093a276a33cc679171d15de2bb823091af33f44aa486385d6218a459ca33062628da427c8d711d91f6e370882a8fab1f543ed8853021a213a3edc109021622ca3eac7db0f7e04443ea4ed986663b62090c18308ca04827b3c0f51b45391603d8e449e77012c1b04e7781963c42528c0490b6e294269dc6cd0771294619c8a50911719040048867801e0daa431cd3b033e0b723f8c1bb0a311f363e6888b021a218a370d01b0fe2219a255c42d0dc212aa278c4f11cee031a778c44906f220325a1c38306ee2d0a670c38d19c112d61e884b523293bb600c802706bd3a2621a908c9b6f08341174b67885611f422647b3885a042c22647af8f6636dc2a887ae96b72d9c5ad47418e82125c3cd4b9397263fd273fc08500fe0f7273bc0bd0172021404091009c8f01fc04185f504a939161328da29c5f0b9c88547b39c8a1eca701ce470acd37ee2e985ec9bd717d48854d9b87da366a5b2c08301020a8469d4b5996ca2d626dbcdb70f6d376e26384c49b6f36dc79d87b29b6f153c2f64daf810a020c2b44b078a9e2c1a585c2ef1d112c1e10685490b5e0b2a57fc12502b52bd6175824504e60b8c0cf80c695db08ec175859904aa038c04c429b853604141574a6b8b42167c2da855d04361532321ca450c862c2a4e7c2450c3923562008e168ee7376c385476f81ce3bc23a7cd2b07b51d362a6855c8ddb16842cf90288c870e0c57d411f81ea047a2a1c5c31b6e41ba28dc6bd0dd913a66fd914084030f3c072918c800b08ec7684001800216dc2dc86f280030004002807102b6057c3a681c3037e469c274851b0a8608043a745438bf217c42ac821b042e33dc193824f04fa395c32182108a37469c2748001000a01c40ad85430bf217c4163832704362b5a274c005000201c40af81c30a8616842cf85f90be216e42d184e905160c9c1798279050215943a7846d09a6146c8cd848f0ee6227228dc5b50b6e27942db8f9d13cd13a6002800100e21d340af815b032e06fc0e1859f0b46031c27483ff08da1d3a274c001000a01c427482270bf217c4193815f037e1d340ad8197018e17dc2cf85a30ede146c262909f1dad1dbe00280710002056c0af81c3037e23541d5804b0e9a065c2d0859f0bf2168c815874f08da04947248d430ac600a41a589be8e9f16dc3b7874f091e272a46ac74d032e031c2d085b71c2a45441fc85630ede1d3c24789ce89d30004002807102be06fc0e1859f0b4a16dc146831f059613a48a888d489d3056c0af874d032e031c3218375027216dc1d584e906a60d2c05f812511ab1dbc46a874e89d31d340cb80c707c6167c2db85a31c0e04dc236900109d20ffc0b78a35005e019453586248c87065c2fb859f0b6e168c00c8023004e025c09b846d22a20ffc8d183aa840301c40af81bf02b6065c2fc85f1235a469c6fc80c704fa0c9a002c0010a86167c2da85b70b462b5c566855d0a620804002815f146a070c776892515a2346c23642018bf217c41008225065d08062cf85b50b6e168c0e1815308e62492000c643000201a457685b706be0ce419885b515ea1574111821d044a14c45438a9b15722b3456781d504ba0fb41008daf06e52bd62a18ad695db2bb4565837915992bb656580010b6e11244c44adf83aa29f612e8200947f18cc7dd4643946a000400281390a86190c2da85b715ae2b2c2ae83590a622b341c38eed00ca2b4431283cd1ecd190e51a80010b6e11241c98988800b150c2da85b7000a00bc01a803d0076291451c8a29145e15741ac8ebd042e088429883d7147628f45188a33147e0fb412e837f0c860dc2000c0710002057a53ccdfb00c9298e53e8a6314f129be35e86b494d337ac7c080648a270f9c289914094c713ec27f8b0894a30f4c1b0481f875e0ec440f889787ae39e2000c07106ea04e42cf85a30002225c8d88a6308e629445668a35005e019431286270d7a36348a08acf14de292c7dc913b14d12946038889723620004528802f006a28a4537c0e1039929460388a51146929b60688e7722812946531807114a2380c1d54a6b8d7a)))) (q (q (ReplayFast.packedGroup 6 0xc4c5e550b588c22f42221c445088540d6791843f2069110e2218028a12706640e64e45831e391271fc51d03361452410c82113912fae1ec8e78880346ac2008e8c940342fc5008e3e85e30bac11d825283eb0bc40fa413d827a2faa32ac18f057a19540ff4ff181063fc281cc4631cc9250e0658010927324e44a68369128524a605980c30849245e49484dd122d393e8498a109333135c26a89989a97352c85a8e989a0b16dc7274cfd99fa341481c513fa27e307c27c8c22a27f13ec6114361808a0d8285ec2c71ea511c621e8470a04b2e1c2ae8cac9c7f00bc069814700bd29e61be8a78944f04fc65149a381e2109240bc45f182a268c2428816800f32bc6178ca3192e001c6214a239446289a53cce3f006629e26eecddd1df5265e60a8833132e126c4f94bdd88c2118c5ee4fd587ba3f541ed4cd3847214b46694f9d847214b40f54f099c8626fa736c48f1e31244e01d81d703dd244620083c6911f3e742bf8f6d0609219639b86b120491f6e03f82508d5f0c5c3578dc88dc31b843ed888f0212244a39dc73b1b6920862b98e6c83a302541a981d08fd33c2485e469583e607dc014428781b20a1c34a81b6893b127441081110fd120a61ba806283d317640f447ef8fde2194085810912211fbe41487d102221fba132c26904ca30d288bc5ab08e541ae4f3906b11554426453892d141a287483189e2928f170c2de8946921f060448741ff84d207fa090c143024141f62e3907c96870e045a14e898b6e3a22376c5590dd9441e0e1815ea0bb131c82e51038b5a440a7e9c0f11fa53f963058fe48e0b106c3824b19899e2c62851c3e721451bae26886eaa1e746d48dc50f1819646225ccc02d1731073e0a981ce86c70fe41b1455f8802157a874c13f2291432e2309146a17f05c489f405b80b6450a38ec5db0e393a4e2648e92912f039444b4f33899a11726fbc3ff2211267e15290f09187005c6fb471d8b7a1c72407c80f1185266e2678f32932326444cf84d913351aa635490f69ebf0b9c85645778aee08ba76cc0e11cf139960c49196969b194c33f8b4d1cc91a16028818f0c89001e0ea8f5d0cfa186c76c8685000e07ba76cc58918d11c36024833907a60d72342c5391ebe1a14363871f0e1a0e045988225195939ce1fc91749a57067c7744b41897634aa59fc37b1db121ce4398b41070e0dfc1bc8b3e90e739cc64a4805899a181c28a47cf8f9e06b40d888728f9f1f3c4024f6f8ab23582351c4d91edd0afe35182be9eef136483d4f458ba23dda2c0c5811e8942ce29190b2a12b135c7b7507b835e2e4a834c35508b141162ad85eea07b438c09b5029899a438c810d18508ad406e2b68d08a00f08341644e91899e3a427ffc54f0bdd3f962669070944715b45114beb80ee013c0658bea9fa70ff42124f818cfa27f6319808c939315a42b1898584f615f2407c80f090e43a2407c80f0916125c4c2480f901a11f4407498793fa42fc4c3882309122722344c07b0d1127be4f78c7c9eeb08fc0f54f5384fa08426bec4d71af93d2e1808f1185423a7a6d3c1bf1b4d3c3e21e8e98807300e41a1916f01153bce39b86048a8b3bdc2a24e5d89063eaa6e1d03d1311369e149832e9b4710ac2e08f0e9b37060c0da4d958292304a6bdc1491c45243e0a3914a904f03b48a743f187e240a23f6c0b51cb91f363e68827021604443f64827904e04244874d658c163d2a250c3f309f611841b5851b0941029e35f862706d6029c0304d459f020d1a69ac3ef09f6137a324c0f70c9134361be8cf39ce24502675c07d1b35337605880b90399308610290ce97cb3434239429d853a3dd484a4bc1839630225c6c5d5041a35ec09585b108e509562b4825508023d4a5c3cf8f1fc92d46038855904612c662cf8d3693a308ec485c2eb04a9221e8378d652071217e09382a12041213e1ab8fcc87c317cc1f04811841a401a3e0c04302b51cee2de8a088e0b070428b449d893a221c084890a893b042c086885e87a33f4c1e88497093a2722276c08500b609fc83444ab810a0ffc77943d19fa60f444f941d1882a07421e8cfd30922274213bc277028a0b24255827707a20512225c2e7065109de1648277089612ae30582e704320c9a225c27707a30b2480d8195220d09de42782b9076a0b2402d91bd0e0a0f4422c844b0c160b9c768829f065209dc6d383af0dba20644088817101e20343e087e509ba11f408884aa889746f41e884590e0a213c15c82bb089620b439d84ed02fe065458c8b1d9ffe2104414847910652c665a88be519ba2f046788c2101ea034c6ca473b87c610041fc83a90dba43cc39d8b5117ca33346798bc119d603d40c7826d01ae368a276c2c900b63b4413b914305260cb41928e7d1b4e05bc1f08025078d112e0d084ec87a31c14427844b07a11c161508eae889713bc164805b237a182c7e1844b099e3aa428e81a107fe07148a18ed0889713bc7a891950762030c7548d4516c10f46277884f057205841da82bb07a23d448ca83b10dba0f8c40c8811102e204c39d880f105a30548648b8d0e0a3bbc6758b5117ca061413680d71ecd0f462778341109e0ae40b083b5237a0f4422b8fdd07621b74408880d21e6112a427c2c900b6370c1ba82a11d5e0b342e9907b032a085c10e82090436369c196816f004a0b9c8df83270c16) (q (ReplayFast.packedGroup 6 0x2572091c14f038a048c2aa8b8d102a08ac0d58f210aaa26b42de8dc31bbd0ade0968a2484571544452855510f607160a785d90f5e153c10690d120ee20441038525222640cc0148dbf00d609d41d7804b0455053e2a8814f143615440a789f5114a176c5c38123056e0b4c422848b038a188450141c58aa20b4c26381c51d4624aa0e2c55113ea2114245860b0b821ebc88e82970602419c173816b02da25bc194832705a246f40e2905d1bf10b4e3d7854f038601c40ae812705a6104c6b042d3860e0a2c8c442b78b8215444b882b7108a122c0d58dde856f15444b885db170e048c15b8a0309ba0b4c495900f13c20ecc2d48454876701c43d7854f10be112c104820508260ecc1aa860599f63f0a225c22f1fda0a0c17983151ed235e215bc551056e24ac169cfe311dd0ade2ed8b870aa2403c4f08ec31a790ace0e2829306490a76180844a83f3122c23e8824829f230c2eb8555029e224c4ca896513f608342de8865106206ac47081f905e60c5c2bf90da83f30a8415b82d2829f175c2aa814f135a0834159829d133a07e40b082a1118a3a744d442b38aaa25742ed89ad226e0a8415982f305a6231415bc96f1ec50a76106854f2206155443d87af053a24148078eb713110a762eb820d054a16e415b829c83f315fc777414f8246053c0fc860512ee20044b3848b0c4313743114605829e048c0fc820d0b82175c310848b109620e426e860505420b4c4b78f630fbd18867d587250d6218841798b068c430acc18b88ab0356212a2a2c2ab0de63a120fcd0d1041a175c3d7854f00e20a946db822d0d2a07e414a90d90e0907e62eb8544829f08342eb886503f2188475b890d12c62094379888913ce06ac2458d0121420acc391829705e6196c1698117029d1886223847d0de61882432d0d1041a175c3d7854f00e236dc11682a50d2a057c689854584e609d42a242a5854a443a302c2f310ca1812832c5b72116387a583c5d7160d3f7e7218d3c856735ac39286b11a0e161c18a4123856643f42a88a0b118607e409148c386024192091c551141625a4493820d0bae434444e82a1059e048c41e81cb035604245cb41238f5e153c0388123045a1a5447542b38aa20acc7f181f911dd0ace2a882b306023b4483288ef04762dba159c55105663f7c2ed82e9970e46bc69e42b3841a176c2a7860d216e23c4884914b137d07e615981f91fc60ba415087af0a9e175c10682cf1186149c858499f933e43d2893c58b0afe1caa15bc1f9056d43f62aa89a088ab115469e4fdf9fbe278285bc52521613f7e49590631149269e17591268f1f10fc7ef463d8c7a465c4628b870f1e0b9c1468981135208ec2cc91330a4a15a414881f70ae20f0449ec303215d18f68cb863d118a241449e871b0d3624ec14c82ad03da456c4d4463d935a24f446287191a0626a411d90fd0c7a42dc4d350fd847644cc2b590fd0c79465e49d89ad232e257484ec58d0afe42728cbc95d05ee34242b5856d232b269c4d4913311892e7609d8b9c8c3f34242c1861ea313070c192447189c211c28bac4cf0a39264e4c884d709ba264a8b7c4cd1a6d3cd63058f34a0e3182c2709070927b177c6e485c31279455e2b88573018d05ee0bd84b0a29f33ec22b514b85d634126efc58d1bbd398605a8e60851f0a2414780c69a2f02d468b514981ae39d28a3c1970269450e05b80c3038d44de4d588150916265283ac7e520e937f61498dfc999b038c04e405780ae33327f8c0571fe1245e02b8916944b015c512444380ae110a81ac05720691a5602b86949ebf015c7af4d2b80ae34aa255c0570955149e02b85269fbf015c7ef429d80ae0a726d4c0571b513b8602b8ee0a257015c8ab4dbd80ae36f2349c0570d252bd602b8af49997015c66544f180ae13c26fec0571bf93cfe02b8f3ea15f015c857433f80ae0cfa87cc05721f10c0e02b8302a1af015c86b50e780ae439a854c057215142b602b90ac9e8f015c7a34da580ae369277ac0571de93ba602b8ee89df3015c77c4e7d80ae39f26ffc0571bfd392602b8e489c97015c7254e0180ae3802063c057018d104e02b84128053015c0144cfb80ae33ea3f2c11102161f92166c96f0599445e4cb8e8ca0030d5c8005091847642448d5456fa22e0b642b75117878646942b385251c71130e74c85ad09960f0c8d282d90985400602b835d0ade05b48d34e0f8b66265e02b8e0e902f205c4cb411b81aa046a4a1d00102611cf613589428e3f0ccc38f40598c16070c1944057a256016402b81450e7942ce64b8c430a7232ba805c5b1222d396626c8caa99a30f9c1b54165894e0592372c2990dc931466688c510a6e331a051c0a300c133be89b8bd48c433eac3108b6699db11946214cc38a4242ca5efccc317bd2d3e11f82e2968710dc67f48a3842e1d3244ccb4f16862d22448c899112213744514ce59cb2399a490c2eb049d245e040900a922b245448b892096e733945bc80dd16e5339606780d118cd24964928cac99c3281c26b8a0e984b309427f8cee99bf0bac12b488b86f63382005ccdf19ca0ddc67640099116002c0044e4581ea3912876c2eb05b928962ec84731f1616c451249478b82251a666ccfb08b5289651290ec963b0f4458e4cc39986119c2318cc09987330c2328ccc979b11242504347889200f41a34bcb979a) (ReplayFast.packedGroup 6 0x21d62929058900f25b440381b11141201e403896d10e9452e87d8ec103460b7a8a4c2dd061e0b8e16e819f05c5210620184f48fa321043e850ffa3623f0a823cf731039407e8c18135032e14624ddc52d13753a5e87f82949a4b3ce47e14ce3a1f2349266dc3690912325a66bd0eb2025312e8bb8518937726ec4cb4143995a30340a18bd896472c8c8cb8c0097bb031482349df8a6a14cc62549d98aae407a4e9c03122910e4605a80b70af90afe2e48603057e1cca005c00b07222f7466d837f19ad222e4ef89d31d2e2762005c00b111633641c08cd497bb0e2c1bc8ce284e32f7463f422d846209c411649bb810602ec8a549839376260a8dac5f31ab1456e8ad8a2092db06b40d5896ca36316b46d78cfa908321040d78806a34f133c7754fa19f42332459d83831981465e1be8c029ed303147b4519181d2095a8aec0c101660a52401cddf1005456e2a88a1a97ef06445fb504389d6410a8a5c52b134a02fc2be51378b4e2d2a15cc55b05710f061e08568a2630ffc2b3511d824623ca852c4971085400e80184c0a087271c6554141966a30340a08bd8944b289482190a49f4b0d341d74b4b9bca23c25a3cbd318f60af46204b3d8baa149c2a6463781ee18da44cc4a916951e3e5a38fa5167a2262384c5250e121e3c01451139ea22722744c5251d11444611e89168fb31f6446e84950fc5443e012835e83d707ac7f8854ca21717cc22b5109a0ce0c04881c96f05913ea67d08fa89037102440d4c15a2062c92419d025102f205c60a8832938f271c51050af89d642ba86dc80f20493eb67d690da8a6f442429a85371939442661e85331891019e06b80669f53325c7d48b30a20730f41c18c409bcb37942b250af932232aa4d2c5650ace02144cb49998196034c5b4499398fe2f5c15e8c4489c313841944991932626444cc89a49f3700bc0168b5691333e947cd439b87f614621c6d0af11320e6c1c68b2893e727e450384dd144120ce4f9849b090220ca4f9c841091227ca7d0cfa1165e0dfc5954fa1870e3e8253ec1d51f0229f286dd0db19153df67be8ca48883110449650df993a312429b8cb4a1b72cc41be8c96a15f329c5978395191111c62ec812b08e140fe81f8962a0c3127c2438830a07f11f44b24edf9dbe149c665472f892641820fac95111e207d44968299137e170c10589731b6a1cbc453811113c51cbe2e1820b0bbe1c64350892d0532150c0f684d1235e3a94453872f1f862e541ab85b105d6442c81f472f8b86082c2ef87230df21c646818a0d0e5e06bc898831aa157123c28250999db2057a82ec9e708fa27ea183d05d060d1cbe39789f109322652397c48713421cbc4d6507591fe21bc89689629b5b12ec0d08daca09f160c86f503f99f616c4827823703fa40fc87648bf835a22fa42eccf7044d1f963f2907510b909c6138821084830904172509191263c94418504f99f608dc7b2500998122c36586904f201225a2846c55920ed3fd606591909c83036c72046eb85d6424221cc4390dd537d602a8df484ab09542b2466380a6198a675c05519d53b4e1fa908c95eb01fc57a433fa1560cfa72ac18d22b934360198d0c9bdb170c8d84d35830e34d2324c14b0c91373e06c8ff48c6f063431b401184d6004230cc07d0c31353e85590ae96df1bcc5d74b0d90de1f2c0d8889c9057024c586457f8baa10d472a457b8926127c415454780e21382272c24b1da5138680981a302b9082e105844183ea23c2105c92d0afe4264105834b899a11741a889be8417082c5b7433b8c16373a105d1030de6442409191030afe436c84c87af0a9e07e41d483b10baa0cec1a5804500de081c0148441206e11cc27284e109ce40b42bd80c70416151c6f68d4ea2133a144f151038a9e426486d8d608e571cac703c9e308fa27da395c9e320c2229a2c5c43d09c240da1b0c60b0386266a19dce070762175419d83608aff426486989bf1c8628342c5857f0e552d9e0888b66a19b0bbc1468f348e57287c39589f686a717543d7854f219a081c1a583530052049481a50fda0c621aa86dd0db213246bc4df484b90961fdc17b8800a1b742648698415137d43660918940a1a7176c8844d33833e34ca85bc029069a015a19dc33b1ca941b667b824e940312a45004705a0da1c126a3c9e7092e212a476c8ed1a8d42c60d381a308dd24f6173893c8c7b176c31e50a5941213544fd50658b7a180a82ec4870926272a795c5c305323caa817cf9112a93fb624f849310493f7e06090a49ed302dc14a4e4f8882393a221c443097d3b3619485191c961472761c0b5018a108a759c1bb02a93a8e093830d0591241e15689069c9f17648884ddf90e206ac0d7883e9b872cc45d78147181136fe26a8a14907702dc06181cc83f307e441d89ca9b6f06a47664d47907a123c4124d41898e17f2583c8b511b2418c4754a259c9e27fa448c5ad097d21965a18d40908b042444848119d661cc2382d0d313b5188e185830d018d188626884570917134467d835708b9115627981a10989112e2d6845687670a847f682cd22a10c1e4ca847d13110b4e2de84d71a8d0b4623e848b105508ae21b9064838b069c063414f85420c0481790668247053c2ed822b02462e1c0e28fdf0aa221144f0810b092e2eba0e2c123029e176c88c8b86824715540e281231186))) (q (q (ReplayFast.packedGroup 6 0x15e71888cc809b013402b40ff9f023ec202ed10901fe01740de83010412048c0a8821b03f232b2104c60b16160ae43f788e5175d0546091860b16160acc1048309065a031c0a8831b042e46e20a8c60b1616475447840ff80ba06f42668fc31e6616a421d835521ea42da02ec1bd05720d4458e8baf01fe054402e828d044a4474656415185722c742ac82cc80bb06f415c8351163a2ebc07f805d101e054415c8b1d05e60ae43f786e10dc6341a0a8cad3106e0cb419282c91dee06a408b896f032e400c4a184eb208616ec65581230bba20b4391865b02a1203e0de82b906a22c745d780ff043a0b361668cac86a306f407f806f05720d44268829d043e203a1a8c5b700d6453c102883708ad0a7669f814481ff442407f821b037a0ae414e8b1d195a2ebc166c1230fdd0a7607f8213037a0ae4833830105ce0b344b785a920ce446c14e8f730be6116c1a8831b109120de2d4899e81ff0c0407f41458be63c2a07fc1bd057203fc41b8b1d18fa31a45ea818f17aa2cc415d8145175e3b9c07a8f06906f20dc0de413d990231b459a8c9b19622dfc5ec8bb304be0fcc0c9813c906f03fc8de832d08ad03fe196832505720dd44b78197026203fc80184eb12b62c746558c7d18d22cc45fa8baf032620b448a80d504be01e4017810d1bd220dc1f783e91115256e1968325032e464a0dec3010379203e18d89c0837b3604305829d1b0206f440785d7041a401c4ad8130901f36040de82b31ab6203c0398017026246f47e190da901f36040de8d5b208240942ae8b87101e2b5c2668320a083182c585832d20820b24113813120a3008c00b81faa0830814812855d101e08c48b1845c9b6f30f41f98c449b03356c40b88c320492d6e0918d088dc71b842b687cc83b3014c0ec46898f5e1e843cd87b70dc61eea131c5c120a107660ec82630d112d6626b8db69037206c5ad837916b116066c084830b013c6626590409acf3ae46b38f1884a31a5412851e387fa27228f0cb431f8517a62e985e8a3bf011c7a74ecb89b214062808ecb1c6d40162469004859b0a8416682dea3bb26b426b899ca3b322ac8ec8930a3b715b450f51d98222279a669d0f907b90a8e1518cd2a3af25bc80151d5816e0efc2088fd4a3a3174c2da899f8b5a16c44cf48b192de22c48e851d39c620d7422c46a388121a8a408c81120f93ace1508e8a9ca70e447294127824e3aca8e8c4c923a1334e0f98cd2a3a310dc80151cf9d320f0c4504dd982e23762610c2a318411f1e15087c6909f16dc21b884f05423b7a8e6c09500ad0c260de830896a70054010835f16a51536140854c8fb7020c3ed50f580460a8c10290f4a39701141af50598a4a4162897c5250ab241668ab9058a03345a464042558a5a0952710c1fb03ba3882450c8a10ac52fde3b98b7a97872cd43b98b7e9033206480c418d83ba089a0c4c18917ee2f0a0c4c189031a2f5a829cf5907bd40067ed8565047e00a2349c6931e8e1592627ccc50a72313a7d2c2eb047627442b983c11f4910e621c843720023ac27d2c2a90d292746175823b0b3227441e0807f012a42a46a78bdd01c5387e0f68d729a6f27446b9809521510a462678f291a6e16942d0829090bb01c414682ef049e2d4442e4b939b1e44bc7a044c3878646ac37585ad09850a4611d8e8b08020a441814573847644cc2b9914895ff16dc21a8fa515fe17540f09069005122461da8f4086370a7c48489c31726048c8e4895f110222444dc82a1063623325c9d1c912be220444889b9127e270c83189af20f6135c75b89b691230a7c48489c32392257c4408b93127e22444df4b93a0a60bdc0888e1f135e26cc75b89b709ba43240b88b92a0a742747cb4e1f82223c844d74aed854e387a18dc1af05d616f46e486af06361c6c17982830cce3d8c12b816120a5224615088cd13a22bb474e8e8b0b32038c00b819f02de2d8420084e3078a22426b9ce8b1ae61662665c5251995215e0918856a39323341468599137d471614f89089aeb070c30580711ae93dd60388f74a27f471440e4f7581d6108270fc52d1ee92bd615e8af4878314ac1e048658b6221926efc29f1c3d198e01d86628adf0c446ef44c38ade130a351c5c70d452d36269913e95eb09a45a640e381c62bd28e3c4930b25471684089aea387211c84089e2a38346ac20083c6a2df16dc8b751bf9f1213ca4d3c2f30ad6269a221d0f908850e6e1cd851ca25f15ac89747c7840a3dd224ec49d0f8d440e2ec9102a3731f545d94fe182563e2a465c12b02b122c60d28fe082f305e44658111116146c64058ca2a32f0e8428a4ff988120b4a2c9c1110b263fe42ee4e518c16146419281a709e935d62708cd70bf61462385cd75225918e61e191aa83df00dc59881ef0c721c2a3b9c7731ca10a1e12f8313050d42962fd82569f0f057c0ad8197026d263e1e18f8713920e441fe8fd48cef19dc6344819891e42922bdc57b131e125c40c4d418c163502354c1910d51431605990c484ab08e412a452f9b1214ba8bbc8f311d6123c46c4345807a0d12431c86302dd14be0f0852e89cb011c272505b882614725c8d05b13c92d8e50788a9035e25d25abc0b100e5206e5b18b9116ad202e40d880aa207440c16f41b19ee61f7a0d5c1b1035525b62e089fa9143100c4e448578aa2253a0d5c1ab10ad) (ReplayFast.packedGroup 6 0x310c3f28bfb0272051c0398b9f002e0a7c09f838d1792127c0cb81311fe61fba43fcb9f18861f945fd813f1a3e2f22413cfcf0c391b06360813910fa2e7c14f8f591cce46bc37946c18d822f24621813f173d1b0636081390fca208e5fd81970262007409a8147053e01740e346c18d82208c3f28bfb032e04e487d812f004a005c0a388271ebe071a413c197025e007418f8bdd1df11b064118b9f0fca2fec0cb8139028e2a6c36081c71fe63c8417687ef0246311c11088270635208e61b887f187604e40a3887d1fa2208a444c377187921fe5b8888918851f965cf814918851b562c88c36828f051c62086d507ce30f236ac87f16e2310c36a8b2501c22fec0a38c4109fe1f9406488b11c6a4402458c6d5164a00bc5cf48899d2a30f243fc6d5164a1f9473b86d510fb2c94621814b173d1b5661e81471882039c5fd80df16e2310c72086d50c6645e2411c591188d200e2308c428fcb051c39ecc410e3b310c353c37f18791a9661b8589189117fe0bb8d992249051e0758b25028e160e621856f870e30f20a3c14701d62c940728e7716e1051e0758b2501de051c5fd456185b230d20a3c147173d141e41181af0f8512de52e85fc88eb0a7c486438d8fca203443c810912010c8e2b7880285ff0e6470c42fd8436001a159cfe71bee159a0d6c1ad116109de1e684ef1d6e0d62138c0d31c4908f644489411bda2432101c27117bd07ee45a892d11fe3eac39286b103ca23f409181fb0b06222c68441fb916a24b4445831483cb413c67e41c989b2449c2c041c58082141c1268da082f30fec0e2414f840607948a4413d853e24c2021c4a709d500ae07b84a91ca900162ff86e1175d000e15082e7060238bc14f8003000a016402e85d91cc6053a002c2a11c5e000c461829f1da208f411f800520ce0c0413b8325065a0acc17e91c9024605e42b181fb22c6169c77b813d0056010c0a782171bfe129c6508ca71766323c656838d08923d5a0bcc123064a06540d4832d053e15ac1c881c91d3e1c742ef87191a060bfc2ef871b0cce0584469832302f221fc26c887c86472d0c22b42ff8c02234a17ec30104ee0c94002832d0566356c46842b380060a8471788c31da208f400282b30ac6169c09e814f1bfe3efc0708fd4856705441c88fd484ef00146ad88f304ee0a4c00182e7054238bc4618ed1047a0014833830102460acc7c484751c020bf425b8fd5199a4724109821f0442311c36e8b35196a326c39e8b7e85fb40b475784ea8567048c83383011962088410d831b05920acc816427780060b9c15088c31da208f483383011ab6134c13b82130442256c1648b9b1dee3a7c81684bf1d2617cc2b1832902a20bf40918d61124909de269800520ce0c0413b8195223604e417e812306360acc816816f0592005c10d82191e9e2f0a159c00311860aca17ec2a10602419c88d8e9f09a6000c46180051ab6271c46882b3899604f431c427789a60a4c00182e711863b4411e800506020ca42f9813d0ac605447ea91c8827b16b42d384bf029d000e4618ed1000a419c1808d5b062215842af82770be6182c7ee813d05660c8c17e800305660a847179067060225ba001c2bb043608644798123063632d46408c0d166a263c0c982ff01a640b4353814100062f6217ec2bb18fe32cc6188c0b030a09b417e86a50c5219fc7d88c45043608646588b331f1e00c486e42b3827a419c1508e2f053e3b4411e8301064a0acc757805d037e245c1df91c8827b419c1508e2f04ee182c7ee829f1da208f400283011ab6267c19291df05660b247578217042a01740df8917077e04f409188d0856709dc30585f30be23b442b082a1047a419c8168f1d097a0f1415981bf122d267e1508e2f20ce0c04109896f92b60b24751902d078a37f213bc30105ce0ca48338327054238bc0ca8dfd078a40b416482770432056a4adc30105ce0a84881909e887710ec71849438386051419d4915834e3ba2472c4cf0a311c0e21784dd0e0522c62488d66855f1a6c36f82af0b364212445c2f31d6510ee21d85ad172a0d5c8004015802a2d5a438d0a905c9219e070905e8e2714e41fa8712908b015403e83ed1b6520ce12e8fb0902f11cc237843d1a7115be09c88710ade06b44b5480f965a2ccc2548b1e9017077414f81fa8c73132c31c898e8fff3a742d791aa8ffb11e426c842b20fa11a439887350dbe1be47bf8f1e8feb161c5fe471587ca1c5232dc02f1ce9177632786bd08ce0fcc4338fc48917270c49f82f712bd0d4642187f505ee1ffa184c7fd105d0b368868f628573005c88740ff84ba03fa159c19723ad07e612b88cc809b01340fc881720862ebc75b87ee83f3174c8e88d590be6115c4c38b6e82370894111825680af1344466404d80ae08344198dfb009a017410b821b043a072c20e811b130e370c8d8411b839607e4458811b056507e60e5841d09d607e415c899116662ec40a38c0a809b08344198dfb00ba072c02689872011013610b821d040a134416691cd00990b36102835719f638c215cc4eb03963e4c5de87d305722454416880910890ae67be8b3285673dcc40a405780ae261c3ea8bae823710745de82bb1f263dcc4058b2f18ce30b45e980f50306046a02bc057119a0814245420986ae2e520fcc4eb083a202c4168ca4837b159c0a8c3fd0af9)) (q (ReplayFast.packedGroup 6 0x174592805f188e1ebc7248e4b1892161c61b405f8746069c0a383fb1dd230d41118225184e30dc0eb8b9f028e1a347068b7080bb310c2b780d3173e00bc0238c432202189c31988971cde2dc2023cc43188a002461f8b9f08ba051c620800d01b613fc5b8807f1c9231240238b25005e1c541cc910118761894317858900921a1c36d8c3710fa026c2728c35184e075c8774047988a31040068b71028e01fc7248c49008e08942c28c46808f00345b88c451882051c03f8e490d4900365cf81770019010622a84ea8037129c1e5400980122dc40238041003631146218b9f028e30f42308099079e0f4c6208c3b214629bc3ca4047803631140048b7118860ed4592805f015603546208c37079e139461e8387006b11845cf845d112e0c6c61d84490a36432a00dcb9f00122dc4621845d00360f3c1e98c41187600d459287970c4e19d43ca8c3c806b006c0048b7107a630ec1e78c41188602145cf8c3d0f2a1ad435c86bd0dae45148518e411792117c5fd81a502a60174694401b80122dc40a3809d173e028461d803d07fe00d45f780f700f200245b88c43028e040400d8041008e0f1c1e48b25184e129c0278393121e2fec2558259046a30d40eb82330d16185c1998c3c820300245b8814701310286004899f16e1027e00b82a91d3a025a01ac00916e202140a380351882027c62283ff0342031c7e48017004a040404b8b411d16392413986a4813f027c0048b71076a00d462080ab18862e7c22e8e6707a630ec5ca8449071621e403887c2813f00245b883b5006a31040558c4309f20fa45cf8e6707a630ec01e84490716027c20686d70d720d2204fc0351882310c0048b71076a02ac73383d318760e2c5cf803d0c3a13e41f4816108ba028404f80db01ba2fec61b84df048a365c5e48c35184e118c0eb86a9086605ea055cb2501ae017a01ac00916e20ed40a38a9b079e00d462280ab0972399c7f48b2500be03540698c3717f60c84126850b1ff902ae004913916e100d625d91388013310c5cf803500122fec066817706e2003462280ab17de12ec2778c3b089244ec5e48b9d09ee3f72055c00917f62e7c0bb800d188603dc0c089250c9635ec4808c3b0cda13bc32e81648013310c22e80ab164a30f41c390f1001225bc5f7400981562c9422e8c43187a0e1c87886270cea0ed415a8c45173e12ec00484ef18760ccc1a34009876a02ac15a8c4509762c946218c3d070e0ffc0658c41227634b40048bc88157310c61e80ab18760d6c620837f02e902ae61e8c43015604c45e48b9f06f213a40ba8d1b188904c66218b9f08ba051c0cb815300e6005c022813118763ab477840ab987a310c5cf845d06ea05d41ad83a71876311c22480ab1792054c2848c4508c2432c35f86c31b1a1adc7dc84a517de048c87d45098a1a347a055cc3d06662e7c22e84650a123d8405590f70ca219d41a34509889200d47bc86be89d343a469890ca82eb30f46218b9f08ba310400680d102ea2fbc26f8bc90012142462284f909d1142625d83ff1a59002623283e708ba051c54d84f709d23114255850f0a120964004818f0bfa0b5461c44e987ce177436944df832a44ec6948d1f01f62d8475443a5889220921b8cb9f006a310c22e80cd030e05dc27d8e3c856b2c94065805f988630fc5cf8b25005e117402f8c41073213e41f481159c6a018202fcc43164a051c1fc805f084611741e783cd16e230ec1c98e7680bf310c5cf8b25005e117402f86250d7a193c37e90e91792045461d90cb1879045627b8c43164a13bc25384d3010a2e7c017845d028e46846238c3d1b6e118476984df1892064c70a8c3881172e7c017845d07f230fc61e838708c200e62748060801f13341ac400d811600346208223007100366138b9f001e003462080d1006a38ca045cb2508ba1ca2007cc41173e00d422e8c430d4e003c3888b2480731b54623400f988230f41f3800f188600e435380d1173e00d422e8147011618d431d8db10c961b6c08a840d1c82111c27c847917f631141b884ab056a0e9462385910a6e09d461b42b58d26265201ccc43188203445cf803508ba022c31a864b022a1a9c5cf80351882310c61f80d1011618ec36d83e5081a11e45368c3c801f310461d8889188230ec22e8b9f18860ad431a864b01a21124711800f0071267e0a38e788d273af45b880d10e3a0ce461e83e7173e051c022807318861a4c0a98bfb1f763754720469388be30f4042845d028e2f242378f8b02b20ffc255825900123bfc0c78bef18721a4c5a0498f86fe310a4b7c6270c662e7c0ba8ff492b72e7c8928a3f0ca124065cf817101ee117462189011c462c941ad8c3a924b2e7c32f8e1086b70ce402283a306b524065cf81811b2a31040698649187613bc61e84a7070e243a0d9c0d90365234e86590c11c450a1e22e828691a32e7c22e81a5033606845e48bfb17de05c46cd47158f2e379c38a48b18066440243ec3d310f904760c18d9b08ca0474335487f84b2031a1b5c89716e1047635e864f06d6003c08e487da24630fa36ac21f0da9146e28d84a48fcb0e1c360c4e921e1117622e887c80bb0a7c02e813488bb1b0462081391a2a1f945fd887f0a2211743608c410fca2fec43f850d188a310c09c8d15187622c41ba8c3d0666432c35f867511870d1c5cf48b190fe) (ReplayFast.packedGroup 6 0x310c2308c4508be00345fd802b001230fc1f684f70a1a31041bf8047164a054c01e4047973e117401780d7022900f60068822805730f45e48ced187a002461f833707da00ac69d86508057002461f8c3d179200f419b83ed06e600ac5cf80f500aa01f422e81471f8a39945748c4517de30e40408e490a6e311c1118c2700760ee4367861703ae158201ec009187e0cdc1f68d3b0d7d00ae5e48c3d001230fc5cf845d164a00bc01e804700564502023c583164900f65e48ced187900ae36186c71a5e18bc05190f6801b0284023802b1882036c0048c3f07de061c03e800d007a36ca006c05d1792003401ec02b188230f44c78009187e0cdc6d8802b18820264668400d805600345b8803d1876012403f8047188213f406d818709a600245cf845d028e19bc0da81b702e20a1404b8beb17de30dc122824b01f640b42218f65097d0176015800d16e200f461d8b9f00ba30dc02f86510c363f5c6cb8c351226309a02fcb9f01ea011c22e8fc5187901765cf80f5008e00ac62084fd01b6061c22e8285036e19bc61e86531f8900f602e802b001a2dc40238c4109fa002461f83ef030e2e7c22e83350e2a2c94444829f007a0d0406d840d0dae1b6435c8671068606d40888ce51205017661e8375001230fc19b80470056310427e80db07de103436b80991b623342015c08b001230fc0158c3b008e0fbc0c3807d173e310c02e8b2501362fbc04e84a7014a40b402f40a5801230fc0158c3b008e2e7c224833508ba0dd42508c3c813b310c0048c3f008e00ac61d83ef066a02ac69a918d0dfd026e07b8171095235ec7db90be8133200c023408b8116011c4018c3c81170294015808b164a02645928c3b008e06a45cf845d1886057c27d84490726204c799880c81332e7c0158c3b007a011c22e837500c218ac35b8c4309f63b92045c009187e00ac61d8335008e2e7c22e808b06ea30f45e68c428117022c5e48b9f013203dc5f7819d023902660458bc9013230dc10f8c27015202940158c3b008e061c0048c3f173e11740a3809b186a099413381d71872312430c8e151fa619c4040807f09ee2d7c0da409b81162f2404c8c37005630ec0238b9f08ba30f404d88d31885026e5cf8177139e2dc204cc14704be096c1308c39186a31240418e148117002461f802b18760cd45cf804707de449432886cd00120ee461f402b80562f245cf804718a64494329866f0132117404580a51b3613dc04d837512b62dc41eb841c8117011c0158bc918a62e7c07a8009187e0fbc0c3807d08ba0274320402b813200ac592810117de02040ce808b18850476040814704b2031c1fe8c4904da099c2b08c388117034c0278009187e011c1f7818700fa11740a384fb011621fc1384101964a2e7c0048c3f1402011a015c099001230fc02383ef173e310c27d80ab020200ac5f74101810230f40238c4309f6026c04c8009187e0fbc0c3807d08ba051c02a8385188e089461b80d9050e389461c82611c2a3122055c4611879026e6218099008e061c22e84fb013606d404ec0cd06d5026e336863322f62e7c0238187013213ec04d917d1649026e01791011b72384a04ccb9f02ee0daa023c009187e011c1f68c3c80bf2e7c6218449035211745e4815901ea3d645b68b70808f026439e805f1892310c04c856f164a04040238c39030a31140d48009187e01f40a3809b187634540ac81a51fe230f41328055070a19146238697044a02aa04dcc43013a026602f8c49008e30e40c28c43188a002461f807d173e051c04c8b25005e034c880809b0c4e18ac12f82650c6619c461b8ff122f223440d08b7109fe2fbc1228c4102e219246f88c3a8133017c62480471872310c62281a9001230fc5cf81470202028404c82651fe206840d28bef02b203dc0b8811d1a2a30ec19a8d7b068e1aec326411d973e311402f8c49028e011c61c8101014202641328ff103422fbc0b881a51792310c22e8c4109fe047461e4101988a100c62181a9173e117454d80db019a03646208b71186e01fc6de81a502b2225c0e28f5918763c048d783a48133311402f8c490806011c61c81851886002461f807d173e051c31f86450c661a5c8bc8b7100fe02640b88bef0342031c13a80ab9c1630da04cc185001230fc03e86cb0cd636cc35c845d1c4a06cc60984f7186e31047e983a3013230ea04dc04f02c9017e02f8b71173e03340238c3904da06140048c3f00fa30f402a809a80bf017c61d80ab0e3a04020b2cd83220102ae02f8c3b008e30e41368c43187a01540558101912e3102055c009187e01f40a380db09fe191c36d887d1cf1017e02f80a180aa30f202fcc4300be02761bc8c3c813728fc31f405f801230fc03e8c43008e30e40c2826d00ba2c9402f80d9186e089462380990d6a1af459f8c3c8133002461f83351185017e0048c3f00fa06141368335173e112401e8db30d720d0a02ec04f0726034c6c188b0808f310c0048c3f173e017461d803d08920cd40238b25072635144584047973e310c02e8c3b0892311422e8147008e31246938e4916e202045b680f717dd011e5cf805d187600f462281a7028e011c1fd8ee9186a06a4133805f1c96020403f8bef0cf22dc439c867a80bf002461f8c35187630dc02f8223184e3b6c34786d107e1017e61b8587188d01766228147008e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a842d48fc3021601b4379410b8c1235642d48fc3020e16ac7508b190faa18246ac8b190b523f0c7868d5b03863cdc8838ed70c3a19e4429406d8c1234742ad81c3220e01b411281451896250a083c1070c1235642d58ea1088e4762083c371020e18246ac85ab1d423c346ad886102161fac0e191071e6e433476b811286e3041c088810d0f96182468e9107044a0b9c79a41078c1235642d58ea1020e0dc43048f0d12310dc608386091e1a4672089c61d0cf1041e21586091ab216ac750856d020e249c23c87fd09b242ec3f584690e6a045c37c8ecf02b1041e1b886091ab216ec088810702260a6444e856d085611e426c90bb05222044234873100a216743aa8cc286e3356c1b886091ab216ac75080aa86e30dc46ad894086e318246ac85a91ab638c449f40ab815623f21b5c6091ab6017c194434b8f1e07ea1a4c9f7090e0d24703834b13510d264fb848314190d1e0fd8499211e07ea1a1d1b313c906ae0d587bf0fae06bc3ee41ab835622fc42843358a0e1fea190c04b1bbd0a46240829085db008c00e8621057101362ed916d00990ade6ec8502856b048c2ef42ab9d4a17cc2f5429188123b2a0d9c185036500ae00b802a835b042c0d64287899e4752142d16f052109d629687c684e3000c7344267872622c2131c55504c509962b88d9283d714a40f542619d9a0cba12dc43f08e5093629289ba84970dd43ec4233824637220fdc23312ba08f449d824b047a07ec49d424b9ab626aa11ec23312ba0b9c12582bb0c7a26ac4628981047a3c648ee89a084970a7c48289ad0b9221ec1258989225a1a644628d03135235a44d38600849708cc4ae82bb0c7a26ac173911f130108ce12589a1046624ec14f887b120a26b483d869d23ba3adc7d1424b846618f44d588c505d608f68d38980846708f44628981135226b415082eb09863acc11d8e9d05c6267415982f3046605844d590c90ba626548168cff08ed08f6462898103f60bac8d389aa83f70a840fd8233935a048c2de85df0e32340c1798d091df615ac8ca41fb918a3a2c4d441e5929a285417b896a838b16fc7f741b58c463aca0bac11113b505c62aa854282cb291457d837d15dd051e3f188b9021a2372098c38d0f9a0da43e240358576329c59a8cad16fe318400483990069047663a8c5517c630746628657169104563119086820317f42d282dc81ef17548ac857e8147455c899409d808a039c039409b874615da040c09901460204054809d01360a7c47e8e8501570444435409b813a026404080a90136048c0558fe3125a164c45340ab8006020204ec09b0102028c04c89cb21b2279c866809d13b5020614f80a3010223f44a080a7928a403c43540818136029c040896300ba279a040c0a702460a7c04d808123b2372438d86df233e11f40fd8b67014321bc02ec88b00b902060538123053e026c2ed8689014240fc183870520ba11f40e880811231028674280a0814f0a7c395892c81470a7c05185c30156178438d87250d361ac483a81e5014d03461da91aa8157028c81f80ab0352417417b909d0d5d02ae1838705082a028c81f851709a6417417b888e81530c1c1b087048147028c04d8099053e433438280a7926247647c840a38136026414f90cd0e0a028c49380a593b635dc44e40a38392272c48c9063112502866d18918813b13642c0409b90b20a7c45a88d9013204448318e85201e23ac24988e1118a23d420a85bd1ede23bc2a88f95223222ea04cc08b238a0a7c04587eb125a243449884970b7a35ac38d87230dbe1be43798dcb1e3e11342288923123210a41a08eb51a96249a045d1c301320aac89f809b1a8e3fb447687410522022c04081d11312420440a408184760f0417590a91a9e0bcc02e89d10ae607b4040409ba38602642a289e70b7a35ac39286b1104a0aac379823d0a96000c15081ed1ae6022a04cc7df2102236202ec12300b9022e47f896321022002040c91f0102150c2ef894f0e32340c77d8954810315442c688571c5a25c2030c0d52345017e815815880bb2d6c6e487250d624132023c4cf063500f64e58831007312444f840359c362e62017cb4d184a308a015c01d00460ada006c00922aa437a004c05d005630f40068bfb001230fc5cf845d006a310401e8d1f164a305401780d7007100f601a8c4100ba00345fd802b032e30f40048c3f028e2a6c27b803d02a6011c5b880d10a260dd409840479cce209c1ec8ce4807b00d46208009187e30f41f68b25182a011a01ac05d005630f40068bfb001230fc5cf845d00be13dc28685111886311401a803d02a62c943f2838716e2450444b86c318761adc772403d801a2fec0cb8009187e2e7c22e8147038e04d409790fb1d4a398c07e8bef1d4212a424e4035805600d401e800d17f6017c28681470056065c01a81c705da438c2888b9f20663a947a185d90dc21fbc1798b5b1a161b8a01ac00d17f6017c2868c45188601740158c3d001230fc22e814702a604ac59287e5070e2dc44ca841520be00d202fc05d001a2fec0158009187e30f419b8b9f08ba347c592802f18861f941c38b71014e225c33a8795187501760068bfb0056065c61e845f18861184622805d00be4414620405f987a310c015800d17f6017468f8b25070e002461f845d173e00bc06b80610c4a1acc8b9405d987a) (q (ReplayFast.packedGroup 6 0x3a04175816f8f6a181c2da85fd234e13343c8416382161d4c3da82eb234e1d2a085c19b02c601ec27b810b0e921d6c3a882eb09ae05bc3a382a10eb208ec74582b318bd042e0b1819b0f6a01e403e807702161e9c3c68e87035e19940bd8d57085a10bc257879d0f46134c811410b853e01e403e810b1d0e19946ab86f703361e92085c2eb0336058c03a807900fa01dc3b487850dee1bec334817d0f061e2c3c08621172a008c085825483371ec4261879282df0bdc03c807d0dee371c88a416380be1ed209fc23b0dd61ffc6998566825b3a0c67a8161076a1ffa094ce870e8903f60418085017602f470140f783f6300c1bf8c0880933ab475b801d0122012479080f701fa007475691811d6e05bc04882eb086a11b42d58ec081fb030c20f8f5108de04a487d8b0d032e19e45cb8c0718162da45f38637180903de790804908be03dc0d2819b034205645868b9718122da45f38bc5027e058a07bceb71e4202446dd8d39039a0074756918102de10d422b84b500920bac07b835d00960c6c8a985af1d8103de19e856303ea19e4442407f9f5207ea024cf211cce0074048804921323ab2024ce67039601245868b2303f501260e58e6700fe46047138897009239e438680290166438419e812f1ee607ec7d08f9306a246ac3e7401d812216dc72181251d5a0d54096857f01ee008c00e80fd0e1226fa0f4cde104ad04b60968125053e390c04889c1121234f449f881d1f2e0424440412d8bce17cc75241259d5a10d48348e43069a3c240f48ea5099a1324096812508de3cc441d8d2c824b049481690f90ffd04b6296812c83d33a940f48f091c8617cc7648ed9063e0bc20f4cea50be62c2a096c239025902460488d9f137d04b62b289110ad102fe7ac919100e502461508035853a02447908f490a5614b474485d905d610d42db8ead1c623a942f981e9025a00d478b831b00520d540e5841d1daa08f48dd8b87052100d60258ee1017e020c03f87af1e36084c780821f044200d214ecfe11e9102462ec84351e9a3d2429582eb0122393c14e40919c9e024214ec28d1e361a52048c5d905d610d42db8f171c1e0a34808809100920a7422d42919306307a11ec8070fa107ae6328c790626300a0efc5d5003207ac76e8b3c82eb1bcc089ca5b0bf9042e0ef81dd10c6350a083c35f0092095a04bc43d19fd01b6490809680bf0a7c02f8d5b11fa348c3048f0d00da017c48c406d822608f4085805f00da1fac1488927020e05d4496411380be24c2036cd2300be042c03686091e1a24640fd836909122ee202fc31d065e182468e8f0d0b6a017c269855b047a044c1ad8d6514490d6e3048d1d0ab635642d484bf04ee0ce47d480451d6e0d7a089c113144a133c00741139d6e132c1ac405f86b6042c02f8e370e621a6c18e81130c123c34848435b8216017c71b87330e021ba418e856d0c1234742a78d590b763cf42ad823d0a7e0da40fe853b0b2e11ac8b88c9d1c72326218ecd230c123c34089810b1ab607ec3fb8cdb1289044e085832f00da182468e8d590b523c342ad8113044a07ec18e8f3506b60d6476383d5099613ac5128ba50b1e2efa1adce3117560da44d9431d8c123c341978d1d0ab60bb4089822506b6356c815831d02b10d6e1738326822718247868d5b065e34742ad835a80bf348c0fd805f1422044c3048f0d090227ea1adcf8705db0bb48c0405f80be044e0368bae820f18247868d5b020e070c66b405f865e182468e8f0d1ab60d6c08381c30226335c15c822500be46221adc6091ab216a47868fc312b10cbe691832f1f5a07ea197c6091a3a089403686091e1a356c1978ba9175e2eac1bc899508ca2e240a99146865f0b9c19741758c12347411281751286041c1fd8f7482173cf450d86091e1a3cf468e810b0ab6282c47789f503f62c2c17984810d45042e3048d590b523f0c79e86091ab20d6c4de810b1e7a18246ac8f0d1ab62c6447b88e3117a05d437287e086b726c458c88da82eb041c3048f0d1ab6070c66b8d590b4e3cf468e8b19099e18e414382251ca1044e3048d2482170a7c79e892a820f070c3048d1d1e1a356c28c85fb028a0894270406d80da18246ac85ab1d423cf44958107021601b479e89b10222041c0368f3d1105041e089810b00da182468e8d590b523cf47868d5b020e05d41b084cf03863cdc8838b1906760e6c76b82250c3a39446ed83c306b622b4088881b1315041e79e806d02160dac27b810686d722bc08889e882eb05d444f4107820e01b43048d590b4e16a479e8f0d09b20dac0888479115a473c4ee436b9e7a01b408589e08227042c03686091ab216ac7508f3d0f99042e3048d590b52116475b8e3100da169c79e88cf138a1004889410780da18246ac85a91e7a3c3408389cd1c6226d2083c6091ab216ac7508f0d1e7a01b448d8111112901b63048f0d00da348c4ca81071ab234742d489cb1f8638c420e8fa90446399c80888cc80db182468e855b020e35642d4806d022638c4085411380da182468e855b020e044c085c9db021607ea089cd5b0c123c346ac85a9020e34742ad806d0226115c75b84590bf613ac8c0836b1f0e347c1b88369132242bc2328bd686e3325c64c846317a1044e0898eb703f60da42758c9719321224416411393b625fc085c29113cd01b63048d590b56) (ReplayFast.packedGroup 6 0x2b61ec9013063e0aec53b8009146a2a1c56980d307aa00c4056826b15b236f471c8ad114c60bfa093c5f70be2146466b812720b50c7e2cf85a50596404a0ffc31f051604e40aa837507b2167c2d285f900e2156410d8221146a002454381d5006201943128d9d06522b2416581ff14c23b5c16f432981da168477c8ee31cb60aec2008fb10aea09ac56c431f8516070c0dc859f063e04e40aa837507b217dc2d285a315920a4c51a821b04420b2c0048a8703aa00c403286251b3a07fc5308ed7200613ac194429382a629845668ad308ca01f2145c1550b6a16dc1128a3515a60a2c04c8848851717dc2fc85f10296044a138c225146905560aa8174842716d450e415587b2055406180b7018a16842da8d611b7a36a42b18a1d0692082c587415582aa16842cf85a504261f9c138828b22ba396c74b8df907950a2e10980710bee17c414781bb21d61fc2138c2130fce05542f885b504e20a3c0dd899b138109c62d285f922ba396c6d282dc842716d4109828f11e60f642db83728427167c42f80b301820f642fb85a304263bd448b822d89822894116421380e20f642a38212845b16942fc8f8915a9084e2d285f902ba067416f415580e2055414585f70186084c209833a84270a3403881390b3e09c40618293051a0a2c1ec85f70b46084c1168da91c0212fc194ca2515a908b651a837515a2019c31280c315ae2b341d6822d004604dc53085850bba2b642018ad4845b16e48b1822c8427030c1ec85f70b42167c2d185310a9241fc1098dbd080613b425f8a2514862c4c57c8a911612274c581415585260a2c2fc85f11bfa06e41948e5702a905d62fb85f90be216dc2dc817484e7088456b426f8b4a17e4139826f05b90fa62db88ec87b3117c03e43d583aa364472f43d3a3b6285a1e5c2cb03e901d626b807485fb088417e43c98a8624fa1e3c92713b6252c44e8a0b022215447cb43a5854e2d3a1c6c91f0bc2176c436437381022332009c5230a423f1c009437199d233c42548bf886d707b442e4107a106041a1adc31b03da24246e0893e859b082c45b88bb114e1c2c46c41df83be314215ac2991aa507361758d171076245c0e682cd061a0b7a0f7cc2f001207540f7420f9aa23c920efc9df189d07460c2825f036619c4057402b82463724015896d056900ae01580910246372447a402b856a16fc0918dc91436048c2f18dc900562e342bd402ba1a2048c2f18dc906d60d6c0158d4705d63c5c15a85bb025640ec805915909ce0744014820f1f3a077a0e8c1d1063500ae0918dc906b61bb401587bb0d290dae09185e31b922e3440c435b856a16fc0918dc911f20d6c09185e31b92149446f8493211a23221adc1231b9223ea1aac5a10e9900d601a8e28869b00d47b3433d806a1c4a197c0351f090c7601a8684863300d46e742b3806a198a157c0351be90a7601a8d70852300d43234263806a37a212ac0350c8108f601a8612847300d430740af806a02ba119c0351b65004e01a8012838b00d430b419b806a361203ec07d15a5065e20191ac82fb0e442ba815107fa39cc410417b850205420b7ce8f1ab9058e8cc8a188253131c838411797ba46b2086c9d71136044439d410b821a0aba03ec00114b501ee0cb8f3e80f303b46d24077892a07ea03ace8b04760bcc18c8ef2806b042c01a871b0522042c08b877d006a1c6c2e185df0aa21eb439887b10ec644cc83987b8806b0a7c3b180750f62042c03c81ed00ee01ec11982b505421e742e080350f4501ee03c81ed0ec6042c18d87b1022e0c444e8407980f21a6c12a407980ea1a6c0858233056a33e43bd407780fa01e437a8e810ec601d43d881170622042c0b7819b0f4e08cc4e84075853e01dc03a875c80ef01d403b87191a06199c08b829f00f604a4493407b8f6208ec08b810b1e421dc43bd85c104720bcc17b8eb30ecd01d63b1811700ee1c94358869b0f6201d411d8163078234dc3d882eb09a2045c11d807d00f607b415682971d3a3a2c17182f3062a0a0c1788b4308b60f4c62c41638f621a6c03b810b0e32340c03a8163063607b484582ad052e3a74745816d05e6445c2b590650f71058e085816303da0c6a0b1c69b0dea0ab42cd807900fa12c43d240778f32058c37a866700f201f403b8e81038a066c14f817b02fa1d420e2c0790cce01dc14f876b02fa1d2a0cdc4c30f61058e3b0816300f2199c03b819a82df0c6c085411782161e1c11e816f056a045c03a80790bc2177c2a785510aaa1eb43d2863d038a01c43b190cd0f523a0c247879f0f322bfc42e41c58efa042c39f8d111a02125c3d4879f1e421e620b7c10b0b7a1ee208bc10b047a045c0e287ac822f0a740b7823d04c610f4085877d0f72170c14c8dc90a9e082c2928f23206e21d47d9811709a615ac0fe896084c7042c3c3816f047a1e7c68082631cba1cfc31e8d750f510a7614f8778852308cc3dc42558efa41bc3bc417b80f201f40bd423d8f0e05bc3b1877d0f6208f43dc42398c063bec11c423d8eaa1c6c37a869b0cce042c03c807d00ee0a7c3bc817d20de1e640f6916f06361ea426186f70f4908e62b591990f59066e0be874282f71db4740877482df1e1c00187b082c70a7c3ae410b8ec6042c3d4819b0f4a058c0bd86fb0cd20bac3da807900ee469c0b7817d1abe1daa0bdc07900fa))) (q (q (ReplayFast.packedGroup 6 0x290a05dc1fb015a17e42da85b707260e1c573835907ae095c52787730272092a058ca2f15160e1c547402d83f616dc44688c6800302c401980b9005a00045898ae5032629145498031015a2b1412f80d5161e016c57d408780c22ad202dc387010d00062f8859f006602b42fb85b50b4615741ba919708da00fc02d80bb00022a445618af904be03240bf818f0316104c5328a711b8a3b5a064c0ad15860354031862904c621141fa8b03162a18440308ab2800302b40c98001157a2b9c57580d504be0fcc23082ae817702b455d80bb01aa39c2000c0ad032600045608af701aa097c043c3f304c500060c9804f015a000403186250d7a432c55f8a8b04be086c77e8afd15e618440308aae800302b406a8abf08c2000452c405b948228ec5218461000228aa016c59f016200cc2da85b70b4600b420e8ec306ea054410f846d00b6049c520405b806610741d0803f1d8605441ba805b06c6032c03186250d7a02ec0cd826d04362b5202dc19d137d00b601980ad0bf216d40168257049e03941eb8363033a05942cf80b10aea00cc05685a306ea103c10f846d02ea016c0db80d503fe2b1a02dc05b19ee217c1d9402d8be2167c0588033015a17dc2d285f90b4600b408082df130a03241ba8417043e0e8401f846d02aa28cc043911102e905562d1859f08da02b42da85b702aa2af455f8ac115862b1c1fa846107a229e20aac0d500c6189431386bd0c6602ec0cd825f04362a4406a808d14a605541b1819d1a99087e0568a45158a2a4c5728b13162e0354018825f0437064c1fb8262819302c401980ad0b6a10942ae80c901ca29145628a9315ca2c4c52a8b17009e00c412f81931ff505960fd855d02c907fe0568abd157e2a1438f8a98819702b406a80cb149106de1ba85750066167c2da85a3074200fc23680630c4a1af40cd8a2306922bdc0088aa283372bf45888af1162a0ccc6f7402d816202b42da83e3081e07ec2ae821b148a2b145728b13005a033c027825f032618c20bac5750b6a29040ba8a4681772b6c56e8ae121962b8a05cc0ad0b42020c05d87db169502c601985f70b4216d42db83fb0336020c04280b1017202ec2b484f11e520c6c3de419b833637fc28680ad0bf217c41938d16833702b40cd8ac5148a00cc06a81ff15de00fc53f821f0c5a1a5c0db421f80c6099c11041b7815a2b147058ae4833707fc10f81b6810f16d4056855d082a00cc5168a37147628bc06c88b304be0614043805514520f3c51e83ed033506de019803f0b6a15741ba822d048e28d405685f90be20cac53b85b50aba0dd406a80630c5619c4564814d01aa16d42db8185062606dc4b184f7091e2d8a123ca4115c229ec06a872700c508b60568ab8843f16d42ae8375006607fc01f80ad043e2af455f8a33158229640a58a68843f17c4116821f15ed08b601981ff007e08b210fc26b048d00fe10f8a39007e28ba116c5b50aba0dd40ff8033045a28bc5448a8f01aa018c31386750f2a295a116cdff0a1a16d42ae837503fe00cc2f88087045a0d8c135824714822bac58080d500c63434312845f0d663f7c25383b684d714346ff8b0b1a2d091e28685b70b6a45da116c5b50aba0dd45268a29066603547c18062810f16dc2da855d06ea02b42fc8087011a095c31a8629173245dc52041ff8b6a07fc1d0855c83ff00cc0568a45158a2a4c5728afb01aa00c40ed8d1b1bfe14341ba8ec300c60f5c31389fd14a9076e5228031015a2b1412f85f70bf217c453f818503b60fb45828a5114aa1a0c25b41db948a02b456280d504d6098a0cec5a123c6158a03dc5f70be20a040d3905b032d00ce01980ad0bf216e451a8acb033a085c0ed8ad722c62b341c481ff0a6214cc8798ad907fa09fc8b28579024601ec528861104a501ee5698a35015a2ae406a85a10b6a2b3c2b48247149600b4679846508fe2984424807b02bd07fe5658acd015a2ae406a85f70bf217c42db81ff1e760ce4567865b022507fe0568ab901aa2b2c1e6826f1e2a2b3a0cec033159628d4056822f074207ec566838715a500ce01980ad15722b640ce858715ad067651a8033042e00240568ab901aa2b642d0859f0b6a228c5668375002105d61a48a22806702b40ba822f0b3e169455c8a3500122b3406a803304ba0df419981fb226a1564312862715a61af48658ad51c720b2c564819d0c222aac70e8fa7057a03cc53081a507b204da0cecad3146a0df401980ad157203542fb85a3159e0fb4686826308be05fc2328a611fd63b5c2628bba82eb085c0aec0ad1572163456b40ad82ba07fc2a780ad0b42167c2da819c82bb05740ba41ff82ba07fa0bac2191469057656680ad03f60e0c56880ad03f60df4116815d14d636f48c381750ee609be56583d7149505d609c8174845b02b40fd822d15f609ae1c38b0e845b02b40fd839d07122bda110caeb072a2c3a10fc03300622a2210dc21b1be2059410f8fc11475087e1bd83891471086e52a8a4f071228a20ffc27115ad06762a48b8682bb02b42db85f716a61d7c05e80ad0b6e17dc5a987af016207ec2fc8f170842088410f8642815b17e405687af02ba09cc78b415d815a020c2d080850ec9055658a8aa500222be2093c705172102b613781550442086c2ac828b00e207fc1ba83d9024e0f642fb85a302ba02b40d2819d0459) (ReplayFast.packedGroup 6 0x134475281c9087227da023c08903f600042aa860b05de17f402381ed099e0f22044c001053e07ec47e85c3011240c438d86df011a0bbc05590cd22de35043f58861121a1ecc00b40ab91fa170c498892d124e352426984d909ae246400b843d1d322422046c29f1169022624f84990fd6249c86688b4810b154c0fd407d893607ea031c56b0ada058a00bc8e700c6005c03e8607140d01f6042801680c72814031807d00562824473888b010f1c643928d030d6241348324085810626da031c063007e252203ec06312cd005e4ff8a09002e01f444d806312ce06bc17b8ddd2136280a00bc017129101f600b8949140e018c01f40179136018c4b389ff11ce28140008b6505d606bc50482a100c63acc74e823b05e60c2c1868e4d1bba33fc00b80251996280a031c063000601f4474408380023a4203ec06300fa182c1808b0a80fb27fc03182a10602419c8168eaf00c6000c02f8a07141207244f6406380be281c4a488e7053e248c44d80630aaa07ec03e89d72102418c41c90cd13fd01f6504801d22de27ac0e489fe80c70bbc14f892305322824086854303da0c6c2688ea513d607244ff860b1a1e3f0a02dc31b03da00ac38c8d030e361bd434d805b11ea23ac4db8b930b3610bc483405b85d63acc11d91c1061a0c2c0128e4c807f016c01f895e80b70a7c15d803f10de016c4b288ff201a258c3c481f50c42018c03dc5f500cb14b4011823f054e0e948d2905480c700fc437805b12ca23fc80689631a0a0bac46040618a5a008c00c900080b700fc43785c31b3e258c14f88ff05323cac83181111e4e20044b48db5092615440fd8971082a3dba01fc05b007e018418d81ed0a620aec2ed915b079204f2030c03f00b614c42e185db22b6177c38d829f007e0aec498806103ea1a6c83781ed13a1018601f88f480b700fc47a8061057600fc0fa805b14361ebc7d24061807e270a02dc05b057607d42a181ed063600fc4e888f480b704f401fc5c305ee427430f4037806e0bac45d40378b7a07d449a88bb04763a7417085af05e63a342b58d090b1a3daa019c29f11f900462a8901a800300cc0008037002100ce0fd8ad3159a0e1456b80330002167c2da803e809f14cc4fa403f843a0d52019c03f006616d42db8ad3009e0f6458e404f80e20002019c1fb00662b44566837f15a500fe01980ad0ad600042fb85f90be216d42db85b9007e2b5c28e8e3f0a2a039c1498ff109a6013c1118113049e051a027cad30b6e0c14168807c807f02b455c80330b222b42019c001006600de1d3815c80670ff400080eb015a2ae42da81fb084200cc111855d150e2b3410e8531001229f4137837915a500ce0fd8ad7159a0e145694031871607ea016c0ab12810006000801195a202b42c78ab8800300cc000854f0119000600085a107f200b41fe8563081e26fa000cad3146a00b41ba80010066016c01883a1007e013c008808700ca02b435e8d9d006e01ec56f8061152d00de5408dab150500461ba80ad0112189435e8d9d006e2a145458a8100c603540088281152900de1ba80ad006e01ee55f8a99157a0ccc058403786ea2b7c01b8a9d0666462c1b790cb06da2a8422f8aa507ea021403d8aa8809f00cc0168001146a016c01883a1007e0dd40278083010e022431286bd14ee034c0a68acd159639ac1b790cb07ea117c56a807b15b102260569101226a29d2043c0ef1e8d013e02780658c4a0dd489a8064809f09f41d083750d7a018c0278aad155e0dbc86583332316117c559836d1562069c1fa80850826065c55b406386ea2a2c544833323160dbc865836d151a117c54883f5010a37fc03d8a94809f1af40278375015a075c0318abf157a0ccc1b7823908be11940798a5f058e40aa031c37500c100c61ba80ad158a2a4c06a803100c61894313864f1b3a18cc56f8aa7010e09f454980ad158a02e407780e514fe295416c808902e629ca05cc08302f2395c7a38d2b1626299c0a0903914e5016e02d8033011b02b4118405b8b6a16dc0468127011a00cc000853100b616842cf85a308da11cc05c80bb217a084c0f18564817702b411340b9800200cc2fc85f10b460fa405c8bed1eaa02ec87081f502de108a05dc5f90be2369c181408d80660004016853100b6106c04681a71dd216842b280ad0bf246da046c02d083628d40008033015a17dc2d0859f0be216d42d1846d0a3202e40cc8f470826159413e81b7069203545118ac680b714c470b402d800200cc2da81fb00b6157429880bb14823e645178a41015a28cc0fd85f70bf216d42db835907ae2d4c12b8a29005a02342088419049618d48d4867f018e2b7c13e8a30817700cc05d8ad280b7291405d8b0e806f02b455f8adf153d00060008033006e016c2ac8a9280b700dc000805b0ab2291202dc0370002016c2ac8afa80b700c4000803701920dd429880ad0b42167c06583a1158a2b942a4907f01aa097c0ed827f00c6016c077862516261af4255918b1609032e0008f2d006d016e0c9805a80cb0dd4056806502962962064c3750a6202b45878a4115822bdc1d0803101aa2bac03183330c4a1af46ce836d07ea2c442a08aa3016307547ad4037806607ec0588ad303f600cc05685b7017628cc51b8a3b04be01541bc8a3906b20f341eb8a3d14520fb401b80cf0c6206140c98a2d1a36)) (q (ReplayFast.packedGroup 6 0x3a2c4f1408d810226ba010c8d901320084046409980ba044442c4021919a124c0fd8099019601c42ed81270042057a065c49303f602641b0803f117601c406b8080811b3a1402ec08d053e218423a813d0b7a110402e828d05de040c14f80cb1e6a005c80a87ea82070a7c4938103002e130c484405d853e00fc47f805d11f9040e2de848f1ad61c6468184db0e361bd436f8ff91cda1c3c1a28fca81c703640e840d7825600840ab40c7a35e00da05ec8a7137e278c22084cf0dbe1a6c105912d238e2d9c088908112a207ec4fb844f108e10542ec802102560d04238851704b61d3a051cf0f002d02561448235049e0f0434a4093897e005a03ac0fd04ea1882019c98d004300cc095802b0e32340c1508e9f05e600846bc84d308dd0086019802105423a7c17981c300561c9435881a9062e25da010c033025617645f280330126008441d82a100ea038407382eb024604e48678067042e2f0a033c82b063500860198c21012600840fb828d0636025466f40218066393c0198021005210fc7aa402181260bac01980670bb6008405e8cdd051a44642ae9027020e002e00581fa81270a7c0338b0710b1019e78280338066070c01f88bb006e00cc0dd81c1038607d401f877f03520a7c4aa912f0b7a23f449a8125005a215c6da86af00b30a5c0494033806600dc09291af119900ce01b8375035204e40198059037e06e414f80c701461ddc48688fd1262123c2e185e1084e1c8c26984d70df2005c855843d206e24ac0388b3101ae019c008862505f20a72051c03300b206fc0dc829f018e028c87e8940814700cc02c81bf03720a7c06380a30eae418c3cd40a3806e01c4019805920d606fc0dc829f018e0dd422f8139014603447b785591e5e416440f820b171e326c5bf8ca10d822cd2068c5db006e0d0c2a1836b11b1028e02c85bd037206fc01b81a9091e109c83180a309a6135c4528017087a15b44408caf1d3215d2063c94b124e276c44e87ab022244b47cb869f0a9e082c39290590719028e2478f6f0ab2101482c850504163ef43834033862200fc4a0886b1296418c019409f8c1a031a049c2f31d15022623d81fa80c7038c0818a21002e018c424829f125e22a40448a0f035a2794479801d012207ec4a9820f0125022614f80a3125d018e14f8a1d020602244ba8f4b12a6005c510810d013e33844f2842d141e24bc14c8a210b9223cc11d80630c021cc437a859d1e82147c068410d811225d417387b70c16070c13084cf1381040e4798a1d053e24bc4fc808912ea000c4a9829901c627cc081916f1152279437390cd1091040e00b823b1442171c50781030ad6159c1da8e8d0a3e1c0a081c42f20fa3bbc39881610dea22443ff4089822623cc51080e3002e02244e040fb8d560b02051c0a301c723cc50e84c31381028e00b88f3143a270414289750112288204fcd9f1381024e24d8d7c8113287417587b70476018c1e0810d01c60a0c12782f103da07dc0498695110e353c04f810301f605a44a9830b02c2028c0448de51dde169c23b89f8821b0bcc17b8eb312a5038e11d87b7062a3dac35685950b92171434d82ad12a6043413281ed05423acc071890a82270a7c497410d84ca3acc17880930c45042e6468c8709522fc2080c873075607ea079c35900960ae467140e583020cba007c60722ea003c715400180020c8206ac0010a5d034e0008836819700046a040c980023b7a063c0010bf902ee0008e3a817300040f340b180023622057c00103c102b600085b2815739746aa812c81132d94759823b036a3924898407596ca188c78840478dba07ea01bc047006e016601f8934806f016445d8047011207ec01f89550b7a1dfc43581f50bb608ec01b8945009210d479084d113a2130c1e090891296005c8548074806f00fc4aa81f5090e3eac38d86f5027e00dc1da893f02c2130c25980168113011c0fd829f007e21ac47e872f1281016601f804783f602240238059015a1f7c7f680ab0e36042c46c40ad815a00042668d64815b011c45d81fb0112011c02c8eb7002e412405680ab0e461be438c86a11a061c6c37a85c305320b0c47588f509ae44546c782d31d720bec17c8e7b08160a4405786d10cc2384437b84ad08620ee2056c0ab205e3e4400b894b2142135c173859b052e3a6a055cd6b11ad02964aa894b0392251202cc0ad1d6e02b40fd8059111a04a41834059853e02240fd80b10156170c7c891d90e5a0bcc02c8d49014901661738058815702ac056829f008e134c1668f0f06e502c614f8089128200b474240ad83f6022405680b120d616f444680a51ba2005a058c0ab099e00046b240ad815a182c0e191211fca02c46f98fe5034a3cda058cd9f015502b605584d11d4a011c0fd8a25128e352447540ab919a011e044829f03f6011c055831b03da0d6c24c8171129502ae14f8089008e02ac0fd888d014a41ac2de828d21a602b4261832d028a005c1798b58815b02ac177828d1e360bc411d8093012a0f0449e8107018a09941df81bd07b50296052894a81570a34023808903f602ac4a585550a8628340f68598815713440fd80ad0156374c00b40ab89a202b4177828d1e3602aa056c1fb093202244aa88ab0b860a642f08f271b821c6c39181ed0dea1be4752901113f60adc00b84371d621c348af8d488157) (ReplayFast.packedGroup 6 0x536001805f0355052e001805f0356052a099c0570266115a0a5c00300be2f0208dc48508fe276a02bc0030be6015c68e407f89ae20ba02bc0030ab601fc00180570be635642d4814b1daa134409485fb23023e1c733811a828b07ac05389d4817f155c001407f80ae01fc00185f31e72052a03fc4cd09a202fc111807e817f13442298145099a17ec05f807f883a01fa0a5cec508b63f340a580030be634740808e6704460894852414b800617cc68e855b0839051e04f8c96828b41a422c8457099a38c420e804500fd05067b98846827b010c652405d9662322c0688c96803b007402e40d58246007405740b1818235ba056c91d0229028e26984d70145012e04389c88093172c2b689c9076a021c82584dd0de100066fd85571bf6085c024804b0ba600042d685af049a0352000cdfb042e012405680b100960a7c2e9880b000238844d288d5173502c60568daf1bf6085c02485d303e61a548958fdb236a05f41ee40ad854237ec10b80490096174c05680b101760b2c1678ed51bd6068c2fa869510c904b64fa84dd1b7d04ae60687f5181d04a61558002824f06548c741258296328a091c023054e350c0ee82e3231d045608a851880cf019c28a411587360242086cb5511322c82010c54f00063484010405d80ba024a010c02105d102168708bdd084900862a78021010a46bc6fd893e810b00842a780851bf6253a010c021080a0434042841d069e0d5c505808500be286c4b885c905ee367c8e989f5003a027c84a410d80420432089c01d00ba115a086c05f235e47144af91af137a46bc2a78ec302a20aec862805f061e0a644e1856d05ee0afc0fe81de804304347ff91af004104367ff8b86821317ec16b808c820f0d940fd410386ce07ea072c37703f5035e1c081fa81a70dfc0fd40d186fa07ea066c38303f5032e1c381fa81930e3c0fd40c7872607ea05ec39703f502ae1c281fa815310240fd40a786f207ea052c39903f502861b481fa813f12040fd4099891a07ea048c4a709e9005e2608016811b131400b408b877a005a043c3c3002d02061e2801680eb05ac00b4071897a005a033c4e3002d01960b6801680c7111400b405d8992005a02dc4c7002d016621e8016807f078c01f4037819a00da024c5d3054900d60288034807f08140a74037827617fa019d00503f500ae6678cbb186631343628cc080170ea400540038006018a010c0031381004625180038042004401b80c7000601d4478400380420a7c45a8011006e031c01587230df246bc0fd84d100060084019803f11d612644608ea50092289484b403f806607b401f85a9002200dc063802b0e361a6c1588f2109a20084024810911e21f7c07e82870c4210ec42f823f00ca21048f085f516d60452024c02110b100fe0088e31006d00ce0088037018e0a7c0109051054246bc2ed84370b9a422c1158439019217640194037919a008602e8011099200dc033852b0006008402c80110bb6012401f829f00b60292033c0170006008418d8059006e08ec17580110bb6012401f81f71a9e4704179852510ae26e4055901713f5017602c82eb0006176c04f4059806e008418d81f703e643fc0084037937e008600880c7004207cc5b286208043016400884d1004239fc0638123006e01743108cad185e074c112867680bb00448d7807e806f004406384d1004239fc01b862116f6081468282491eca38c2010c011235e07ec063809100ba41840108d15112e176c5bd81ef041a409202ec011018e46bc01088970682101401587210d92048c0fd813900b22fdc1cf405980b2004406391af012207ec2438349068e1e84151860480b3082400840378022031c01b820d012201640698e3080b3016400880c7006e0834723802106ae0d3c87391af0122134409c862105da112c83c82270546213c8168ff706921fa202cc011018e00dc10685d70a62391c0108357069e439c2fa8067235e0244268807305961884176844b0a9a41e400482a3109e41dc8168e5702a60d241128bf507c6302461780e518d100de0088e47018e46bc04885db0c420a8c019c349204900865ca8010803b10dc00b4003804200448b7802100060044063831b03ee07cc01b801d051a0b9c75b8a2509d632ac1a482f11e36219c67d814508ad000e010828d002200ac048800306021c8c19286f90352287c5068eab13ed0086010800311e1008600880c71199004602e808b0022008402e808d00664334001803710ba07b402c886b17d2227202cc011011a00cc0018037004221740f6829f219a01748318d6d12960f1c4dc80a906a6150a019c011013200fc046802100ba0a7c0198037126a029c435802d00e2418c4a580590a9e215c1d88525075e162c27791aa80b316f4010805d1b9236d402c80868067023400881230132008402e8081006607ec8e380a0810302f40408880817b00ac38d86df00ba2d9c04089b2813300fc02e829f23b222ac4aa8d7f0e5e27ec01981fa811b02340fa802b0e360a7c05e90d2811b008414f90cd21a500460468011006d023604c80330119026604c8021219a0a344f385bd0f3601c402e85db12820a64068855916a208bc0f681f303ee07f48378dc10d32049c35090d520690266008803f1281004600882a1013100464f3802116b600444f1856b2266278204cc02105e6)))) (q (q (ReplayFast.packedGroup 6 0x15c02380e1079a13cc00e80210bea07440138019003e42a40598023231e06fa010c097004e0d2c7138eed0252011c1e680b3016e000402b80e109e6007405a801f0afa008407880192152008c0db81c3026e01848c79151021a0dc4065811c81c310640e540bf89aa1374508400181de039c01380bf0252040400c8097008e0d7402b80ed01c20e440cd81a107ba063410290f50002089a0c6c0e701da02dc0c68027004600644d2801b0225066e013809701da0384011801f036e066c12880b5226e04220cdc09701ce03b40c6ccf7031902fe07780e71dda040204bc19b017e081a02fc05f2125000e02f809680030004001408580be0212105c05f218d003e0078002839b017c0e6420980be0c8a0ffc05f1689045e02f8116827f017c09f404d809a000a0f2c05f03c900fe02f803e83fb458400141fb80be0d420fbc05f091507d602f884a83e7017c72941f19e8a000a0f7c05f12bd07b602f8bdc83cf017c8a441e380be452a0f0c05f1075077e02f914283bb017c68941db900a000a0ecd0290005075e81e800283a7017c3f641d19bf6000a0e7d16b0005072e71580028393453400141c7a1c6000a0e1c05f21c1070602f87f8837f017c76041bd9dd6000a0dccff3000506de76a8002836b3c3400141ad8bde000a0d5c05f1a5106a668e80028347181c00141a18bca000a0cfc5d3000506762e880028337173c001419780be25aa0c9c05f12e5062e02f89788303017c4b2417f80be258a0bcc05f12d105d602f829482cf017c0e3413d80be2002092c05f126d047e2f6800282133564001410580be24ca07fc05f12ed03e602f897c81b3017c4bd409d93f6135c4f8408180be3da2009c01310d101b602f81ca80d70274001406580be25c2031c05f013e25a2012c00300be01b482280d90396000c0128ca500da41147a280d9024a044c08240258006301c012811f00da41147a2855b01b2049407f8ca7235a13cc63d817f034206945f98bd301f2059c32f8af5001208642c68c66804b000c036916d00be000c036811f00d641147a2855b01b2049465387af01fe2f7463d8351004a1f4c4048ca50806325465485330646149c4ec4025818a008c012806500c60aa48568871048202040844121a2da000a08fc10300d90416001805f053e03fc06c87eb00da41147a281cb180e2eb418483350fa613643e441039ef6000a06cc00300da02762ad8d6080db000c84d8ca3013a325406580ab014e2cbc6538c89044a319c081821d04461c340048c2d193e04140368833027a31ec14082791952316c29c861480db000c64a8ca301962cbc04e80ab194e08741118c2d014e32243868c9f020a031406083370012075417680df044a319c02282bb023e301c00780d9026e04a42e88f0d017617cc2d8846d1c120b6c03640d981b200245e98b4703060a0419e8ca8823f00240ea805502a62f4c5a38bad01ea0a0401d823d195219f47ae410580be328c0658b2f013a047c15d810502a6378c5a3410580be047c15d83ed194602ac65380cb165e0894633800904ba03fc60380d9020a2f4c5a384651dfe0c3c0cf8bf2820b017c06c83ed03aa097402a80ff1fb22eb463d803b063206140718ceb0ce604140f8411f80be000c65180ab194e032c59780a719120894633800904ba011404e88330d0219fc697813d18f6047c603800f01b204844228bd3030e3f6465285d30542430c0a4c043022602ea08fc0ff02a62f4c5d68465023d04f619b825d027a0364603815317a60acc5d6413d9b1619fc1f68845063a06145e98153180d040e65180ab01962cbc653822516e62de46338055013a088c616821d001209740ea8a7d1f023ec47ae8103195204f413d828118b631ec0ec82f50d2104f602f82bb001209742be8ebf17ba329463d8b470326054c38b8313180d04c684d8002813b000c84d8c9500be027460381311946032c0558b2f194e3d64112822319be06aa098c003013a03fc14f8ff31c56133464a8131175902766518c950196029c597809d1911049607f807f027901f603b807d13b503fe07f8b2f024a2eb207fc0ff180e328c0a48bac81ff000c02f8175027203fc43b81cf03320b2410e8dfa81ff000c0ba82bb027241142f4876f1eb208741128c2d16f2002407f8c6682eb000c09c81791fe6451c0ba8bd282f3017c09c81ca82eb289c5d64173a15208dc876416b818602dc06283fb02d505c675d8002821f4114001401382e205cc00989e713b6017c4b18f771281004e4f381731282017c0018171053e411484d85ef0a9e24344b189e105ee02847d7856d0a7a1cc4399888700a61a6c3808d63053614ec087801282e7000c87189e700be000c0b9896282e3272c001805f02e2258c4a089e71fe605ce4ed81af11b2426c4f08ddd1116278a0b8c05f0006258c4e589e705ee3fcc84d89db13c206bc6ee416f8ab6000a0b6c0a90a0105ae6d4801c82d3429c20e41658222283402f896902ca1cc439b82a10d361ac41588e1f11d5017e02f800282cb3bec1798a0d1d6623aa0b1cbdb1966118c6574161995e13ec659415d801242cc7b884632169055e41f884d09b227d203fc07f106a210a03fc4dd00fd05564fa894d09b2255a068c15501a22ce40638cc081a3029c0688b3a82ab32ec59b80cb196d053e5938c7d019631e204bc0971d81) (q (ReplayFast.packedGroup 6 0x34c6348c2f000e097441985750cfe3e0407e899704662dec0c3870d114232aa009c0db00a6071c0cf82bb18ca30ac12e88330cfe3e045bb870d19260f941198185030e060c63c8c9917a20b140a440118016071c090829f009a0054010400b824210140e881b70be6393c00288cb001604a47768359004201140e78cd2801700144658121036e17d40e884050026089411181cf07c207e2002c00500160042009c013006202945944013991603245984011800a078400281df000a07b40158051053e00640ad8013043a00445d78cef00590046028816f014e00c40088024803306e400280c300a205bc0a9813705da011c02e4013827200140f6802b00a205bc0ad8223043a002400c8c8b179e30a463b82bd03aa195404480128033068c08485ab000a07b401580c500a205bc15c8eed06b2472c26784110a2a00642018fdb048100d606980cd166100ae002805708ae16a40b881e08017071c0f04005800a01440b7800b01de409c6e6919b0056011c0ad801100a205bc015804702e2169c2d481bb0372346c09c81310446089410e8fc3001200d4176827707ae2d4c0be809321ae463c12c818900762df46358f7114fa30c201dc46107e627d429c8bb518de2f6c5c080f5019e095201ac0a7175230a45e78c8d01ea075401d8463032200d408389f4802301440b7802b008e05c42d484f71a3604e45e88c9908c606440ad822300d208746158fc3175600240ea803b01ea43a401a865906621bbc1af801108923212023c1bb037206ac0eb82ed008e2cac0638c84808f029c0658b28805706ec0dc805102de346c6558c97005606ac0eb82ed00b900ae02a816f02622f540c8846713ea041c5ea813902b62ebc111821d01ea43dc61780090ca2075401d823c8017001409c805102de00940108153044a088c10e800b18d22ebc06e8bd5004a04c40038c971c2e26141f38c7d19de391462e400b80a204c40b78025004208740048053044600140a980690062034c01581a3037206ec0b885a9190a2f445d58c2b1f860bb407a803b03aa002c8e5835921f20cc42678c93038a14541f286cf01220eea015c05102de034c0988021043a00240028153027200ac70b89850036315c5e88d87175500ae028816f01a6008410e8009044a00140a980e70272017c00d826900362f4464e8bab18ca0af40c783eb008d001600281b900d900860108b31019a325a002c06d000a068c08485ab0056068c0cc8e3f032a17ec16f402b826201440b7802b000a071c00581d30422059c73e80ed01ce089c07981008057001402b806d0346076c71f8f8c800b01440b780ef204e466c0d181090b52115c07781ff00a204c40b79027038e026c68d829f005600140e0895905ee004c03b80890fe500ae028816f1a3603bc8cd9027038e068c80f81310406026c04b81090b560a7c0e981dd122e0b9467b802b1a2a3bb48b18226805704c40b780d1044600aa04dc1d302a1025e028816f204e068c0418dcc805700ac04b8cc7014e32f204bc29f0dc62e9a03dc215043241b203ccec3218a3c0c6d4809280cf24a4882842507f2024a028c1ad03a206a42fa811f0b560144033813105ba33dc12180e70399019e0e181cc80a307440d680510386017a028c051023e16ac0d485f503a207f409882dd05be33dc76b819500ce08a4040807880cf1f044054051835a01b2023c0dd069900de29a8154804f14cc09640239d86082c04d401f99021614641401b98f2034c63e400b9dda04040058223043a2bb4080800b004a08742ba801b000e00760698c84803715d4072803107a6339a00cc1a301862d8409380668003007406f80e9008e00040cf81090bea07a4111827511e1000600e80eb004a02d40598001004e006400f90a9004604dc0ce81090bea000c05c81e68003000400e80eb0036070c03d401b803a009c00d91ca8003000400e8027003600dc028803101a6472c60b4051803600740008027183603948e58c18806f008c00d8019003a0bcc059800101d6009c00f90a901aa05cc02380df01d200dc02881390295014600e80e901be008c059800101d6009c00c801f2152035400d8047006e014407291cb012d01465f08b85177231cc028813b02ee038c203889c806f034c27f803681ab072c2fd8b61037d00de14f80af124e276c03b821d13b6061406a803717462e8418982bd020900de0c2803702222ba45ba8dd7036503565ae8fb5171502be044809f13b5025e66c8bb719aa31c460c8b8300aa0f9c0bb80e280f701ec6608cc901ca32ea03dc07b197e029c65c407b8062034c65b40478036007407580272396002a00dc113003202dc013801d01d6015c0238e2701be0f7400d91d30b5201ec0844047803a03ac02b80df01d2116c2d481090bea0f840f488cc803b007411f8019003e008c4cb8097016a379200ec01d004e007c00c817311e100760e18047003a067c0db82050bea035411340718046007c00c8997047e1592023c01d016e3bb4080804701c2070c01f819f036e071c11385f3024602bc6a1807102d1038600080b3004617d417581b700c205640d84047804e007c00c8173016a025c02388f080c306d409b40478032007c0118997047e379200ec0f1016e025c00e80b3003e0a3c01281f305fa008605280d3165500761a58001016e02cc7768e270252) (ReplayFast.packedGroup 6 0x4c44f0800f0262001404c8c09035e2292007c003038e0044508800f025200144f38099181206bc45540118262001c00181c7025206dc2f9829f000a009420e80130022393c78985f511b2278c15180a3012a05b40a8807d1fb62094014806922cd004e49389db02ca2272007c003038e001c0094003800e04c4001800f03720194009c0ff025205fc0bc8011833a026428084d309ae0164236400f8006001c0128131030200444949105001e065c06c809f1cb1003e0038025002224a400181810142004c2b68017001e03ac21283fd002a339a00bc00303020284009856d000e0094008841d125200147f5918501d638c421280af07fa339a009c011000606040a38a108023000c0c08007004a001409881a3021216a42d38011018202cc061919b0026069c0d2801b002e03fa00dc003000e00940988125031637944508cf704ee33bc22d808902fd0046001813100ca000c0c0801103b205fc044800a8023007c0d6800f043a001c01280eb034604242d380030302001409880d9024a00440c5801b03da0fec4c9401f835a003c10e8007004a03ac0d181090b4e000c0c08131000a005c07c801b07fa0fec0ae401b8346466c21081150095005e0f7819308220122008c4d309ba016c009400f800600148098f730279000e00280030386001c01281ed2336021400981b9001e36b410081a3021210840988e170b4e24542b280830cf2004442a80a110b500461e98c9c801f000c0e18007004a07b48cd8085034604242d48005037202b404682d50379000e0038025000a003c094819d037224a400182b9002204bc00b846d1a3203ac0af40178252001421f91cb02bd000e00781b50bea001c01281b91252067400b83fb08da16c40014017800e009400289a3028a007a008c19d102e3464237400f800e0094002800f028a004400b8d15003d005e0038025002203ac034801b002e3464002800f028a007c1768159034a075a00fcc7718c60c4c600401b800a17cc2fd81090b560b7c76b8158802f001c012801101d604c4002800f03d627540558145053e004c2128017003e006c10e90e4803727d401283f907fa006c004800d02d6024c29c81a10b6202ec648401f88ca027c23080a11422249c49c81e50569005e0038025002203ac0028013084a0ff4098800f03d627540a28109035216a410e8067002e006c232846117962f1a00dc9f5001202747b84017800e00940758005002604242d48067084a0fe4494902100c23b5c702810a8027068c28c4011800e0094002801119ae404c05980c31252466c0d187f08023001400789d50022004c0999183130e068c4724013800a27540f580cb1ee620c42328bcb163500460038025000a461c7f59046801f001c012813101e2003c20e8e61230e068c0a88da90212169c894400f800e0094078800f044a06a40e485f30bea0fe4040801100d2004c1eb8245067d004e0d485f3035a001c012811f0b52019c0e483f9125216ac1ef82ed231e3d8a008cd1520a5003e0088005000e009449490131fd6003a008c0050346133c28c8cd7203e003e7b981f5029d002e0508c96800f002c00781b9000e0044508817905ee252a008c00f03e202a2003c00f0372101400281310022001c4f78a0a800f04c4005800f03e206d42fa81fd080a070c0f680191c2e008400482232162001c77480d30c2a315a008c0130262002c0f68e17001e06d42fa8019037207c400290b30022034c7cf8a108027003c0f8801a802342cc27f80f6801f003c087801102f20014005800f02de10140358013053e043c008883d002e249c4a589f10532164407d4017a032050a008c00b001e05bc2028013002e00440d485f5000a04c40178c1103da385c00c80090a6a05846074019807e3d4a008c00b001e04c40878011022e004c0b7801e802f004c007816f021e002c202806b000a04c400c8017022e004400f4019a2d208245ff40178262003c00589f50026005c0b1820303da385a00bc40500d605bc08780050262005c2c28142802f101441f8585005d004e005800f021e001409880130086005c0f2812d195613fc6054017801e0bcc0b7811f0b5606a42fa82dd001604c467b816f080a0a7c82b83b100de0074006857504f604fc71081750451004e007816f023e16ac2d481a90be6002c08781310026024c00b8018803b33dc2af800c80330bcc2fa801d0c220b7200bc16f035217cc08f85a9002e024c202810300de0bcc2d585f500160014017859103ee022c16e80751b4a4072009c00f02de043c09880110026002c202800f00d6460c098810f002205bc08f85ab0352001400c801d09fe300c6078bc508ca013a00ec2f30bea079416e8cf700190066606814309fe07ea009ccad0b0a32ba008c0b11d7d003e0058405000a04c4008800f002602f406980a519362cac1128c65002a07ac2c481ed1c2e327200ac0630301004e0028131002203dc06d800b080a325c02a80d707ce00d46568225008a088c10e8c69185e001c00481d5072201cc09c82ed0026385c4c28c7d13aa31740c2917e8027030c20181ed026e32ac63e8bd508ce1952008c0150021002e090800b00260056018801c8027002c09080119916039464b400b83a204c4090800b004208740048053033e004415280690446089415d8405000a03dc06d801307ce))) (q (q (ReplayFast.packedGroup 4 0x43c09081f1000a04c406080c3218a05441e683d70082158c0078ed70281003e000816f023e16a40d485f30126001440786791f36266441486270c5618cc338808f16f62da489e8b7c801700040028ea6800700040b7811f0b5206a42f981f10006115c4e54003800205bc08f85ab035217d4090810f03e2001c012800313b6002c0078cb100230fec8df400f93ce05fc7b68940801713644f34003800205bc08f85a9221606a2000c007004a000c0e38929001e44140988001088e002c4fa80af1956286c26c8a0a801700040078003038e004450890b9001627ea008c001088e004400380250006071c0988005053e15b40098099195e05ec7e989d48003000c0e381b70be6001c012841d1e26003c4949105002a005c3108001040a109400483fd02d63dc405f809c802f003c00181c713b600cc00a800f192e02844e54015800e009400181c71252003c882813113ea005405789db1cb227a200ac00f026227d400181c7036e17cc0038025083a3c4c49491050c42000421283fd02d602fc0388cab013e284a008c003038e04c40db85f3000e009420e8f13001e24a48828181002205fc3108001040a109400483fd02d602fc6558f71013e065a008c00f030204c40448c9701420192007c131001e01940078003038e04c4505800f0252) (ReplayFast.packedGroup 3 0x7c400380110049000e0058003000205bc08f85a7021e07c400380250262004c00283fb1e06010c0258846800b00040f8810f024205bc0d485f30bea047c2d485ab001604c4001801303c6003c2238007000a0ebc037800c8027111c08d8038801b009400a815700fe024c03c80870aea003410c807b029a04aa007c00b0006111c000816f023e16a40d485f50be6048408781f1000e009400281310746003c88281351ee6004c00a8caa8027043c0f8807f00260d8c049401597ae3264232803c802705bc08781f102ae01fc04983f9079a007478082530045003e0008007004a0e8c005816f023e169c2d481a90be6)) (q (ReplayFast.packedGroup 2 0x103c1fe8079195e009c64b400980060014655800102de32b400581a90bea048408781f10262003470b9169003232bc5ea80090a6a27d40aa811902ad00360018005195600040b78cad0016047c2d581a90bea048408781f10262078c16e8cf7130a33bc0048037195d0016000816f023e16ac0d485f5021e) (ReplayFast.packedGroup 1 0x262001c012800103e2043c0b781a9023e17cc2d48003195a00146558009016e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24008 : (runProg 6 (evenMask 217) (s24008,get4 s24008 0) p24008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4832 u50 50) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z5821,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z7445 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z6350,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,(R (R Z7739 u28 28) u92 92),Z2247,Z2247⟩,Z3503⟩,⟨⟨(R u65 Z430 65),Z5353,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1580 93),(R Z6658 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2475 u46 46) u64 64),Z3756⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1824,(R (R Z7000 u28 28) u92 92),Z1824,Z1824⟩,(R u56 (R u54 Z2881 54) 56),(R Z4427 u38 38)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1009 84),(R (R (R Z5862 u50 50) u114 114) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z2079 u120 120),(R Z7483 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3337⟩,⟨⟨(R u7 Z303 7),(R Z5040 u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6426,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2264,(R (R Z7757 u28 28) u92 92),Z2264,Z2264⟩,Z3572⟩,⟨⟨Z518,Z5390,Z518,Z518⟩,⟨Z1646,Z6777,Z1646,Z1646⟩,(R u57 Z2521 57),Z3862⟩,⟨⟨(R u71 Z746 71),(R (R Z5687 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1856,(R (R Z7100 u74 74) u99 99),Z1856,Z1856⟩,(R u121 Z2951 121),(R (R Z4600 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4887,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R Z6014 u108 108),Z1072,Z1072⟩,⟨(R u121 Z2125 121),(R (R Z7592 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3385⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z6518 u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u125 125),(R (R Z7778 u99 99) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3645⟩,⟨⟨Z551,(R (R Z5467 u50 50) u114 114),Z551,Z551⟩,⟨Z1712,(R Z6859 u108 108),Z1712,Z1712⟩,Z2646,(R (R Z4028 u50 50) u114 114)⟩,⟨⟨Z802,(R (R (R Z5741 u38 38) u50 50) u114 114),Z802,Z802⟩,⟨Z1903,(R (R Z7167 u74 74) u108 108),Z1903,Z1903⟩,(R u57 Z3021 57),(R Z4739 u78 78)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4946 u50 50) u78 78) u114 114),Z163,Z163⟩,⟨(R u7 Z1139 7),(R (R Z6194 u28 28) u92 92),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R (R Z7650 u28 28) u92 92),Z2194,Z2194⟩,Z3446⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5279 u22 22) u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6586 u108 108),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2428,(R (R Z7823 u99 99) u108 108),Z2428,Z2428⟩,Z3710⟩,⟨⟨Z599,Z5608,Z599,Z599⟩,⟨(R Z1763 u114 114),(R (R Z6922 u28 28) u92 92),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2764,(R Z4215 u22 22)⟩,⟨⟨(R u65 Z847 65),(R (R Z5774 u50 50) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1976 u118 118),(R (R Z7274 u99 99) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4779 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4837 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5827 u50 50) u114 114) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u56 Z2047 56),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z268 u22 22),(R (R (R Z5015 u50 50) u78 78) u114 114),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z1209 84),Z6370,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2251,(R (R Z7743 u28 28) u92 92),Z2251,Z2251⟩,Z3519⟩,⟨⟨Z452,(R (R (R Z5367 u38 38) u50 50) u114 114),Z452,Z452⟩,⟨Z1585,Z6678,Z1585,Z1585⟩,Z2484,Z3762⟩,⟨⟨(R u7 Z716 7),(R (R Z5666 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R (R (R Z7043 u28 28) u74 74) u92 92),Z1828,Z1828⟩,(R u56 Z2888 56),(R (R Z4448 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5954,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2083,(R (R Z7523 u28 28) u92 92),Z2083,Z2083⟩,Z3353⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5045 u50 50) u78 78) u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6446,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2310,(R (R Z7762 u28 28) u92 92),Z2310,Z2310⟩,Z3613⟩,⟨⟨Z526,(R Z5402 u127 127),Z526,Z526⟩,⟨(R Z1655 u92 92),(R (R Z6840 u28 28) u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u121 Z2548 121),Z3868⟩,⟨⟨Z758,(R (R (R Z5694 u50 50) u53 53) u114 114),Z758,Z758⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R (R Z7129 u28 28) u74 74) u92 92),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R u121 Z2956 121),(R (R Z4651 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4892 u50 50) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1110,Z6058,Z1110,Z1110⟩,⟨Z2151,(R (R Z7596 u28 28) u92 92),Z2151,Z2151⟩,Z3413⟩,⟨⟨Z334,(R (R Z5257 u22 22) u127 127),Z334,Z334⟩,⟨(R Z1388 u92 92),(R (R Z6534 u28 28) u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2380 126),(R Z7787 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3656⟩,⟨⟨Z559,(R (R Z5482 u50 50) u114 114),Z559,Z559⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z6867 u99 99),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R Z2663 u99 99),(R Z4071 u78 78)⟩,⟨⟨(R Z806 u78 78),Z5754,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1920,(R (R Z7217 u28 28) u92 92),Z1920,Z1920⟩,(R u57 Z3031 57),(R Z4744 u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4956 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1146 7),(R (R Z6254 u28 28) u92 92),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,(R (R (R Z7693 u28 28) u92 92) u108 108),Z2212,Z2212⟩,Z3458⟩,⟨⟨(R u71 Z366 71),(R (R Z5288 u22 22) u53 53),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6606,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2438,(R Z7838 u108 108),Z2438,Z2438⟩,Z3719⟩,⟨⟨(R u93 Z637 93),(R (R Z5632 u50 50) u114 114),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1773,(R (R Z6936 u28 28) u92 92),Z1773,Z1773⟩,(R (R Z2770 u118 118) u125 125),Z4263⟩,⟨⟨(R u65 Z856 65),(R Z5782 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z7299,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3119 u92 92),Z4791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R (R (R Z5842 u50 50) u114 114) u127 127),Z969,Z969⟩,⟨Z2058,Z7456,Z2058,Z2058⟩,Z3318⟩,⟨⟨Z285,(R Z5022 u78 78),Z285,Z285⟩,⟨Z1222,Z6390,Z1222,Z1222⟩,⟨Z2255,(R (R Z7747 u28 28) u92 92),Z2255,Z2255⟩,Z3545⟩,⟨⟨Z459,Z5380,Z459,Z459⟩,⟨Z1606,(R Z6698 u108 108),Z1606,Z1606⟩,Z2495,Z3830⟩,⟨⟨(R u7 Z723 7),Z5672,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1832,(R Z7060 u74 74),Z1832,Z1832⟩,(R u56 Z2897 56),(R Z4515 u38 38)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4870 u50 50) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5978,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u57 Z2100 57),(R (R Z7528 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3372⟩,⟨⟨(R u71 Z318 71),(R (R Z5197 u22 22) u38 38),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6470,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7766 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3619⟩,⟨⟨Z541,(R (R (R Z5407 u50 50) u114 114) u127 127),Z541,Z541⟩,⟨Z1659,(R (R (R Z6844 u28 28) u92 92) u108 108),Z1659,Z1659⟩,Z2613,Z3882⟩,⟨⟨Z777,(R Z5712 u38 38),Z777,Z777⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R (R Z7134 u28 28) u74 74) u92 92),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u121 Z2963 121),(R (R (R Z4679 u50 50) u53 53) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4924 u22 22) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1125 u118 118),Z6082,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7604,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u7 Z338 7),(R (R Z5266 u22 22) u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1392 u92 92),(R (R Z6550 u28 28) u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2391 126),Z7796,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3670⟩,⟨⟨(R Z571 u28 28),(R (R (R Z5495 u50 50) u53 53) u114 114),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1749,(R Z6878 u108 108),Z1749,Z1749⟩,(R u56 Z2671 56),(R Z4091 u78 78)⟩,⟨⟨(R Z810 u78 78),Z5759,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1955,(R (R (R Z7250 u28 28) u92 92) u99 99),Z1955,Z1955⟩,(R u121 Z3047 121),(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4986 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1161 71),Z6282,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2238 u108 108),(R Z7708 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3472⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1544 126),Z6626,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2451 u127 127),(R Z7849 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3732⟩,⟨⟨Z653,(R (R Z5638 u50 50) u114 114),Z653,Z653⟩,⟨Z1790,(R (R Z6961 u28 28) u92 92),Z1790,Z1790⟩,Z2863,Z4279⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z5796 u50 50) u114 114),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u7 Z1993 7),(R (R Z7354 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3200 126),(R Z4798 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4848 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1002 84),(R (R Z5855 u50 50) u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2071,(R Z7464 u108 108),Z2071,Z2071⟩,Z3323⟩,⟨⟨(R Z295 u78 78),(R Z5029 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1239 57),Z6406,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,(R (R (R Z7751 u28 28) u92 92) u99 99),Z2259,Z2259⟩,Z3563⟩,⟨⟨Z503,(R (R Z5384 u50 50) u114 114),Z503,Z503⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z6738 u28 28) u74 74) u92 92),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R Z2503 u108 108),Z3858⟩,⟨⟨(R u71 Z739 71),(R Z5679 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1836,(R Z7074 u74 74),Z1836,Z1836⟩,(R u57 Z2946 57),(R (R Z4567 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4877 u50 50) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,Z5998,Z1056,Z1056⟩,⟨(R u121 Z2117 121),(R (R Z7588 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨(R u71 Z324 71),(R Z5206 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1340 u74 74) u92 92),(R (R Z6494 u28 28) u92 92),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨Z2330,Z7771,Z2330,Z2330⟩,Z3635⟩,⟨⟨Z546,Z5447,Z546,Z546⟩,⟨(R u65 Z1692 65),(R Z6849 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,(R Z3898 u78 78)⟩,⟨⟨Z790,(R (R (R Z5732 u38 38) u50 50) u114 114),Z790,Z790⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R (R Z7154 u74 74) u99 99) u108 108),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4691 u50 50) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z6126 u74 74),Z1129,Z1129⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z7646 u28 28) u92 92),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3430⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1487 93),(R (R Z6566 u28 28) u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2407,(R Z7808 u108 108),Z2407,Z2407⟩,Z3692⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),Z5588,(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,⟨(R Z1759 u114 114),(R (R Z6894 u74 74) u99 99),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u84 Z2702 84),(R (R Z4107 u53 53) u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5767 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R (R Z7255 u28 28) u92 92),Z1968,Z1968⟩,(R u121 Z3060 121),(R Z4772 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4992 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z6330,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,(R (R (R Z7734 u28 28) u92 92) u99 99),Z2243,Z2243⟩,Z3495⟩,⟨⟨(R u1 Z398 1),(R (R Z5306 u22 22) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1571,(R Z6642 u99 99),Z1571,Z1571⟩,Z2459,Z3739⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5643 u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1820,(R (R Z6996 u28 28) u92 92),Z1820,Z1820⟩,(R Z2874 u120 120),(R (R Z4291 u50 50) u114 114)⟩,⟨⟨(R u84 Z904 84),(R (R Z5805 u50 50) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2007 71),(R Z7393 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3206 126),Z4826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z944 84),(R (R Z5823 u50 50) u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2023 71),(R (R (R Z7446 u28 28) u92 92) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5007 u38 38) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z6354,Z1182,Z1182⟩,⟨Z2248,(R (R Z7740 u28 28) u92 92),Z2248,Z2248⟩,Z3505⟩,⟨⟨(R u65 Z431 65),Z5356,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1581 93),Z6662,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2477 u46 46) u64 64),Z3757⟩,⟨⟨(R u7 Z710 7),(R Z5661 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,(R Z7012 u108 108),Z1825,Z1825⟩,(R u56 (R u54 Z2882 54) 56),Z4431⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1012 84),(R Z5864 u53 53),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2080 u120 120),(R Z7484 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3341⟩,⟨⟨(R u7 Z304 7),(R (R Z5041 u78 78) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R Z6434 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2265,(R (R (R Z7759 u28 28) u92 92) u108 108),Z2265,Z2265⟩,Z3575⟩,⟨⟨Z522,(R (R Z5391 u50 50) u114 114),Z522,Z522⟩,⟨Z1652,(R (R Z6783 u28 28) u92 92),Z1652,Z1652⟩,(R u57 Z2522 57),Z3863⟩,⟨⟨(R u71 Z748 71),Z5691,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1857,(R (R Z7121 u74 74) u99 99),Z1857,Z1857⟩,(R u121 Z2952 121),(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4888 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z6018,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨(R u71 Z331 71),(R Z5248 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),Z6522,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2345 u125 125),(R Z7779 u99 99),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3647⟩,⟨⟨Z553,Z5474,Z553,Z553⟩,⟨(R Z1734 u38 38),Z6861,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2660 u99 99),(R (R Z4055 u22 22) u78 78)⟩,⟨⟨Z803,(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),Z803,Z803⟩,⟨Z1905,(R (R Z7178 u28 28) u92 92),Z1905,Z1905⟩,(R u57 Z3022 57),(R Z4741 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4947 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),Z6202,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,(R (R Z7689 u28 28) u92 92),Z2196,Z2196⟩,Z3449⟩,⟨⟨(R u71 Z363 71),(R Z5280 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6590,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2429,(R Z7825 u99 99),Z2429,Z2429⟩,Z3713⟩,⟨⟨(R Z620 u29 29),(R (R Z5611 u50 50) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1764 u114 114),Z6924,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4231 u22 22) u50 50) u114 114)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5775 u50 50) u53 53) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z7276 u99 99),Z1977,Z1977⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4782 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4838 u38 38),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z950 84),(R (R Z5838 u50 50) u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2048,(R (R Z7450 u28 28) u92 92),Z2048,Z2048⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z269 u38 38),(R Z5016 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1213 84),(R Z6374 u99 99),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2252,(R (R (R Z7744 u28 28) u92 92) u108 108),Z2252,Z2252⟩,Z3521⟩,⟨⟨Z453,Z5374,Z453,Z453⟩,⟨(R u93 Z1590 93),Z6682,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2488,Z3763⟩,⟨⟨(R u7 Z719 7),Z5667,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,(R (R Z7046 u74 74) u99 99),Z1829,Z1829⟩,(R u56 (R u54 Z2890 54) 56),(R Z4455 u53 53)⟩⟩,⟨⟨⟨Z35,(R Z4867 u127 127),Z35,Z35⟩,⟨(R u84 Z1019 84),(R Z5958 u74 74),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u57 Z2086 57),(R (R (R Z7524 u28 28) u92 92) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1288,(R (R Z6454 u28 28) u92 92),Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z7763 u28 28) u92 92) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3614⟩,⟨⟨Z529,(R (R Z5403 u50 50) u114 114),Z529,Z529⟩,⟨Z1656,(R (R (R Z6841 u28 28) u92 92) u99 99),Z1656,Z1656⟩,(R u121 Z2550 121),Z3875⟩,⟨⟨Z770,(R (R Z5696 u50 50) u114 114),Z770,Z770⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R (R (R Z7130 u28 28) u74 74) u92 92) u99 99),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R u121 Z2957 121),(R (R Z4652 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4893 u50 50) u114 114) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z6062 u28 28) u92 92),Z1114,Z1114⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7598 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R u7 Z335 7),(R (R Z5258 u22 22) u38 38),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1389 u92 92),(R (R Z6538 u28 28) u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2382 126),Z7788,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3661⟩,⟨⟨Z561,(R (R Z5488 u50 50) u114 114),Z561,Z561⟩,⟨Z1739,Z6872,Z1739,Z1739⟩,(R Z2664 u99 99),(R (R Z4079 u38 38) u78 78)⟩,⟨⟨(R Z807 u78 78),(R (R Z5755 u50 50) u114 114),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1923,(R (R Z7238 u28 28) u92 92),Z1923,Z1923⟩,(R u57 Z3032 57),(R (R (R Z4745 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4960 u50 50) u78 78) u114 114),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1148 7),(R Z6266 u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2215,(R (R Z7694 u28 28) u92 92),Z2215,Z2215⟩,Z3469⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6614 u108 108),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2448 u127 127),(R Z7843 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3722⟩,⟨⟨(R u93 Z641 93),Z5633,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1787,Z6938,Z1787,Z1787⟩,Z2825,(R Z4271 u38 38)⟩,⟨⟨Z859,(R (R Z5790 u50 50) u114 114),Z859,Z859⟩,⟨(R u7 Z1987 7),(R Z7300 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3120 u92 92) u108 108),(R (R Z4793 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4842,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),(R Z5843 u53 53),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2061,(R Z7457 u108 108),Z2061,Z2061⟩,Z3319⟩,⟨⟨Z289,(R (R (R Z5023 u50 50) u78 78) u114 114),Z289,Z289⟩,⟨(R u84 Z1225 84),Z6394,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2256,(R (R (R Z7748 u28 28) u92 92) u99 99),Z2256,Z2256⟩,Z3546⟩,⟨⟨Z460,(R Z5381 u127 127),Z460,Z460⟩,⟨Z1614,Z6702,Z1614,Z1614⟩,Z2500,Z3835⟩,⟨⟨(R u7 Z725 7),Z5673,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,(R (R Z7061 u74 74) u99 99),Z1833,Z1833⟩,(R u57 Z2940 57),(R (R (R Z4531 u38 38) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5986,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u57 Z2102 57),(R Z7535 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R Z5198 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1336 u92 92),Z6482,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2321 u61 61),(R (R Z7767 u28 28) u92 92),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3620⟩,⟨⟨Z543,Z5436,Z543,Z543⟩,⟨(R u1 Z1663 1),(R (R Z6845 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2619,Z3883⟩,⟨⟨Z779,(R (R (R Z5719 u38 38) u50 50) u114 114),Z779,Z779⟩,⟨(R Z1870 u108 108),(R (R (R Z7135 u28 28) u74 74) u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R u121 Z2964 121) u125 125),(R (R (R Z4680 u50 50) u53 53) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4927 u22 22) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u118 118),Z6090,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2167,(R (R Z7614 u99 99) u108 108),Z2167,Z2167⟩,Z3425⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,(R (R (R Z6554 u28 28) u92 92) u108 108),Z1393,Z1393⟩,⟨Z2401,(R Z7798 u99 99),Z2401,Z2401⟩,Z3689⟩,⟨⟨Z577,(R (R Z5497 u50 50) u114 114),Z577,Z577⟩,⟨Z1751,(R Z6879 u108 108),Z1751,Z1751⟩,(R u56 Z2672 56),(R Z4095 u78 78)⟩,⟨⟨Z811,(R Z5760 u127 127),Z811,Z811⟩,⟨Z1957,(R (R Z7252 u28 28) u92 92),Z1957,Z1957⟩,(R u121 Z3048 121),(R (R Z4750 u78 78) u127 127)⟩⟩,⟨⟨⟨Z189,(R (R Z4987 u53 53) u78 78),Z189,Z189⟩,⟨(R u71 Z1163 71),Z6286,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z7714 u99 99) u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3488⟩,⟨⟨Z387,(R (R (R Z5301 u22 22) u50 50) u114 114),Z387,Z387⟩,⟨Z1553,(R Z6630 u99 99),Z1553,Z1553⟩,⟨(R Z2452 u127 127),(R Z7850 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3733⟩,⟨⟨Z654,(R (R (R Z5639 u50 50) u53 53) u114 114),Z654,Z654⟩,⟨Z1791,(R (R Z6982 u28 28) u92 92),Z1791,Z1791⟩,Z2864,Z4280⟩,⟨⟨(R u84 Z891 84),Z5800,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1995 7),(R (R Z7357 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3202 126),Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4852 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1003 84),(R (R (R Z5856 u50 50) u114 114) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2074,(R (R Z7470 u99 99) u108 108),Z2074,Z2074⟩,Z3325⟩,⟨⟨Z296,(R (R (R Z5030 u50 50) u78 78) u114 114),Z296,Z296⟩,⟨(R u57 Z1245 57),(R (R Z6410 u28 28) u92 92),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2260,(R (R (R Z7752 u28 28) u92 92) u99 99),Z2260,Z2260⟩,Z3564⟩,⟨⟨Z514,Z5385,Z514,Z514⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6749,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2505 u108 108),Z3859⟩,⟨⟨(R u71 Z740 71),Z5680,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1837,(R (R Z7075 u74 74) u99 99),Z1837,Z1837⟩,(R u57 Z2947 57),(R (R Z4568 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4882 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1058 93),(R Z6002 u99 99),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2119 121),(R (R Z7589 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z6498,Z1341,Z1341⟩,⟨Z2336,(R Z7772 u108 108),Z2336,Z2336⟩,Z3641⟩,⟨⟨Z547,(R (R Z5448 u50 50) u114 114),Z547,Z547⟩,⟨(R u65 Z1694 65),(R Z6852 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2634,Z4003⟩,⟨⟨Z791,(R Z5736 u38 38),Z791,Z791⟩,⟨(R Z1897 u53 53),(R (R Z7155 u74 74) u99 99),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3018,(R (R (R Z4692 u50 50) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4932 u22 22) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z6130 u28 28) u74 74) u92 92),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u74 74),(R (R Z7647 u28 28) u92 92),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3437⟩,⟨⟨(R u7 Z343 7),(R Z5272 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1490 93),Z6570,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2409,Z7810,Z2409,Z2409⟩,Z3696⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),Z5589,(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨Z1760,(R (R Z6897 u74 74) u108 108),Z1760,Z1760⟩,(R u84 Z2712 84),(R (R Z4119 u78 78) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5768 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1971 u118 118),(R (R Z7256 u28 28) u92 92),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3071,(R Z4774 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4996 u50 50) u78 78) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6334 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,(R (R Z7736 u28 28) u92 92),Z2244,Z2244⟩,Z3498⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5309 u22 22) u53 53) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1572,(R Z6646 u99 99),Z1572,Z1572⟩,Z2461,Z3741⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5646 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1821,(R (R (R Z6997 u28 28) u92 92) u108 108),Z1821,Z1821⟩,(R (R Z2875 u120 120) u127 127),(R Z4311 u127 127)⟩,⟨⟨(R Z915 u114 114),(R (R (R Z5806 u50 50) u114 114) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2012 71),(R (R Z7413 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3209 126),Z4828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4834 u53 53),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5824 u50 50) u53 53) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2030,(R (R Z7447 u28 28) u92 92),Z2030,Z2030⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5010 u38 38) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1191 56),Z6358,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2249,(R (R (R Z7741 u28 28) u92 92) u99 99),Z2249,Z2249⟩,Z3506⟩,⟨⟨Z446,(R (R Z5357 u50 50) u114 114),Z446,Z446⟩,⟨(R u93 Z1582 93),Z6666,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2480 u46 46) u64 64),Z3759⟩,⟨⟨(R u7 Z713 7),Z5663,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1826,(R (R Z7018 u99 99) u108 108),Z1826,Z1826⟩,(R u56 Z2884 56),Z4439⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4862 u50 50) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1015 84),(R Z5868 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z2081 u120 120),Z7486,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3351⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5042 u50 50) u78 78) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),Z6438,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2266,(R (R Z7760 u28 28) u92 92),Z2266,Z2266⟩,Z3609⟩,⟨⟨Z523,(R Z5396 u127 127),Z523,Z523⟩,⟨(R Z1653 u92 92),(R (R Z6808 u28 28) u92 92),(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R u121 Z2544 121),Z3864⟩,⟨⟨(R u71 Z749 71),(R Z5692 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1860,(R Z7125 u74 74),Z1860,Z1860⟩,(R u121 Z2953 121),(R (R Z4627 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4889 u50 50) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z6022,Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R (R Z7594 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1379,Z6526,Z1379,Z1379⟩,⟨(R Z2346 u125 125),(R Z7780 u99 99),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3649⟩,⟨⟨Z555,(R (R Z5475 u50 50) u114 114),Z555,Z555⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z6864 u99 99),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,Z2661,(R Z4059 u78 78)⟩,⟨⟨Z804,(R (R Z5743 u38 38) u53 53),Z804,Z804⟩,⟨Z1911,(R (R Z7192 u28 28) u92 92),Z1911,Z1911⟩,(R u57 Z3029 57),(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4950 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1143 7),Z6222,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R (R (R Z7690 u28 28) u92 92) u99 99),Z2198,Z2198⟩,Z3451⟩,⟨⟨(R u71 Z364 71),(R Z5283 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6594,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2432,(R (R Z7828 u99 99) u108 108),Z2432,Z2432⟩,Z3715⟩,⟨⟨Z621,(R (R Z5619 u50 50) u114 114),Z621,Z621⟩,⟨Z1768,(R Z6925 u99 99),Z1768,Z1768⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4240 u22 22) u53 53)⟩,⟨⟨(R u65 Z851 65),(R (R Z5777 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R Z7287 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3102,Z4787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5839 u50 50) u53 53) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2052 u38 38),(R (R Z7451 u28 28) u92 92),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5019 u78 78),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1219 84),Z6378,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2253,(R (R Z7745 u28 28) u92 92),Z2253,Z2253⟩,Z3524⟩,⟨⟨Z456,(R (R Z5376 u50 50) u114 114),Z456,Z456⟩,⟨(R u93 Z1591 93),(R Z6690 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2489,Z3787⟩,⟨⟨(R u7 Z720 7),Z5670,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1830,(R Z7050 u74 74),Z1830,Z1830⟩,(R u56 (R u54 Z2891 54) 56),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5970,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u57 Z2089 57),(R (R Z7526 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357⟩,⟨⟨(R u7 Z316 7),(R (R Z5047 u53 53) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6462,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z7764 u28 28) u92 92) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3615⟩,⟨⟨Z535,(R (R (R Z5404 u50 50) u53 53) u114 114),Z535,Z535⟩,⟨(R Z1657 u92 92),(R (R Z6842 u28 28) u92 92),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R u121 Z2551 121),Z3880⟩,⟨⟨Z771,(R (R (R Z5697 u50 50) u114 114) u127 127),Z771,Z771⟩,⟨(R Z1867 u99 99),(R (R (R Z7132 u28 28) u74 74) u92 92),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u121 Z2961 121),(R (R Z4675 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4897 u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1116,Z6070,Z1116,Z1116⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7601 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3420⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1390 u92 92),(R (R (R Z6542 u28 28) u92 92) u99 99),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2386 126),(R Z7791 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩,⟨⟨Z564,Z5489,Z564,Z564⟩,⟨Z1740,(R Z6874 u108 108),Z1740,Z1740⟩,(R Z2665 u99 99),(R Z4086 u78 78)⟩,⟨⟨(R Z808 u78 78),Z5756,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1951,(R (R Z7248 u28 28) u92 92),Z1951,Z1951⟩,(R u57 Z3034 57),(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4982 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1149 7),Z6270,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z7695 u28 28) u92 92),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3470⟩,⟨⟨(R u71 Z368 71),(R Z5296 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1539 126),Z6618,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2449,(R Z7844 u108 108),Z2449,Z2449⟩,Z3725⟩,⟨⟨(R u93 Z644 93),Z5636,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1788,(R Z6939 u99 99),Z1788,Z1788⟩,(R u56 Z2830 56),Z4275⟩,⟨⟨Z864,(R Z5792 u53 53),Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z7303 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3121 u92 92) u108 108),Z4794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4843 u50 50) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z999 84),(R Z5846 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2067,Z7458,Z2067,Z2067⟩,Z3320⟩,⟨⟨Z292,(R Z5024 u78 78),Z292,Z292⟩,⟨(R Z1232 u120 120),Z6398,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2257,(R (R (R Z7749 u28 28) u92 92) u99 99),Z2257,Z2257⟩,Z3548⟩,⟨⟨Z462,Z5382,Z462,Z462⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6706,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2501 u108 108),Z3837⟩,⟨⟨(R u71 Z733 71),(R (R Z5674 u50 50) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1834,(R (R Z7064 u74 74) u108 108),Z1834,Z1834⟩,(R u57 Z2941 57),Z4554⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4875 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R (R Z5990 u28 28) u92 92),Z1053,Z1053⟩,⟨(R u121 Z2112 121),(R (R Z7568 u28 28) u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3375⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5202 u22 22) u50 50) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1337 u74 74) u92 92),Z6486,(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨Z2323,(R (R Z7768 u28 28) u92 92),Z2323,Z2323⟩,Z3632⟩,⟨⟨Z544,(R (R Z5437 u50 50) u114 114),Z544,Z544⟩,⟨(R u1 Z1666 1),(R (R Z6846 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2620,Z3885⟩,⟨⟨Z780,(R Z5720 u38 38),Z780,Z780⟩,⟨Z1871,(R (R (R Z7136 u28 28) u74 74) u92 92),Z1871,Z1871⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4687 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4928 u22 22) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u118 118),Z6094,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2183 u108 108),(R Z7616 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3427⟩,⟨⟨(R u7 Z340 7),(R Z5268 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1476 93),(R (R Z6558 u28 28) u92 92),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2402,(R (R Z7799 u99 99) u108 108),Z2402,Z2402⟩,Z3690⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R (R (R Z5498 u50 50) u114 114) u127 127),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨Z1753,Z6881,Z1753,Z1753⟩,(R u56 Z2683 56),(R (R (R Z4099 u50 50) u78 78) u114 114)⟩,⟨⟨(R u1 Z814 1),Z5761,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1961,(R (R (R Z7253 u28 28) u92 92) u108 108),Z1961,Z1961⟩,(R u121 Z3058 121),(R Z4768 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z4989 u78 78),Z194,Z194⟩,⟨(R u71 Z1165 71),Z6306,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7716 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3489⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1559,(R Z6634 u99 99),Z1559,Z1559⟩,(R Z2453 u127 127),Z3735⟩,⟨⟨Z657,(R (R Z5641 u50 50) u114 114),Z657,Z657⟩,⟨Z1818,(R Z6985 u99 99),Z1818,Z1818⟩,(R (R Z2872 u120 120) u127 127),Z4283⟩,⟨⟨(R u84 Z901 84),(R (R Z5802 u50 50) u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1996 7),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3203 126),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4853 u38 38) u50 50) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5858 u50 50) u53 53) u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2077 u120 120),(R Z7472 u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3326⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5036 u50 50) u78 78) u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1265 121),Z6418,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,(R (R (R Z7753 u28 28) u92 92) u99 99),Z2261,Z2261⟩,Z3566⟩,⟨⟨Z515,Z5388,Z515,Z515⟩,⟨Z1635,(R (R Z6754 u28 28) u92 92),Z1635,Z1635⟩,(R Z2506 u108 108),Z3860⟩,⟨⟨(R u71 Z742 71),(R (R Z5681 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1838,(R (R Z7078 u74 74) u108 108),Z1838,Z1838⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4883 u50 50) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1064 93),Z6006,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2121 121),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3382⟩,⟨⟨(R u71 Z326 71),(R Z5217 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z6502,Z1358,Z1358⟩,⟨Z2339,Z7775,Z2339,Z2339⟩,Z3642⟩,⟨⟨Z548,(R Z5453 u127 127),Z548,Z548⟩,⟨(R u65 Z1695 65),(R Z6856 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2635,(R (R Z4026 u50 50) u114 114)⟩,⟨⟨Z794,(R (R (R Z5738 u38 38) u50 50) u114 114),Z794,Z794⟩,⟨Z1899,(R (R Z7163 u74 74) u108 108),Z1899,Z1899⟩,(R u57 Z3019 57),(R Z4716 u53 53)⟩⟩,⟨⟨⟨Z141,(R Z4940 u78 78),Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z6162 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R (R Z7648 u28 28) u92 92) u108 108),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z3443⟩,⟨⟨(R u7 Z344 7),(R Z5275 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6574 u99 99),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2413,(R Z7812 u108 108),Z2413,Z2413⟩,Z3707⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z5592 u50 50) u114 114),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R Z1761 u114 114),(R Z6910 u99 99),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R (R Z2713 u114 114) u120 120),(R Z4191 u22 22)⟩,⟨⟨(R u65 Z843 65),Z5772,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1974 u118 118),(R Z7258 u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3092 u58 58) u64 64),(R Z4777 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5003 u38 38) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z6338,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,(R (R (R Z7737 u28 28) u92 92) u108 108),Z2245,Z2245⟩,Z3500⟩,⟨⟨(R u65 Z427 65),(R (R Z5321 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1574 u29 29),(R Z6650 u99 99),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2463,Z3750⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5649 u53 53) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1822,(R (R Z6998 u28 28) u92 92),Z1822,Z1822⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4347 u50 50) u114 114)⟩,⟨⟨Z917,(R Z5810 u127 127),Z917,Z917⟩,⟨(R u71 Z2013 71),(R (R Z7434 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4836,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z947 84),(R (R Z5826 u50 50) u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u56 Z2038 56),(R (R Z7448 u28 28) u92 92),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u126 Z3302 126)⟩,⟨⟨Z247,(R Z5013 u78 78),Z247,Z247⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z6362 u28 28) u92 92),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2250,(R (R Z7742 u28 28) u92 92),Z2250,Z2250⟩,Z3517⟩,⟨⟨Z450,(R Z5364 u38 38),Z450,Z450⟩,⟨Z1584,Z6670,Z1584,Z1584⟩,Z2482,Z3760⟩,⟨⟨(R u7 Z714 7),Z5665,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,(R Z7031 u108 108),Z1827,Z1827⟩,(R u56 Z2885 56),(R (R Z4447 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5871 u53 53) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z2082 u120 120),(R (R Z7491 u28 28) u92 92),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3352⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z5043 u50 50) u53 53) u78 78) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6442,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2295,(R (R Z7761 u28 28) u92 92),Z2295,Z2295⟩,Z3611⟩,⟨⟨Z525,(R (R Z5397 u50 50) u114 114),Z525,Z525⟩,⟨(R Z1654 u92 92),(R (R Z6839 u28 28) u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u121 Z2547 121),Z3866⟩,⟨⟨(R u71 Z751 71),(R (R Z5693 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1863,(R (R (R Z7128 u28 28) u74 74) u92 92),Z1863,Z1863⟩,(R u121 Z2955 121),(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4890 u50 50) u53 53) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z6026,Z1108,Z1108⟩,⟨Z2136,(R (R Z7595 u28 28) u92 92),Z2136,Z2136⟩,Z3390⟩,⟨⟨(R u71 Z333 71),(R Z5256 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,Z6530,Z1384,Z1384⟩,⟨(R u126 Z2377 126),(R Z7781 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3651⟩,⟨⟨Z557,(R Z5480 u127 127),Z557,Z557⟩,⟨(R Z1736 u50 50),(R (R Z6865 u99 99) u108 108),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z2662 u99 99),(R Z4063 u78 78)⟩,⟨⟨(R Z805 u78 78),Z5753,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1919,Z7199,Z1919,Z1919⟩,(R u57 Z3030 57),(R Z4743 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4951 u78 78) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1145 7),Z6226,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R (R Z7692 u28 28) u92 92),Z2207,Z2207⟩,Z3452⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5286 u22 22) u50 50) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6602 u99 99),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2434,(R (R Z7829 u99 99) u108 108),Z2434,Z2434⟩,Z3716⟩,⟨⟨(R Z625 u29 29),(R (R Z5626 u50 50) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1771,(R Z6928 u108 108),Z1771,Z1771⟩,(R (R Z2769 u118 118) u125 125),Z4255⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5778 u50 50) u114 114) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R (R Z7297 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3118 u108 108),Z4790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R (R Z5841 u50 50) u114 114),Z958,Z958⟩,⟨Z2057,(R (R Z7452 u28 28) u92 92),Z2057,Z2057⟩,Z3317⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5020 u78 78) u127 127),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1220 84),(R Z6386 u108 108),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2254,(R (R Z7746 u28 28) u92 92),Z2254,Z2254⟩,Z3525⟩,⟨⟨Z457,Z5377,Z457,Z457⟩,⟨(R Z1604 u127 127),(R Z6694 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2490,Z3823⟩,⟨⟨(R u7 Z722 7),(R Z5671 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,(R (R (R Z7058 u28 28) u74 74) u92 92),Z1831,Z1831⟩,(R u56 (R u54 Z2894 54) 56),(R (R Z4492 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4869,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5974,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u57 Z2095 57),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3359⟩,⟨⟨(R u7 Z317 7),(R (R Z5050 u78 78) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6466 u99 99),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z7765 u28 28) u92 92) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3616⟩,⟨⟨Z540,(R (R Z5406 u50 50) u114 114),Z540,Z540⟩,⟨(R Z1658 u92 92),(R (R Z6843 u28 28) u92 92),(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R Z2556 u114 114),Z3881⟩,⟨⟨Z774,(R (R (R Z5711 u38 38) u50 50) u114 114),Z774,Z774⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R (R (R Z7133 u28 28) u74 74) u92 92) u108 108),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u121 Z2962 121),(R (R Z4676 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4921 u22 22) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u118 118),(R Z6074 u99 99),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7603,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u7 Z337 7),(R (R Z5263 u22 22) u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1391 u92 92),(R (R Z6546 u28 28) u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2388 126),(R Z7793 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3665⟩,⟨⟨(R Z569 u28 28),(R (R Z5494 u50 50) u114 114),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1743,Z6876,Z1743,Z1743⟩,Z2666,(R Z4088 u78 78)⟩,⟨⟨Z809,(R Z5757 u53 53),Z809,Z809⟩,⟨Z1954,(R (R Z7249 u28 28) u92 92),Z1954,Z1954⟩,(R u121 Z3046 121),(R (R Z4747 u53 53) u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4985 u50 50) u78 78) u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1158 71),Z6274,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z7696 u28 28) u92 92),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3471⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1541 126),Z6622,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2450 u127 127),Z7846,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3729⟩,⟨⟨(R Z647 u78 78),(R Z5637 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1789,(R Z6942 u108 108),Z1789,Z1789⟩,(R u56 Z2833 56),Z4278⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z5794,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u7 Z1992 7),(R (R Z7322 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3123 u92 92) u108 108),Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z5853 u50 50) u53 53) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2069,(R Z7461 u99 99),Z2069,Z2069⟩,Z3321⟩,⟨⟨(R Z294 u78 78),(R Z5027 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1235,Z6402,Z1235,Z1235⟩,⟨Z2258,(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),Z2258,Z2258⟩,Z3550⟩,⟨⟨Z493,Z5383,Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6710,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2502 u108 108),Z3854⟩,⟨⟨(R u71 Z736 71),Z5678,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1835,(R (R (R Z7072 u28 28) u74 74) u92 92),Z1835,Z1835⟩,(R u57 Z2945 57),Z4556⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),Z5994,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2115 121),(R (R Z7578 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3376⟩,⟨⟨(R u71 Z322 71),(R (R Z5204 u22 22) u53 53),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1338 u74 74) u92 92),Z6490,(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨Z2325,(R Z7769 u99 99),Z2325,Z2325⟩,Z3633⟩,⟨⟨Z545,Z5438,Z545,Z545⟩,⟨(R u1 Z1672 1),Z6848,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z3886⟩,⟨⟨Z783,(R (R (R Z5726 u38 38) u50 50) u114 114),Z783,Z783⟩,⟨(R Z1893 u38 38),(R (R Z7148 u74 74) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4688 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4930 u22 22) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u118 118),(R Z6114 u74 74),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R (R Z7645 u28 28) u92 92) u99 99),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,Z3428⟩,⟨⟨(R u7 Z341 7),(R Z5270 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1481 93),(R (R Z6562 u28 28) u92 92),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2404,(R Z7801 u99 99),Z2404,Z2404⟩,Z3691⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z5502 u127 127),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1756,(R (R (R Z6891 u28 28) u74 74) u92 92),Z1756,Z1756⟩,(R u84 Z2701 84),(R (R (R Z4100 u50 50) u78 78) u114 114)⟩,⟨⟨(R u1 Z817 1),(R (R Z5762 u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,(R (R Z7254 u28 28) u92 92),Z1963,Z1963⟩,(R u121 Z3059 121),(R Z4771 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4990 u78 78) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z6310 u28 28) u92 92),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2241 u99 99),(R (R Z7733 u28 28) u92 92),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3491⟩,⟨⟨(R u1 Z392 1),(R (R Z5303 u22 22) u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1560,(R (R Z6638 u99 99) u108 108),Z1560,Z1560⟩,Z2454,Z3737⟩,⟨⟨Z663,(R (R (R Z5642 u50 50) u114 114) u127 127),Z663,Z663⟩,⟨Z1819,(R (R (R Z6994 u28 28) u92 92) u99 99),Z1819,Z1819⟩,(R (R Z2873 u120 120) u127 127),(R (R Z4289 u50 50) u114 114)⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5803 u50 50) u53 53) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1997 7),(R (R Z7359 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3205 126),(R (R Z4807 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),(R (R (R (R Z5859 u50 50) u53 53) u114 114) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2078,Z7481,Z2078,Z2078⟩,Z3333⟩,⟨⟨(R u7 Z302 7),(R Z5037 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6422 u99 99),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2262,(R (R Z7754 u28 28) u92 92),Z2262,Z2262⟩,Z3570⟩,⟨⟨Z517,(R Z5389 u127 127),Z517,Z517⟩,⟨Z1640,(R (R Z6769 u28 28) u92 92),Z1640,Z1640⟩,Z2507,Z3861⟩,⟨⟨(R u71 Z745 71),(R Z5686 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1844,(R (R (R Z7097 u28 28) u74 74) u92 92),Z1844,Z1844⟩,(R u121 Z2949 121),(R (R Z4599 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1067 93),Z6010,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2123 121),(R (R Z7591 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3384⟩,⟨⟨(R u71 Z329 71),(R Z5240 u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z6506 u99 99),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),(R Z7777 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3644⟩,⟨⟨Z550,(R (R (R Z5458 u38 38) u50 50) u114 114),Z550,Z550⟩,⟨(R Z1706 u99 99),Z6858,(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2638,(R (R Z4027 u50 50) u114 114)⟩,⟨⟨Z801,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),Z801,Z801⟩,⟨Z1900,(R Z7164 u74 74),Z1900,Z1900⟩,(R u57 Z3020 57),(R (R Z4734 u22 22) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4944 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),Z6190,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,(R (R Z7649 u28 28) u92 92),Z2189,Z2189⟩,Z3445⟩,⟨⟨(R u71 Z361 71),(R (R Z5276 u22 22) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6578,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2423,(R Z7813 u108 108),Z2423,Z2423⟩,Z3708⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z5602 u38 38) u50 50) u114 114),(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,⟨(R Z1762 u114 114),Z6919,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2761,(R (R Z4212 u22 22) u38 38)⟩,⟨⟨(R u65 Z845 65),(R Z5773 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1975 u118 118),(R Z7261 u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4778 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5005 u38 38) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z6342,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2246,(R (R Z7738 u28 28) u92 92),Z2246,Z2246⟩,Z3501⟩,⟨⟨(R u65 Z428 65),(R (R Z5346 u50 50) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u29 29),Z6654,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2472,Z3752⟩,⟨⟨Z705,(R Z5653 u38 38),Z705,Z705⟩,⟨Z1823,(R (R Z6999 u28 28) u92 92),Z1823,Z1823⟩,(R u56 (R u54 Z2879 54) 56),(R (R Z4348 u50 50) u114 114)⟩,⟨⟨(R Z938 u20 20),(R (R Z5817 u50 50) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z7444 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3231,Z4831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24008 ok24008)
