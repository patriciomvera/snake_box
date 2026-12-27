import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s23902 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116991672963498036) (lf 90117) (lf 90117)) (node (lf 810742502000967812) (lf 9150666023434607001652) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575865442438) (lf 6125039689778361270292) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8120770601)) (node (node (lf 1269899) (lf 819254) (lf 1269899) (lf 1269899)) (node (lf 11068316686594672508940) (lf 954868679756546112) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 6375989319) (lf 7986798647)) (node (node (lf 10403094675) (lf 1008892084880998428) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 1053968763756265544) (lf 3557187605) (lf 3557187605)) (lf 119311441748119) (lf 3195179)) (node (node (lf 4228128799) (lf 8043735273822407524396) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 1103489671851704356) (lf 106115691405471) (lf 106115691405471)) (lf 14967038159) (lf 3391845))) (node (node (node (lf 1335431) (lf 1117009265149542484) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 128649974579254) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 7969876238833885413418) (lf 48933166948361) (lf 48933166948361)) (lf 16175177901)) (node (node (lf 7527046286980976582794) (lf 13690830920) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 8486457142587358347328) (lf 4228243499) (lf 4228243499)) (lf 101553310987325458780586000) (lf 3195139)) (node (node (lf 117108525670533) (lf 1116985074618269736) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 9150566961834990714964) (lf 3691307031) (lf 3691307031)) (lf 66526963769431) (lf 3359035)) (node (node (lf 14966579351) (lf 981883680853508148) (lf 14966579351) (lf 14966579351)) (node (lf 12953567392) (lf 5682227753418909384712) (lf 12953567392) (lf 12953567392)) (lf 123709958062240) (lf 3359091))) (node (node (node (lf 11074084997) (lf 11274731560) (lf 11074084997) (lf 11074084997)) (node (lf 3288670217) (lf 1035945568885194806) (lf 3288670217) (lf 3288670217)) (lf 129206509461699) (lf 1974385)) (node (node (lf 1302667) (lf 14227898452) (lf 1302667) (lf 1302667)) (node (lf 91882494582086001678942224) (lf 9150620994035402981440) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5839167571) (lf 3211535)) (node (node (lf 1269787) (lf 9150395803058917769260) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9150666044325327929434) (lf 1531963) (lf 1531963)) (lf 52232909840411) (lf 3293511)) (node (node (lf 1008911880453079196) (lf 8633941016587685855284) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8338874188302428700867) (lf 7305793433487435923464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6778806341) (lf 9060286475))) (node (node (node (lf 1122313) (lf 12080185396) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1080992560946430006) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 130305886871693) (lf 2007219)) (node (node (lf 5436219409) (lf 136354877866086) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 117654455763016) (lf 132504104607889) (lf 132504104607889)) (lf 12544308434414017740820) (lf 3326235)) (node (node (lf 18143888236565) (lf 8043645201829859950636) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124085) (lf 1103475376321282056) (lf 4094124085) (lf 4094124085)) (lf 12913153249393488019486) (lf 3490133)) (node (node (lf 8338730055520019054755) (lf 8855392017465150701620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924366468) (lf 7453151215494289850380) (lf 116561924366468) (lf 116561924366468)) (lf 6913040457) (lf 16644137080)))) (node (node (node (node (lf 155659) (lf 116557292929078) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 954868679756480566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 7305793441184017317910) (lf 4899528773) (lf 4899528773)) (lf 1630370142498865226)) (node (node (lf 42334217805837) (lf 12482838586) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1053947873035092032) (lf 97318390243469) (lf 97318390243469)) (lf 1712335) (lf 2040052)) (node (node (lf 12013723795) (lf 9150539909450900865052) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 1117021358502264904) (lf 33538661720085) (lf 33538661720085)) (lf 122609976631495) (lf 3522861)) (node (node (lf 6375596059) (lf 9150548925446248644652) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 1103486373450989606) (lf 12819325103) (lf 12819325103)) (lf 53332690018385) (lf 3539301))) (node (node (node (lf 1597579) (lf 1080990363735162982) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 112156897542198) (lf 3288670247) (lf 3288670247)) (node (lf 5436416009) (lf 7674755369545411149892) (lf 5436416009) (lf 5436416009)) (lf 1974507)) (node (node (lf 385035) (lf 15033172040) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 8265105220901695832128) (lf 12819243183) (lf 12819243183)) (lf 132505178595533) (lf 3318163)) (node (node (lf 954848892909928580) (lf 1035920280117870632) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362526773) (lf 9150639019429028773972) (lf 4362526773) (lf 4362526773)) (lf 66526426865737) (lf 3244351)) (node (node (lf 10625612834976808796176) (lf 1053941275965177908) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 5903624711100845686792) (lf 4765294659) (lf 4765294659)) (lf 1859683) (lf 3252619))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 119853479051318) (lf 97318121824393) (lf 97318121824393)) (lf 8634058123378647646346) (lf 16175177905)) (node (node (lf 1695879) (lf 14362116182) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 963882476215304264) (lf 106114751783085) (lf 106114751783085)) (lf 14698586323) (lf 3326223)) (node (node (lf 102815008792731) (lf 954857684640120876) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665770) (lf 1080990361923141732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12765696388194831515674) (lf 3342667)) (node (node (lf 2617548835) (lf 954862082686779444) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 7969885227341442498568) (lf 55530505183301) (lf 55530505183301)) (lf 6913024039) (lf 12483387450))) (node (node (node (lf 9740205152082650513412) (lf 123157382692916) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8633859947400709554314) (lf 9150449853951027707962) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 130305886822541) (lf 134155586912434)) (node (node (lf 14026940557) (lf 7084324429206577840156) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 119853479051336) (lf 1466419) (lf 1466419)) (lf 1098997070630109380) (lf 3244321)) (node (node (lf 10478020865789331144716) (lf 8855301941074556616748) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 666609718919331852) (lf 4362575917) (lf 4362575917)) (lf 15101321435) (lf 3440987)) (node (node (lf 55528894275589) (lf 8855401024664405458996) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 6125012663782550487052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121016393) (lf 1116985075893731368)))) (node (node (node (node (lf 548883) (lf 136348502523958) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1080969471201902646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 7231844337501482516506) (lf 44535120453641) (lf 44535120453641)) (lf 15772442795)) (node (node (lf 112710479126669) (lf 116561118134336) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907620) (lf 7896125303430559924288) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14966972615) (lf 1007675)) (node (node (lf 1220629) (lf 9150638988642703196188) (lf 1220629) (lf 1220629)) (node (lf 134152566751380) (lf 9150593979034708475980) (lf 134152566751380) (lf 134152566751380)) (lf 972895731106496662) (lf 3260721)) (node (node (lf 10805829787) (lf 9150620983040286703660) (lf 10805829787) (lf 10805829787)) (node (lf 4362592305) (lf 1103496269324222506) (lf 4362592305) (lf 4362592305)) (lf 1585320401457315872) (lf 3441003))) (node (node (node (lf 7158066364012550996100) (lf 1117024658312331376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 335911) (lf 981901273039798326) (lf 335911) (lf 335911)) (lf 99740291179273090748661770) (lf 1925351)) (node (node (lf 647199) (lf 16107044936) (lf 647199) (lf 647199)) (node (lf 1433771) (lf 8634058116775067467840) (lf 1433771) (lf 1433771)) (lf 132505178579089) (lf 3178761)) (node (node (lf 47832446984211) (lf 9150666016837537234984) (lf 47832446984211) (lf 47832446984211)) (node (lf 8120705079) (lf 8634085150467459645526) (lf 8120705079) (lf 8120705079)) (lf 136904298930391) (lf 3408193)) (node (node (lf 123705863954589) (lf 864790089333997620) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 5903651732698609958920) (lf 13624713411) (lf 13624713411)) (lf 6778806307) (lf 3375485))) (node (node (node (lf 73735) (lf 136350717116456) (lf 73735) (lf 73735)) (node (lf 92919873962120) (lf 1117012562409111606) (lf 92919873962120) (lf 92919873962120)) (lf 44535388921869) (lf 958563)) (node (node (lf 7600842271574581133446) (lf 14630551642) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766697) (lf 1080976068271767624) (lf 106114751766697) (lf 106114751766697)) (lf 14430134467) (lf 3277079)) (node (node (lf 120409073885339) (lf 1053936877918666796) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 1117024657037197412) (lf 105015911276699) (lf 105015911276699)) (lf 122060489244826) (lf 3178833)) (node (node (lf 11476967587) (lf 98962757976116) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 5903624713299868942348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 65427854647335) (lf 14228217940))) (node (node (node (lf 756683911430455428) (lf 136351522422836) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417261) (lf 1116994970222919738) (lf 1417261) (lf 1417261)) (lf 1062962225558880396) (lf 958549)) (node (node (lf 11879587985) (lf 85766739247132) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 1035951066443415624) (lf 3691405347) (lf 3691405347)) (lf 1098997070629994644) (lf 3195173)) (node (node (lf 88521223348365) (lf 94564711465004) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094009373) (lf 1103473178237517846) (lf 4094009373) (lf 4094009373)) (lf 123710025162911) (lf 3277151)) (node (node (lf 99517413499043) (lf 9150566944242804670516) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 7231844329804901122060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584129097) (lf 864790093561856052)))) (node (node (node (node (lf 1204357) (lf 1117004866834595916) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 117653516124214) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933703852101) (lf 7674728331454972461094) (lf 48933703852101) (lf 48933703852101)) (lf 16175177963)) (node (node (lf 112711552966797) (lf 12885721152) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 9150503900445091135552) (lf 3288719403) (lf 3288719403)) (lf 53331750395977) (lf 1827007)) (node (node (lf 10182836931262867980292) (lf 954855485617012776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691405335) (lf 9150666036628746534988) (lf 3691405335) (lf 3691405335)) (lf 53332287348821) (lf 3473717)) (node (node (lf 10671579287) (lf 98960878780468) (lf 10671579287) (lf 10671579287)) (node (lf 11806208975238779502624) (lf 1103500669115629636) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 123710025179297) (lf 3285391))) (node (node (node (lf 4630585349) (lf 10469802012) (lf 4630585349) (lf 4630585349)) (node (lf 335909) (lf 1053958868151468086) (lf 335909) (lf 335909)) (lf 120410282221763) (lf 1925295)) (node (node (lf 1187975) (lf 136353133035596) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 8855446067257749012544) (lf 1450033) (lf 1450033)) (lf 1080978823360118928) (lf 3293449)) (node (node (lf 10256777044239291965446) (lf 7896017206044386557996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120606761) (lf 9150593986731289870426) (lf 8120606761) (lf 8120606761)) (lf 136354006221012) (lf 3162439)) (node (node (lf 123708011454621) (lf 8043645206227906461748) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161600707) (lf 7231871349203642138632) (lf 14161600707) (lf 14161600707)) (lf 15504007331) (lf 3473789))) (node (node (node (lf 1122439) (lf 123156845821996) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 128649974808630) (lf 58827831877675) (lf 58827831877675)) (lf 1495239061920104460) (lf 974899)) (node (node (lf 3288473609) (lf 136354475212896) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 1035944469373550664) (lf 132503030833297) (lf 132503030833297)) (lf 8043744303020015894674) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 9150422824656682041388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155389082) (lf 134699302215688) (lf 104466155389082) (lf 104466155389082)) (lf 1826911) (lf 3342673)) (node (node (lf 12013854883) (lf 9150503893848021368884) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 6493920523659648335884) (lf 954875284410613892) (lf 954875284410613892)) (lf 15503777959) (lf 15704612970))) (node (node (node (lf 221195) (lf 14227767350) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1116994970223149114) (lf 24741897609229) (lf 24741897609229)) (lf 5436465223) (lf 2007221)) (node (node (lf 1204243) (lf 864776895194464284) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 126450683117640) (lf 12550824099) (lf 12550824099)) (lf 52232641470535) (lf 3260711)) (node (node (lf 87971467526284) (lf 1116987273641525292) (lf 87971467526284) (lf 87971467526284)) (node (lf 11732417495893935570974) (lf 1103473178908606496) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 14967070935) (lf 3440993)) (node (node (lf 99517413499013) (lf 1080962874132430900) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 7674728317161321299980) (lf 127008023109831) (lf 127008023109831)) (lf 6778593321) (lf 1008905281637974068))))) (node (node (node (node (node (lf 155653) (lf 105562176487478) (lf 155653) (lf 155653)) (node (lf 810742502202318980) (lf 102259413696566) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466157489704943750) (lf 7231844334202947633172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13282160192310947151912)) (node (node (lf 1400971) (lf 15704342582) (lf 1400971) (lf 1400971)) (node (lf 11068316684945203691532) (lf 963875879145504832) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 14027448523) (lf 7986667575)) (node (node (lf 12013707411) (lf 85768618442780) (lf 12013707411) (lf 12013707411)) (node (lf 4094074917) (lf 1080990361923141704) (lf 4094074917) (lf 4094074917)) (lf 122610110881991) (lf 3309867)) (node (node (lf 6375612447) (lf 8634031084182186917932) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 1103496268921569316) (lf 12953575611) (lf 12953575611)) (lf 14967038111) (lf 3424613))) (node (node (node (lf 1597575) (lf 1117012563415990362) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 131948912115766) (lf 2751782949) (lf 2751782949)) (node (lf 4899512329) (lf 7674755355251759988778) (lf 4899512329) (lf 4899512329)) (lf 15906480301)) (node (node (lf 7527046286980775231620) (lf 14227767368) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 8634031095177303195712) (lf 4228243495) (lf 4228243495)) (lf 101553901283135817486237712) (lf 3227907)) (node (node (lf 117110136348821) (lf 7822338313941447966760) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 9150593983432754987092) (lf 34638307680295) (lf 34638307680295)) (lf 66526426882121) (lf 3440955)) (node (node (lf 14966841503) (lf 1008905279020384308) (lf 14966841503) (lf 14966841503)) (node (lf 106115624206496) (lf 5903588682303826657288) (lf 106115624206496) (lf 106115624206496)) (lf 123709957996704) (lf 3424627))) (node (node (node (lf 13221568645) (lf 102265856147496) (lf 13221568645) (lf 13221568645)) (node (lf 335881) (lf 1080981565829988406) (lf 335881) (lf 335881)) (lf 129207314768067) (lf 7583965233)) (node (node (lf 1433739) (lf 131955623329876) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491159056) (lf 8855491103254022799424) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 6107603027) (lf 3244303)) (node (node (lf 50031738724379) (lf 864785690750533676) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064422427) (lf 9150621011627589025888) (lf 33539064422427) (lf 33539064422427)) (lf 50033349713947) (lf 3342663)) (node (node (lf 1008911880453079184) (lf 8855301945472603127860) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 7674728314962298044424) (lf 1613893) (lf 1613893)) (lf 6778560549) (lf 10470121500))) (node (node (node (lf 9740061023700435124228) (lf 116560312827956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 1117021358502264886) (lf 102816082665643) (lf 102816082665643)) (lf 130306155323589) (lf 1859795)) (node (node (lf 9731940489) (lf 136355146301546) (lf 9731940489) (lf 9731940489)) (node (lf 7084346957107568115856) (lf 1035945568885194824) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12544308436063486509076) (lf 3375389)) (node (node (lf 18143888236557) (lf 8265006130714777223212) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124077) (lf 1103500665089097736) (lf 4094124077) (lf 4094124077)) (lf 12913148743045081579550) (lf 3424599)) (node (node (lf 1351717) (lf 9150539922645040398388) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7674512144379207122956) (lf 1630279) (lf 1630279)) (lf 6913040425) (lf 1116978478823964700)))) (node (node (node (node (lf 286731) (lf 119855827861558) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 981890277923356726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 7674728322658879438870) (lf 40136939708425) (lf 40136939708425)) (lf 1630370142498865194)) (node (node (lf 80999653353768227677749252) (lf 136351925076026) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1080969471201968192) (lf 130304007577765) (lf 130304007577765)) (lf 13893198023) (lf 16712106200)) (node (node (lf 14161207443) (lf 9150566931048665137180) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 1117024657037197384) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 122609976533143) (lf 3178801)) (node (node (lf 4228112407) (lf 9150566939844758159404) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 1103496269055787046) (lf 12819325087) (lf 12819325087)) (lf 53332689952801) (lf 3309929))) (node (node (node (lf 1335443) (lf 1117021359509012586) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 1053954470104891446) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286921) (lf 7969930296323065118788) (lf 5973286921) (lf 5973286921)) (lf 1974503)) (node (node (lf 647179) (lf 819272) (lf 647179) (lf 647179)) (node (lf 1450159) (lf 8634040102376557953088) (lf 1450159) (lf 1450159)) (lf 132506252353743) (lf 3416479)) (node (node (lf 954862087519248530) (lf 1080956277062664232) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691421737) (lf 9150666041026793046100) (lf 3691421737) (lf 3691421737)) (lf 66526963769417) (lf 3277119)) (node (node (lf 87046201075363972919820304) (lf 1080962874132054068) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 7231799291609604079624) (lf 5033730115) (lf 5033730115)) (lf 6913040483) (lf 3449251))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (node (lf 97318121808009) (lf 1035947767908483126) (lf 97318121808009) (lf 97318121808009)) (lf 8634058124478159274122) (lf 16174948529)) (node (node (lf 1433759) (lf 131955757547606) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 112156897542216) (lf 132503030849709) (lf 132503030849709)) (lf 14295916739) (lf 3277077)) (node (node (lf 120407194837147) (lf 981879282806997036) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 1117019159478976612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 122610245066907) (lf 3375437)) (node (node (lf 2885984291) (lf 963869282075738164) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 7969930263337716285448) (lf 55531042054213) (lf 55531042054213)) (lf 7986798631) (lf 12885426187))) (node (node (node (lf 9740205152083120300038) (lf 12080414772) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633913991695816810634) (lf 102261292859450) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1062963875027697860) (lf 2007157)) (node (node (lf 10805715081) (lf 774704902646890524) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 1035947767908483144) (lf 3691421747) (lf 3691421747)) (lf 1098997070630109332) (lf 3277089)) (node (node (lf 10478020867438799912972) (lf 9150449846254446313516) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362575901) (lf 720652914045222924) (lf 4362575901) (lf 4362575901)) (lf 123710025195679) (lf 3473755)) (node (node (lf 88255274378863047984037892) (lf 9150548929844295155764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 7231817308207136849932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121016361) (lf 810742499986800684)))) (node (node (node (node (lf 548899) (lf 1116998269764829248) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 1116998268757737526) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973286983) (lf 7969714100451206758426) (lf 5973286983) (lf 5973286983)) (lf 15772246187)) (node (node (lf 112711552868493) (lf 117660629778496) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 8265060184905422045248) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1695943) (lf 208915397509180)) (node (node (lf 46732801122323) (lf 8264916056523206393896) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098977826827436180) (lf 1117004865827799116) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 999917878962077846) (lf 3309873)) (node (node (lf 10805829783) (lf 9150638997438796218412) (lf 10805829783) (lf 10805829783)) (node (lf 4362592289) (lf 1103500667370799146) (lf 4362592289) (lf 4362592289)) (lf 1585320401457250336) (lf 3457387))) (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 1008922871206674486) (lf 2751782921) (lf 2751782921)) (lf 99740291233317385788735498) (lf 15772475599)) (node (node (lf 647215) (lf 16643981384) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 9150566950839874437184) (lf 12819226791) (lf 12819226791)) (lf 132506252353681) (lf 3211529)) (node (node (lf 10256632915856606773254) (lf 810742494550982700) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8120623145) (lf 9150593984532266614870) (lf 8120623145) (lf 8120623145)) (lf 136904298930389) (lf 3547567)) (node (node (lf 123708011454623) (lf 7527136372163099492404) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 6125057697579801018376) (lf 14161584323) (lf 14161584323)) (lf 7181492323) (lf 3391869))) (node (node (node (lf 188423) (lf 11543167020) (lf 188423) (lf 188423)) (node (lf 96768366002312) (lf 1053965465221333046) (lf 96768366002312) (lf 96768366002312)) (lf 42336231399437) (lf 958547)) (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 1117004865827602504) (lf 132503030833321) (lf 132503030833321)) (lf 14430134419) (lf 3293463)) (node (node (lf 120409073901723) (lf 1080958476085542956) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 9150639029324633423974) (lf 105015911211163) (lf 105015911211163)) (lf 122060489179290) (lf 3211601)) (node (node (lf 12013838499) (lf 1035926877187407924) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 6051198665889813790732) (lf 117111747289283) (lf 117111747289283)) (lf 15504007367) (lf 14630838362))) (node (node (node (lf 92368171745412) (lf 12885426230) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941055131685) (lf 9150503897146556252218) (lf 26941055131685) (lf 26941055131685)) (lf 1062963875027648652) (lf 958517)) (node (node (lf 14027071633) (lf 1116978477548355612) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 1053965465221333064) (lf 12550840499) (lf 12550840499)) (lf 1761367) (lf 3162407)) (node (node (lf 87971467575444) (lf 1035922479140896812) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564735) (lf 1103486372377247766) (lf 1564735) (lf 1564735)) (lf 15101321423) (lf 3318163)) (node (node (lf 99517413531813) (lf 8634085131775761973300) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151171) (lf 7969714092754625363980) (lf 118211393151171) (lf 118211393151171)) (lf 7584129065) (lf 98965106786356)))) (node (node (node (node (lf 1335429) (lf 1117004867103031372) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487942) (lf 119852807815222) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416069) (lf 7969876236634862157862) (lf 5436416069) (lf 5436416069)) (lf 15906726093)) (node (node (lf 6346382602072256233604) (lf 128655746220096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 7896161332227578953792) (lf 3288719399) (lf 3288719399)) (lf 62127843418185) (lf 1818814)) (node (node (lf 99516339626131) (lf 92365688209448) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309031) (lf 8265105231896812109908) (lf 4228309031) (lf 4228309031)) (lf 48934106603593) (lf 3522869)) (node (node (lf 12819095707) (lf 918833285130797108) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 1103496271203270726) (lf 106115691323553) (lf 106115691323553)) (lf 123710025113761) (lf 3408241))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (node (lf 2751766537) (lf 1080980466318344246) (lf 2751766537) (lf 2751766537)) (lf 129206375243971) (lf 1892559)) (node (node (lf 1302673) (lf 117661971955796) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 9150593972437638709312) (lf 35737416605737) (lf 35737416605737)) (lf 1080987069898670224) (lf 3326217)) (node (node (lf 84023517546408279781031942) (lf 8043591158634331406380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120705065) (lf 1117012562409193562) (lf 8120705065) (lf 8120705065)) (lf 136354476007638) (lf 3211591)) (node (node (lf 123708011454609) (lf 8265006135112823734324) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235342531) (lf 7305658325498614562824) (lf 15235342531) (lf 15235342531)) (lf 15772442819) (lf 3506557))) (node (node (node (lf 1237127) (lf 136350985551916) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 131948912345142) (lf 58827831894059) (lf 58827831894059)) (lf 1495237412451287052) (lf 811091)) (node (node (lf 5435957257) (lf 15435874404) (lf 5435957257) (lf 5435957257)) (node (lf 106114751733905) (lf 1080980466318344264) (lf 106114751733905) (lf 106114751733905)) (lf 46734814781461) (lf 3244315)) (node (node (lf 8043618172539944263818) (lf 864785691287486508) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816283967642) (lf 1103469878763061256) (lf 102816283967642) (lf 102816283967642)) (lf 53332690034775) (lf 3375445)) (node (node (lf 15235080355) (lf 8043735278220454035508) (lf 15235080355) (lf 15235080355)) (node (lf 112163408068740) (lf 7010429357724455305228) (lf 112163408068740) (lf 112163408068740)) (lf 127008761233574) (lf 16643981319))) (node (node (node (lf 352267) (lf 14362001462) (lf 352267) (lf 352267)) (node (lf 33538124898317) (lf 9150620990736868098106) (lf 33538124898317) (lf 33538124898317)) (lf 6376005711) (lf 8121147495)) (node (node (lf 1543675923) (lf 9150449837458353291292) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 128649974808648) (lf 12550824083) (lf 12550824083)) (lf 52232641372183) (lf 3309863)) (node (node (lf 1302559) (lf 8486421102795223040044) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 1103475377931894816) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 122610245099679) (lf 3490145)) (node (node (lf 6641602578041397330052) (lf 9150620987438333214772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963883583311200390) (lf 6125012668180596998164) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121098313) (lf 1116991671687872519))))) (node (node (node (node (node (lf 286725) (lf 105557411676171) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 105557948629046) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 7969714097152671875092) (lf 44535120453701) (lf 44535120453701)) (lf 13282196221107966115880)) (node (node (lf 1663115) (lf 16107044918) (lf 1663115) (lf 1663115)) (node (lf 11068316686594672459788) (lf 981890277923422272) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 14027448519) (lf 8121147481)) (node (node (lf 14161191059) (lf 1053928081825792028) (lf 14161191059) (lf 14161191059)) (node (lf 4094074901) (lf 1117019159478976584) (lf 4094074901) (lf 4094074901)) (lf 122610110881943) (lf 3440941)) (node (node (lf 2080595991) (lf 9150539918246993887276) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 1103500666968145956) (lf 12953575599) (lf 12953575599)) (lf 8265145767599913156766) (lf 3457381))) (node (node (node (lf 1204363) (lf 1117012563684425818) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 136347495497782) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973352521) (lf 7674737355146901635140) (lf 5973352521) (lf 5973352521)) (lf 1080994218401956012)) (node (node (lf 385041) (lf 14362001480) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 8855392024062220468288) (lf 11879702699) (lf 11879702699)) (lf 101553901350691461298454544) (lf 3252619)) (node (node (lf 117110136283269) (lf 918826689671823400) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 1117009263874310228) (lf 34638307581975) (lf 34638307581975)) (lf 53332287332425) (lf 3473723)) (node (node (lf 1318945) (lf 98962757828660) (lf 1318945) (lf 1318945)) (node (lf 12953452704) (lf 7231754255613330292744) (lf 12953452704) (lf 12953452704)) (lf 1013431976446263456) (lf 3506547))) (node (node (node (lf 10000375941) (lf 105564391079976) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824421) (lf 1117010363385823286) (lf 97318121824421) (lf 97318121824421)) (lf 8634004080183119200394) (lf 202317723467824)) (node (node (lf 1695883) (lf 136353669906516) (lf 1695883) (lf 1695883)) (node (lf 91882494649641645356941328) (lf 9150639008433912496192) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 6107619411) (lf 3260687)) (node (node (lf 85231410240267290920763402) (lf 94562832269356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 9150639026026098540640) (lf 34638576050203) (lf 34638576050203)) (lf 12765696389844703002698) (lf 3162443)) (node (node (lf 1008911880453062800) (lf 9150449850652492824628) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55531042021443) (lf 7969876220142187741192) (lf 55531042021443) (lf 55531042021443)) (lf 13134604253569890156580) (lf 11543863340))) (node (node (node (lf 9740205138888510980100) (lf 117659824472116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 1117024657037197366) (lf 102816082649251) (lf 102816082649251)) (lf 114912724033677) (lf 1859763)) (node (node (lf 10805715085) (lf 136355548954736) (lf 10805715085) (lf 10805715085)) (node (lf 8855234388183685070992) (lf 1053959967663112264) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311307530389) (lf 3522845)) (node (node (lf 15944730714125) (lf 864785693166534700) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 666609718516678668) (lf 4094124061) (lf 4094124061)) (lf 123710025195735) (lf 3359067)) (node (node (lf 55528894308389) (lf 8043744285419708792884) (lf 55528894308389) (lf 55528894308389)) (node (lf 47834058006599) (lf 7969660049559096819724) (lf 47834058006599) (lf 47834058006599)) (lf 8121098343) (lf 92368305684520)))) (node (node (node (node (lf 548875) (lf 123154362794038) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 105559827677238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 7674737329858134196246) (lf 48933703852103) (lf 48933703852103)) (lf 13355992207350703931434)) (node (node (lf 95117487743109) (lf 12885491776) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 1116998268757803072) (lf 130304007577741) (lf 130304007577741)) (lf 14966972619) (lf 1007723)) (node (node (lf 12013756563) (lf 1116978477548732444) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 9150539935839179931724) (lf 99517816152213) (lf 99517816152213)) (lf 999917878962176198) (lf 3211569)) (node (node (lf 6375596055) (lf 9150593961442522431532) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299262110) (lf 1103500667102363686) (lf 864796144299262110) (lf 864796144299262110)) (lf 53332287299617) (lf 3359083))) (node (node (node (lf 1597587) (lf 1117021359777448042) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 1117004865827602486) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 7969930297422576746566) (lf 1663051) (lf 1663051)) (lf 1974479)) (node (node (lf 385031) (lf 15435874376) (lf 385031) (lf 385031)) (node (lf 11745452199) (lf 9150548936441364922432) (lf 11745452199) (lf 11745452199)) (lf 132506252353741) (lf 3482023)) (node (node (lf 954862087049461892) (lf 1116985074618499112) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120623157) (lf 8265123247394833252438) (lf 8120623157) (lf 8120623157)) (lf 123709622509781) (lf 3309887)) (node (node (lf 10625756967207516225552) (lf 1116991671687888948) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033746499) (lf 7305586267904576503816) (lf 5033746499) (lf 5033746499)) (lf 7181475939) (lf 3187075))) (node (node (node (lf 13221666949) (lf 11275108392) (lf 13221666949) (lf 13221666949)) (node (lf 792726454291169416) (lf 1053962166686400566) (lf 792726454291169416) (lf 792726454291169416)) (lf 1679437) (lf 132507057660081)) (node (node (lf 1695903) (lf 136353804124246) (lf 1695903) (lf 1695903)) (node (lf 106114751783081) (lf 1035940071326974024) (lf 106114751783081) (lf 106114751783081)) (lf 14295916691) (lf 3162391)) (node (node (lf 102814874558611) (lf 1008900880973873196) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178115550791936065562) (lf 1080992560946430052) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122610245001371) (lf 3457357)) (node (node (lf 2886000675) (lf 981883680853655604) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 5534689831825006821388) (lf 55531042086981) (lf 55531042086981)) (lf 6912794663) (lf 1105992))) (node (node (node (lf 756683911430455428) (lf 128654940913716) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 1035930175722291258) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 936861435992506508) (lf 991349)) (node (node (lf 11879456905) (lf 9150359765465805717532) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 1080983764853276744) (lf 3959857203) (lf 3959857203)) (lf 9002984002601856041108) (lf 3293473)) (node (node (lf 88521223397525) (lf 918828887084433452) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094074925) (lf 720652914447876108) (lf 4094074925) (lf 4094074925)) (lf 123710025162959) (lf 3490139)) (node (node (lf 88255274414891845003001860) (lf 8634058110177997701172) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 7969687071156861091852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 6912811049) (lf 1116987274648551468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 112155286896694) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933166964745) (lf 6494001601647080685604) (lf 48933166964745) (lf 48933166964745)) (lf 129207851638955)) (node (node (lf 95118293049477) (lf 119859653066816) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 8486421113790339317824) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1827023) (lf 2007277)) (node (node (lf 46732801187861) (lf 8486367057400671240232) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566636692) (lf 9150621000632472748108) (lf 134152566636692) (lf 134152566636692)) (lf 999917328870719638) (lf 3326257)) (node (node (lf 12819112095) (lf 9150666019036560490540) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 1103500668712976446) (lf 35738356162593) (lf 35738356162593)) (lf 1585320401054597152) (lf 3506539))) (node (node (node (lf 1409359877) (lf 10469572636) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 116554944118838) (lf 26940786647049) (lf 26940786647049)) (lf 113813212455107) (lf 15772475567)) (node (node (lf 81605370723245044590002182) (lf 123158993305676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433767) (lf 8486511185782886891584) (lf 1433767) (lf 1433767)) (lf 1080987069898670284) (lf 3227913)) (node (node (lf 10256777031044682629126) (lf 7084360466799689891884) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362510377) (lf 9150639020528540401750) (lf 4362510377) (lf 4362510377)) (lf 1117015867454570708) (lf 3195205)) (node (node (lf 106113677893777) (lf 7822284277342989189172) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 6493992579054663139336) (lf 15235326147) (lf 15235326147)) (lf 15772475619) (lf 3416479))) (node (node (node (lf 319495) (lf 11543314476) (lf 319495) (lf 319495)) (node (lf 96768365985928) (lf 1080987063388209206) (lf 96768365985928) (lf 96768365985928)) (lf 44535388872717) (lf 1007735)) (node (node (lf 3288473613) (lf 136354072559706) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 1008922871206674504) (lf 106114751766673) (lf 106114751766673)) (lf 14698569923) (lf 3326231)) (node (node (lf 120409073868947) (lf 1116987273641377836) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454634) (lf 9150666050922397696102) (lf 104466155454634) (lf 104466155454634)) (lf 120410617757850) (lf 3244369)) (node (node (lf 15235063971) (lf 1080962874132201524) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 6124985642184786214924) (lf 117111747289221) (lf 117111747289221)) (lf 15504007335) (lf 1106020))) (node (node (node (lf 92368641532038) (lf 589878) (lf 92368641532038) (lf 92368641532038)) (node (lf 33538393350187) (lf 9150539925943575281722) (lf 33538393350187) (lf 33538393350187)) (lf 1695823) (lf 2040053)) (node (node (lf 14027202705) (lf 7084387479601361141788) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1080987063388209224) (lf 12148170915) (lf 12148170915)) (lf 52232775720983) (lf 3211559)) (node (node (lf 87971467575436) (lf 1053936877918814252) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356244535) (lf 1103472078994309146) (lf 35738356244535) (lf 35738356244535)) (lf 15101321375) (lf 3342687)) (node (node (lf 95119098552453) (lf 8855446060660679245876) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007486173379) (lf 7231862344203410636812) (lf 127007486173379) (lf 127007486173379)) (lf 8121000009) (lf 954862086109429812)))) (node (node (node (node (lf 1597573) (lf 963886877550231636) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 6711476278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 7674737338654227218470) (lf 44535120437257) (lf 44535120437257)) (lf 15906726061)) (node (node (lf 7526974222789667537028) (lf 131954281152576) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 8043735284817523802176) (lf 4228259887) (lf 4228259887)) (lf 62128917192781) (lf 3162371)) (node (node (lf 117110136283283) (lf 1035920280117641256) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309015) (lf 9150548947436481200212) (lf 4228309015) (lf 4228309015)) (lf 66526426882133) (lf 3277113)) (node (node (lf 14966579355) (lf 954862082686631988) (lf 14966579355) (lf 14966579355)) (node (lf 106115624206496) (lf 1103500669920936016) (lf 106115624206496) (lf 106115624206496)) (lf 123709622460577) (lf 3457393))) (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (node (lf 3288670217) (lf 1117009263874179126) (lf 3288670217) (lf 3288670217)) (lf 129207314784459) (lf 1892527)) (node (node (lf 1433745) (lf 119860995244116) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 1053947873035321408) (lf 62126769446957) (lf 62126769446957)) (lf 1080987069898653840) (lf 3195149)) (node (node (lf 86871553228934) (lf 8486313016404165951532) (lf 86871553228934) (lf 86871553228934)) (node (lf 1405158271735988264) (lf 9150621008329054142554) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 136354476007636) (lf 3227975)) (node (node (lf 864779649745649808) (lf 864790091213045812) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161633475) (lf 7674593206973476683784) (lf 14161633475) (lf 14161633475)) (lf 15772442787) (lf 3539325))) (node (node (node (lf 1368199) (lf 12080037940) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 136347495727158) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1495239061920055308) (lf 111830139851395718072385586)) (node (node (lf 3288604689) (lf 16107044964) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607913) (lf 1117009263874179144) (lf 132504104607913) (lf 132504104607913)) (lf 12544308436063486623812) (lf 3277083)) (node (node (lf 8043618172539877081226) (lf 7527136367765052981292) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 1103472077786349576) (lf 855786745484361882) (lf 855786745484361882)) (lf 105784551419033653416149022) (lf 3424597)) (node (node (lf 12013887651) (lf 8265096207105371308084) (lf 12013887651) (lf 12013887651)) (node (lf 116561454579844) (lf 7231790286609372577804) (lf 116561454579844) (lf 116561454579844)) (lf 7584145509) (lf 16644104312))) (node (node (node (lf 614411) (lf 14630469686) (lf 614411) (lf 614411)) (node (lf 33538124849165) (lf 9150639005135377612858) (lf 33538124849165) (lf 33538124849165)) (lf 5302214727) (lf 8121147479)) (node (node (lf 1812127763) (lf 918820090991411228) (lf 1812127763) (lf 1812127763)) (node (lf 837768498751226002) (lf 131948912345160) (lf 837768498751226002) (lf 837768498751226002)) (lf 103367511432038939215151126) (lf 3326247)) (node (node (lf 2214846491) (lf 8855355984270085161004) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 1103496268653133856) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14967070927) (lf 3514795)) (node (node (lf 810742502202319010) (lf 8855491096656953032756) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035941177349128326) (lf 7231817312605183361044) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121098281) (lf 1116991672695062580))))) (node (node (node (node (node (lf 548869) (lf 9060286518) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 918839882200645686) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 7674755343157132083220) (lf 48933166964805) (lf 48933166964805)) (lf 1925227)) (node (node (lf 1155085) (lf 16643981366) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 105559827742784) (lf 97318390292645) (lf 97318390292645)) (lf 14966989007) (lf 991321)) (node (node (lf 10403111059) (lf 1116978477548503068) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 1080992560946430024) (lf 3557072917) (lf 3557072917)) (lf 119311441649815) (lf 3457325)) (node (node (lf 4228112411) (lf 8265105209906579554348) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 1103503965503078436) (lf 12953575583) (lf 12953575583)) (lf 1843297) (lf 3506533))) (node (node (node (lf 1335435) (lf 136348770959460) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 981896874993221686) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852041) (lf 7969885260326791331908) (lf 48933703852041) (lf 48933703852041)) (lf 16175161575)) (node (node (lf 647185) (lf 14630469704) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 9150539929242110165056) (lf 11879702695) (lf 11879702695)) (lf 123709085573325) (lf 3260675)) (node (node (lf 810733704834072708) (lf 954855486690852904) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65425170161703) (lf 9150621005030519259220) (lf 65425170161703) (lf 65425170161703)) (lf 66526963769429) (lf 3522875)) (node (node (lf 53330676293661) (lf 1035926877187260468) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 5682263782215928414216) (lf 1597507) (lf 1597507)) (lf 123709555343520) (lf 3539315))) (node (node (node (lf 11074117765) (lf 11274879016) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 1008926169741606966) (lf 92919941079177) (lf 92919941079177)) (lf 8634058124478226456714) (lf 16175177937)) (node (node (lf 1302663) (lf 123159664394326) (lf 1302663) (lf 1302663)) (node (lf 97318524526761) (lf 9150666030031676768320) (lf 97318524526761) (lf 97318524526761)) (lf 14430150867) (lf 3293455)) (node (node (lf 85232590957989897410068490) (lf 918828887084285996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 9150666047623862812768) (lf 32439015923739) (lf 32439015923739)) (lf 12765696389844703002650) (lf 3195211)) (node (node (lf 1335331) (lf 918833285130944564) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 7674737322161552801800) (lf 46734412161093) (lf 46734412161093)) (lf 1892455) (lf 12080734260))) (node (node (node (lf 79791760605864921497911300) (lf 119858847760436) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 864793387868880954) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 130306155323533) (lf 1728691)) (node (node (lf 11879456909) (lf 6862963500321660567580) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 1117010363385823304) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311307415701) (lf 3178785)) (node (node (lf 18143888187405) (lf 8633941012189639344172) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575925) (lf 1103463281961631756) (lf 4362575925) (lf 4362575925)) (lf 123710025195727) (lf 3391835)) (node (node (lf 55528894341157) (lf 8265105214304626065460) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 8191020978444014092300) (lf 56630687899719) (lf 56630687899719)) (lf 7584145481) (lf 1080956278874701864)))) (node (node (node (node (lf 286739) (lf 131950724382774) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 1053947873035026486) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416071) (lf 6125039693076896153626) (lf 5436416071) (lf 5436416071)) (lf 15772442827)) (node (node (lf 95118293082253) (lf 112163071557696) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 7822338327135587500096) (lf 792728653582860428) (lf 792728653582860428)) (lf 1695947) (lf 1007707)) (node (node (lf 14161240211) (lf 9150620974244193681436) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751396) (lf 9150566957436944203852) (lf 134152566751396) (lf 134152566751396)) (lf 999917878962176150) (lf 3244337)) (node (node (lf 6375858207) (lf 1116987273641754668) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 1103503965637296166) (lf 1581121) (lf 1581121)) (lf 1585320401457315920) (lf 3391851))) (node (node (node (lf 1597603) (lf 1117024658043895920) (lf 1597603) (lf 1597603)) (node (lf 2751782921) (lf 963886874261880886) (lf 2751782921) (lf 2751782921)) (lf 58829979623499) (lf 1974447)) (node (node (lf 385055) (lf 15704342600) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 8265123235300205346880) (lf 12819226795) (lf 12819226795)) (lf 123709085556881) (lf 3383707)) (node (node (lf 954862087519248516) (lf 9150620980841263448104) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362526761) (lf 9150566962934502342742) (lf 4362526761) (lf 4362526761)) (lf 136903762043093) (lf 3350935)) (node (node (lf 106113677910173) (lf 837768491569725492) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 7674521149379438624776) (lf 13356277955) (lf 13356277955)) (lf 6778806339) (lf 3219847))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (node (lf 96768366002340) (lf 1080983764853276726) (lf 96768366002340) (lf 96768366002340)) (lf 44535388921925) (lf 132506990543024)) (node (node (lf 1695919) (lf 123159932829786) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 1053954470104891464) (lf 132504104607919) (lf 132504104607919)) (lf 14698602707) (lf 3227927)) (node (node (lf 120407060603027) (lf 94564711317548) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 1117021358502264932) (lf 105015911276715) (lf 105015911276715)) (lf 122060489244874) (lf 3490125)) (node (node (lf 11208532131) (lf 1008905279020531764) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 5682263784414951669772) (lf 55531042021381) (lf 55531042021381)) (lf 56631493189671) (lf 1138760))) (node (node (node (lf 79174032212100) (lf 131953475846196) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 1080966172667084858) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1062963875027697804) (lf 958565)) (node (node (lf 14026940553) (lf 810733699665920028) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 1117012562409111624) (lf 3959873587) (lf 3959873587)) (lf 1098995421161226388) (lf 3326241)) (node (node (lf 88521223397517) (lf 963864884029227052) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094074909) (lf 1103472078725873686) (lf 4094074909) (lf 4094074909)) (lf 15101321431) (lf 3162463)) (node (node (lf 99517145063587) (lf 8855419039062914973748) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768226848774) (lf 6125039685380314759180) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121098341) (lf 98965106638900)))) (node (node (node (node (lf 1138821) (lf 136348770959432) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 116553870278710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528713) (lf 7305793449980110340134) (lf 4899528713) (lf 4899528713)) (lf 1062978719843958954)) (node (node (lf 112710479093893) (lf 123158187999296) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 8855355995265201438784) (lf 1433647) (lf 1433647)) (lf 1712209) (lf 1999084)) (node (node (lf 46732801122309) (lf 918826688061177896) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228309043) (lf 9150639015030982262860) (lf 4228309043) (lf 4228309043)) (lf 1777753) (lf 3424565)) (node (node (lf 14966595743) (lf 864790088797044788) (lf 14966595743) (lf 14966595743)) (node (lf 4362477601) (lf 1103496271069052996) (lf 4362477601) (lf 4362477601)) (lf 123710025179345) (lf 3539307))) (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (node (lf 3288670245) (lf 1035944469373550646) (lf 3288670245) (lf 3288670245)) (lf 120410416455883) (lf 1925327)) (node (node (lf 1187979) (lf 131955086458956) (lf 1187979) (lf 1187979)) (node (lf 1564847) (lf 8634085138372831739968) (lf 1564847) (lf 1564847)) (lf 1008921229322190992) (lf 3260681)) (node (node (lf 10256777044238822162438) (lf 810742495758942252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8120705077) (lf 8634085152666482901082) (lf 8120705077) (lf 8120705077)) (lf 123159866687700) (lf 3227973)) (node (node (lf 123705863938193) (lf 7896071253637961613364) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 6494001586253917896712) (lf 13624729795) (lf 13624729795)) (lf 15504007363) (lf 3441021))) (node (node (node (lf 581639) (lf 116559775957036) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1117015860944044086) (lf 1400875) (lf 1400875)) (lf 1495239061920104516) (lf 974931)) (node (node (lf 2214731785) (lf 15033204832) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 116554944118856) (lf 132504104607917) (lf 132504104607917)) (lf 14698569875) (lf 3162395)) (node (node (lf 6862900449933387776138) (lf 7084387488397454164012) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454618) (lf 9150666053121420951658) (lf 104466155454618) (lf 104466155454618)) (lf 999919527894007962) (lf 3293521)) (node (node (lf 11476983971) (lf 1116991671688036404) (lf 11476983971) (lf 11476983971)) (node (lf 116561924366530) (lf 6272559594774731063308) (lf 116561924366530) (lf 116561924366530)) (lf 127008828350631) (lf 1138788))) (node (node (node (lf 106507) (lf 13690830902) (lf 106507) (lf 106507)) (node (lf 33538124898341) (lf 8634058113476532584506) (lf 33538124898341) (lf 33538124898341)) (lf 5436465227) (lf 2007253)) (node (node (lf 7674638256168252833928) (lf 9150422815860589019164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170899) (lf 1117015860944044104) (lf 12148170899) (lf 12148170899)) (lf 48934106488855) (lf 3227943)) (node (node (lf 86321998758028) (lf 1080958476085690412) (lf 86321998758028) (lf 86321998758028)) (node (lf 96111964126363120197550110) (lf 1103472079396962336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 122610245099727) (lf 3408225)) (node (node (lf 99517145063557) (lf 9150593965840568942644) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023044291) (lf 7305793435686459179020) (lf 127008023044291) (lf 127008023044291)) (lf 8120999977) (lf 981883683873701940)))) (node (node (node (node (lf 1204359) (lf 1117009264881107028) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 126450682888246) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 7969930279830390702118) (lf 5973286981) (lf 5973286981)) (lf 16175177933)) (node (node (lf 7527046280383705464964) (lf 136352327729216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 8265096213702441074752) (lf 3154468903) (lf 3154468903)) (lf 62128917192777) (lf 3187075)) (node (node (lf 99516339626117) (lf 1080956277062434856) (lf 99516339626117) (lf 99516339626117)) (node (lf 7986470967) (lf 8634058127770183745620) (lf 7986470967) (lf 7986470967)) (lf 53332287348809) (lf 3309881)) (node (node (lf 12819095703) (lf 963869282075590708) (lf 12819095703) (lf 12819095703)) (node (lf 12953567408) (lf 5460866824533992112136) (lf 12953567408) (lf 12953567408)) (lf 123709958062288) (lf 3482023))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (node (lf 401449) (lf 1008923970718318646) (lf 401449) (lf 401449)) (lf 120410416439491) (lf 1080992568866095278)) (node (node (lf 1695889) (lf 123159530176596) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 1116998268758032448) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1728595) (lf 3162383)) (node (node (lf 963857191810515078) (lf 8855247897879028072492) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1405189058732671016) (lf 9150639022727563657306) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 1794139) (lf 3260743)) (node (node (lf 1008894837821505680) (lf 8486367063997741006900) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 7969741112153366380552) (lf 15235375299) (lf 15235375299)) (lf 1053968771877191842) (lf 3383707))) (node (node (node (lf 1630343) (lf 105565196386356) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1117019159478976566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 114912724082885) (lf 2007251)) (node (node (lf 5436088337) (lf 16643981412) (lf 5436088337) (lf 5436088337)) (node (lf 132503030800529) (lf 1008923970718318664) (lf 132503030800529) (lf 132503030800529)) (lf 12544308436063486623764) (lf 3293467)) (node (node (lf 1286173) (lf 7896071249239915102252) (lf 1286173) (lf 1286173)) (node (lf 4362575931) (lf 1103473177297993736) (lf 4362575931) (lf 4362575931)) (lf 12913153249393756454942) (lf 3473749)) (node (node (lf 15235113123) (lf 954862083760619572) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 7305577262904345001996) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121016421) (lf 16643981323))) (node (node (node (lf 1155211) (lf 15033172022) (lf 1155211) (lf 1155211)) (node (lf 11068316686594672508964) (lf 918839882200711232) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 6375989323) (lf 8121147447)) (node (node (lf 10134659219) (lf 963856087936204828) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 136347495727176) (lf 1482805) (lf 1482805)) (lf 119311441748167) (lf 3162411)) (node (node (lf 2214846487) (lf 9150503889449974857772) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 1103486373316771876) (lf 106115691405487) (lf 106115691405487)) (lf 14967070879) (lf 3375461)) (node (node (lf 774711505958748292) (lf 9150639001836842729524) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035945575395639430) (lf 7969687075554907602964) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7583899689) (lf 1116991671687872523))))))
set_option maxRecDepth 524288 in
private def p23902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xff602f83fc827b016c09e407580b201d204ec07f0139026e03f809a814301fc050413f80b604fa278c67709e113b633b84ec89d319dc27444ef8cee13ba188c67906210c5633c831482b302040ac41578102055a1ffc05f07fd100602f840087f7017c1fd4c6b8cf231aa632c3b718c934f60218c5c985f01746174d3b856e336266accd500c534e60c98ca980b632a269bc5bb00611c1e3cf87069a6b016c0c9813c9a67188c1484d31853a03741ca82be8def0c6c37b4d2f80823172099c18700aa0c940994cfb805e080267bc5990381100e02f840299cf08ac67d4c9f8d9e1ca2396c7730e591bde1518055030e33dc37b8c9e8df7339c37d4ca78642329a37bc6f70f521ca23a4c72f0e911b5e3d686d680e301040384d2d83260342695c4951a2134a60e781fe8e031c041304d278086312a2a1c54318851b160208c4a816b1b1405a4d2581ea348e24380d08d971e643654d218b32144268fc7390d61347636c873a99c333840d64d1b80a2346a035c05100d5346e358806a997f32fc05a4d19853e327a68ac0f51a29345e39d87478f5e1d1a68ac083054a0342223c085088d1afe02880b50d7e1eb43588067000a080a16cc2d901a1344e0288d12998302d466081349a27019400383e8889702142254d1180ba0a9c0684d0d830e01e46864d0f864a329a686c0fd064a334a352c0d908fa1a92684c47700a20eb46844d0b80a2342620883ea8d871b0c05a4d0781d20a52361c6c30d6a019a364c6c901693416028813498ab162c62a46a58482105c02886a49a070d1c6214d018d7e02d267fc0b50d7e1eb467ec70b072e0b0a27cc4f91885080e101820a99f703646534cf980a2089401b806299ef0d141bb4cf58d6a1c3a64dcc9b00d533ce06b822b0536329a678c0510072108c0324cef872a0b0a676c39306f533ae2c584a4994f014435e87730df608240078005194d1af602886b90da61af265fccbf041d1cae3cc872a8e071dcc3814ce980b60684282813e8e6f1ea439b47438e5e1d0a673c7730dbd1b0636080b4995b0d1405a8cad0289315605a84a518aa1afa66accd5035104ce07e813284bb0d1412e4ce5898a156c2a3479d80ba1e72671c07b04b9338636786e8999b01fc07382891999337e0d283a08f6b0a9c10a479d854e1e723b3c7b50ecd1b1e36380b499bb06e41d147218e420e9264cc03d01c61dba390c0e519311abe357872099b701040394cd989120342655c03f00e51aa607186a88e0302d465587008dff1eb437f4cd78f521bda66ac6e90d6b1ea435a4cd380a602d4660813a99a31efc3904ccf81e616740e14c9d993a0b02621c65d0d26310c3d047b78f6e1a4a666c0470135331e3d78700997f32fc37b4cbb83720e92379c055198d1aa603f803d01351a7e37986fb0d3e1aa4358874119751cf636180b48d4b02d435f86c30d3e1a94358873d197732ec0334ccb8f521cf2664c6fb0ee61d02663c1cd041533161d684fb07e132f601f8c5c8e1b014c65e46bd80c6000c099408b81160afc35e87af0e19330e042848301a132f665e80b48d9f1ea43674cc18d9e32fe3d486c2997b1b1463681328e271aa43894cbb800e0faa64cc07f02e23262366c7ad0d9932e6029803701ae32de0318c9b816a326c35846dd8f321b7265ac185026532ce1cb82be99631eb4379406d80b201b236cc7af0db11ce63d68738995f02d4656c6d919571ebc360415b8102056a654c0ff02791b4636887990df1329e0998063194b1b343d686b098c702146314ca380a604ca650c6a90df51e3e3da878e84071bec05a86a90d8d07f60fe801b0405327e0e68208993b02d43858c9b8f5a1afa64cc0450135325e02e82b30f3b073c10a407380b201ca356c6ad0f39313e0218c4e8d17125c235415d81020572297c6770a5e1a2a64ac1d903b619a2633c6770d2d1ece04884728d5f1abc3d8c7b10d25164e349859318ce1eca649c59119231ddc355c6ab0f661a4a647c1d300611de62c8867109821de43ae84de98cf1ed43bb47178d26319c38b47a38f4619723aec7ab0eb9323608686688d1319d43444c8b8eb61d963df876499130d5c1ac82f904d1321e6408668990b1eac38b4c8387460b3e17082cf01a13206015802d0b7d31fe04881b702e931f60ef82b104d131ee157826698f30ab413444bd8c3610f423544b5896a02fc25e4c7786ae0d6c04181d1055e09a263ac38306ad31ce042848b076e112a187c679061d104e2098bcb081e2f22209c42508262f1a638c6f30f5a1c2a637c0bf019a06fa636c7990da131ae179830e81930314064803098d31a4c3c18c678f561eda0e9c1d303aa19a2632c05f09160fea631c48d089501be02c80f300dd318632782ab18bf12540684c5d81d61dbe02c806e838b1eb43b741c1838a02ec0e04c5b8cea1a2a62cc59b0497121c25d407180b203b4125807098af1ce462ac7ad0ea1314e2428c5180be0ebc1fe4c4f80b203bc0384c4d80b212141fe4c4b80b203bc0374c49890a0fea623c65f0d2d1516347842f0a8a3116349876518871efc3d847818f6a1e02620c27f187f1a4c383879f0f7130f632f8c3b8c461a5a61cc68f085e152261bc5d9185d30d633185db056a0852619c4cb099a00c2618c69105de0dd41af8348985f075c156821c893f1a3c2ad84c50a89126e24d849f1621) (q (ReplayFast.packedGroup 6 0x1cf271dc19b06a6055a71cc0f11c6f06540684e3581e2065c0684e3389261002718c2a5050e07441334e2f832a0aa41cd838c960717d42f78b028bcb17942f485df15f938b62678de09c5714b46dec4c71b7938a62d685c49c4f387c068808106b51146228844f17b938963ae87909b4b36941f44e2381e603945f14daf88f210446d783ee87770eec2e983fc9c43176410e4e1f81060abc0684e1d81f603f45e74e1b8d421aca660c0531981097e14c81cb04e6097a70cc1991c2f041c09f4e158a06384e24884009bff122c6ff4e1183360d4c157838c9c1f0d4c63d4e0d851a382e073809e9c1302640bc4e07874a35c42d347798a321de2702c4c10a32137a701c4cf0aa104be0808156825704bc00c812a9c03132427446198c321a5a6ffc3b707f90f8602683da87af0f5c00e83e09bfb03a404f4dfb8ec21e9a6fcc4c909d537de0f183149beb0bcc1ad4df3899213ba6f8c2f3062537be1798310987f30fc1414ded8f4a1e2c3064deb898e13aa6f4c6790d2d379e0dc83a09bcb10f42a7474b8eea1d2a6f1c7770b1d37860a885509bbf1d7426f4ddd85ba0e926edc6e50d251d4e39a8752824304842774dd98eea1ec216cc4c90a9d0b2e16582d89baf18bc31680d10362375625985a29ba718bc06841b1836e06c40684dd182460c4a140c2bd0501373e15b863e9b9b0b5c1d24dcb8f620bb4668834c9b930bcc1aa4dc785da0d326e2c1d104d1370e091831488b3127422c4dc18ab6339466fc7670eee337c2c84dbf8b5a18326dec12309d536ee30e86969b73130c2a44db780aa1d046658ca10e7a002c105437d868a0df26dac44708960ec42394db3875a105c6d8c3eb1b5f347c0334dad853a0e541bb4dab80720364120842300cd36a614e83950d8e1cb41bb4da78072102c1f58da59a3e01926d1c1071a6936862bb8d9f899e153a6cec199020e055a6cdc62308e1366618e8ca29b2f062c1928ca29b2b133c2b2854e9b2704040c8816d02ad35460fe81ff05ea0c4269bc04d1aa116f62de8d369b23174c3344d8f8a1604fa6c6c56f0b3d0ee61dd83b90cd1362e3a183e8995b01ec1508cac8e0301ec15083450e011ee607687b882670c9409986d1041136261178d189b0f131c2744d8589260ff26c1c05b033e03426c0c56f0d3535fe0d0813c9afb186c30b4d7b855603426bcc31b1a3134b602d8d2c8b37166c0e14d778c9a1a5a6bac53f028d0b8e12882e29ae70d140c3814487030e040684d718552068c6924c5f8346317a6b7c129025e040c1874d6d81da1dba6b5c4f3027d35a630f86969acf00d40314d3b833e016c69d4d6587660f72357c6af0691358e105801307d535861d783fa98bf0adc62f4d5d892235726afc6d1041d357628584009ab70c8465a4d59875e140c1fd43d9875e0f626abc02f07b535563a286c90d621d0c6aa41d383a607fa6aac067000e0fa26a9c6750d2d1b2e27d813a802b1b2c00a4d5189ce0f726a7c19f027935362e384029a971ad40334d49892631426a3c3a907d535160cf8ca89a870adc686c49301a1342e63485c49a0b0adc0684d0186820e3c1c64cfb8d6a01aa679c17d02c200d466a446581d2119404f4cef875e0f72675c4790e890ed6020806c87670ed41d986689993018c6528cb4998b0adc1c64cbf81e612da65cc74f0f4d1efe020876e8f7b083c66483ea8117007467d407780ee022a101c05504051eee02a8cbe8f7300fc3b746a580fa1a9234fc0570d3d1ebe0bf8cb884bb01ec12e47ad88f633aa3d5c29d19dd1ea61518d0c8f4711fc662479f82fe34123ccc17f19e51e4e23c8d0a80cf0144033406380a2018a034c05100d1019602880648c1b1a34306460b8d1a182a304c68d0c11171633785c4828b01e40a2420980aa082212fc07b04bd051e03c814687db015c1f643eb80ae0faa218c07d08610fa602b83e887e3015c1f843ef80ae0fba106c0550419084602a821084170154105420f80aa083a09dc053027504d60298134826f014c09b413980a604e23c6c49d08ad0c2e339830a89c719c427144e18ce2138226fc67109bd098603d8260886701f421943498d220d222a4c68f0a91151e3478546869b1a441a6434b8d220d2a26ec67109b91e0e3d587a28ec71eac3b1477d8f561e0a351c7a90d451d163d68d008d3b1eb434e47338f5a1d12393c7330e4d1c6e399871a8e131ccc38446e58e661b923bdc77d0ef51db63be876c8ec31df43b0474f8efa1d3a3c5c79f0f251d363cf874c8f0b1e7c3c246a78f7e1a9a3bac7bf0f191cbe39787748eb31cbc3ac47738ee61e2a38fc7730e3d1dc63cc87708e3b1e6438e46eb8f321baa350c7af0d411cd63d787348de31ebc37846938f7a1a4a3d3c7bb0d251e963dc86928cbb1e9c32e47a18f4a1972353c7a10cb9005635380148d471a8c00a46a18d42005234ec69d0029335606b805119a935061a2818705420dda68cc0551a3132d607e8053196934fe071803d00d91ed602e87b499cb1a3c6724c7d810631f263cc08318f131ee0418c7a9893017c6244c5981e63162051c07f0145027e03f809e862719e41894c3780ba30da10ac05d04291116042844488930214224421d80ba087210cc05d0431085e02e82168437017410d426f810609ba133c08304cd09a6041826884d7020c135426d810609b2275c67709d5) (ReplayFast.packedGroup 6 0x12ea4d3c331134d268e19889a293570cc44d54ddb9c4a137a0b5cddb02d53b5e2618ed69eb3094c14382509eaf0a8c6534f5589a619a27a9c4c31b72322c26e4f5187161a6a7a7c3291489372e3398dca9b8f0d846e34f4d866e3d2e19488109d573aac3f84f49856209ba7a3c7830f2218327a2c51718b5283e19b8a0e9e872b147a0c32914c53cfe19889a4953f2c8c19b8a9e9e7b2d141968a528e4f1c9c1a64ded8d1a37b279dc33310b93ce6196833910813cde3378f229e6b0cb45064f338a4a14645414f3185ae0e7a797c1d7055a09ba796c5250a4e14645734f2b866226a2794c8c50a4222ea793c8711e4b217c198885c9b970d846e54f238d1a16b46f64dcb8d22372a507c32d141d3c86293851913d53c663f887fd1d570cc43f747f387961fca656c0db1d551c060c38cac81ab061c380407781aa01da689c0db1a25329e1178ca69d470a747514e3d80aa38f26d7c0db1b5d32ce06e8cb286fb0a841be4133854604ca673c29b19cd1a8602a86a09d670a9c7594e43882e390a760c4171d813a860c48ea09d0f19dc7434b038bbe2c0a71cc2a91c7136660c58d9884bb0a8412e47ad81be1eb23d5c0dd0f551e8e02b87a29da706747694e21856a3882753c19d1d4d31f63088c7c9e233c4478c809e9e3f011c1004f1d888e111426483b109dd3c6e2478447088a00bc1de8de104d93c6600d801d04d2033c2224f178cb6152278ac1510aa53c4e0a885510cce0d6a788c0bd017e09a401784449e1f0ac40684f0d856209a26acc4911ab13c2e339869106c21e92784c1e705053c1e1c1869a9e0b06e42d14f0382a23bb2780c53318b53bfe153821a900f0c844034efd994a01923cec2450f393bee1398d309b63123c15886130c7d1a7e6d8869e9d73072411182089d2b073474a4c13899e15e42864bf38af2380a5f6c3cd1c5120de41b88350a5220f2461cbed17e6304a45bc8b7079a230a2ffc5f10bfd179e2f885e70bf62d2a209ceb908253be61ad828718ed3bde446833710c13bd64e88ad7022a240a75cc4171d7117f62ff8aff0bfa246a2ffc5ff0bf624b248bc3cd0796245a779c5dd0be217bc5824ef195fe179457c4ea7821e3a9a368c6d102713bbe0e482a304113bb626485509dd719a41d98ee98b7200c2773c3af189131e60eb8c789dcb0a8c18d87ba9dc703ac03a4ee181ae018a1e8c03b0836170c1e84edf9dbe2a7c28e8aba9dbf14642908aa69dbb073c10e4edb803a0fea76cc3671daf0bac6214ed589861372648c6f50415165664885949da715340ac4bed82ce05845f64ed189f604d2767c42308523092350c07b039a1a82766c5cd045a0a6c06e8db707e200340098eae9d9714f429d8ec9898e13ba5d7c405175d390e2078e429d8f0c943cc4ec584b230c2761c0d904560a6c3a28cc10d62000c0314ec1884610ac6134ebf839a080a379c29f0de53af641782bd10253aee31086969d7310a42158c2c9c8710245e14bb18546343a5d4c17f17992e9e3668ca2974706147214ba197422ea45cf8163174d2e865d08ba302ca2ec25d0c16702c22e826d8c013000a36c275bc1a519253ad626084dc9b4f0ea46d3460584221b4409d41ed83921cec3a086f119421dcc0f6820d065a1812759c24900da006c10a4d138d6e1cfc2088d129b5b06046d64eb18baa19a2757c29b04051a7e34f820a9d5b141c09f4eab8942352e6a5875480e7010c0394ea981920ff2753c54b02b93a9664a82149d470e4411f82c29d4315040a340fd830a03f409d4e9f80a606343634e9d89a23a6e1df86689d33040c00d82f5024d3a5e05c80b7076201340184e95853e0842749c67918753a460dd84af0b453a3e247860f077e1112739c52d1bd6394c69c8e729d1b06c42d14e8b8f4a1e2c3044e898f161daa6dacdb508dd23064358839022a2302743c4c70cd13a16267854f1bfe1452741c1951c3d136e32d84db0b893a063a787869cff1e943a6845c99730bdc08e8312901f32e43c647e98b6618223f3c62301320a4a3f2c7c51cda1a243f28831101e0ccc3f347e58fd217bc2fe87e48fd31a243f485f3104d39f603f808305a21f260f9828e8f8b1f143e44e7b8c6208723e2c7c510031a243f047e3900204543f14e7986e61aba73bc2e5074939d629b8c5a8a6314c462d4e73898e15bc2874829879a1f663d0876109b91f163e287d90fae17bc2ef88288fb319b43eb87d906c61a443d8877504b239c62d6860a905318a431888289cdf1a443d34e678c3e399a38cc7850e3139b603f808305ae397272fc07f0102397a735c11102ed37ae2968dea9cd31a4c37281689ccf021403f84ad08dd399604280810ad2154a72fc1b902e91f4626184de8f8f02140408e5e8f871f0c3e381150fa1398e2d68259085e1832730c07f010205d272fc4c90aa9397631082928e4b1e2c3924e5b8f16182a6d9c47d1b6537666ec860a8d5f1a441b186ae9cb31e9435686449caf1a443574e5580e20e92729c56f0b41394625d846e9c9f02140408e4d899e1552725c2b90c89392606280b70975377e6ef87b69c8f37ec26e4bf382ca2fca493c2a7039e091410b49238092027a48cc92712460f2448c46af84b21aba0eec1dd03be19a2722c66903be0d6a68bc47d075a0fc468b84329c8703f46604e419c06112a71fc07d08fe1d1271ec2a3031e))) (q (ReplayFast.packedGroup 6 0xf2c76a4e5b87963ee23bcc49708d91d8e4d889bd0be2270a230c7a50b5a396a1b3c2ff0ce6054481d87630aaa378417d84610ab2418c0bb81a5022241d4649836706da1de44af507591220ca443c507382a24122838cce50eda3ed2837c4950d35401e21b90171faa0d6c1ab801b004200ac15781dd071603442648f5c886f15f421b855292731d8c17d9063034a199c2aa8de108c215640bb811110c619c4649877912711d8e8038fd489fb1d8c27e4db99b723a24304506d80be3432835c38905623722820d041205d3c366e48f0d03a20c3a7d7c42f1f2d3e467c887b69ea710bc1e68ed51ea61d7c0a0878b1f5e0d6a132c3cd04c941a63418c42a0cf3f541ad802b005e13640ee50658c4a1a5a831c17302ea01140965061856a3a9282fc15120953ed63468fb4a0ab130c82a8ce48d170f0c345505d819a12da786c3831e1a3722815c2f306d21ec43b2904d2055416e1988a54a0b30e0c6e482b104d207446355057866621ca7f7c1491fdd41568228768a0a70da48274e59857a0da472c505189a219a2827c7b7208b1d74822504d82824122822d04509bd412e179904998ee31aa823cc45205d41160888310a08704b481650418ed21d7476a503b82a240ea81fd02d207b01240bb5007803600ac803503b8cce135c7ea801b200d40e61b489c49fe70e0c7f94f4f8a323d3a81bc48d088926ae088817285e30cb451741199356270a00ac2f1002a046281ac329155940ce196887c88af130c2178525078e126426e845720631d343af502f8986151a816c17302ee039404f502b898630e259bc68f0d1a2cda814c5791c59409e7ec89c506d22502812c5270a5222a258fc68f0d1a2c7a811cd390a1d401e0969006a0432ce42618b22a03f3bdc459501d866e0ce4422501591b23cb6459852511890cd619a88509e4f3fe47934f298a56228a728c07f010a02dc0628e5084cb130472341e18042078413280d096372c6c7968f2896372c6c80d901496372c6c591852315a9406e28e852915bd406604880d0a02f02040138fd4a02b2bdc28d8b32901b0cb44064853865a214a45ec8bb19ca22f2809c52b10c11d9e672855b0ecd404649d8369137124e649c8369136d27b6347868d13d9403e33f867d133d4036179900b82460c42804c93f06d2270a803cff706ae06540b950058102020c1ac45218a4214ac45250039ffe00c40a6c14d1fa9231e4548523118d40064c58ce513113ffe17c82fb00613fee040807f02ed3c466448359017a3c440e181749fe70d640418ff29ff33fec7fc4ffd87060e827fdc38f1fa20ca44434ff99fa2227a7fbc17302ee03940e14fe7893a3f9a7fac68f0d1a2cfa558c68f0d1a2ac27f3c42f1fcd2936347868d14993fce1c18c8905620d627f8c67d0cfe28fa7f7c4950b093fb61aa8c7d0cd13fae3d8876518713fa61d8844490ff0cb443f4fe78ab61d9c24f4fe5836a0e8a725ce4b07453f8e24484ba9fc3176c735c49307f5321633987b70f4a3214383830b0506021c7354fdf834a05ca7dcc68f1f713f761d884488ec71d8c3b44b4d969a17bc2fd8afa969b2d342fa8b069fb71a3c622849e9f930db40f38fc89fb30d9c1b6896a9faf039c04d4f739ee62aca4d3c9a7137d3f561ad8357055e09a27e9c33113313f4619b832d10e53f2e33b8d689f931edc3cacc850efa0c2c7e485c48dcb1e5c3ca86e50e9e0dc47e54fcd89923f327e7c32912a93f362748df907620f827e5c08908b605a47e4c3c3022213ba7e3c04f009613ba7d4c66f1f513f1616982948633148418c4fc385d620a27e0c61f1aa50c662ad849f0ed21d8c3c1831909f93efe1e683cb159d3ef62e08c429f770f347234fb98986391a7dbc32d12953ed61b487a69f670f2c5464f1b89f62f9a789cf1b1e253ec619b8faa9f5f095c6df4fad8ee61d027c3cf870f0d09f61e687910f2a1df43a78bed04fa116a7d5c32d12853ea62168e8a9f4f0cb45194fa585ba0e7a7d1c2ab0c9d3e863388f7d147d391e3388e469f3f021c1424f5d81223d727cec32d11053e6e16783a49f3312b42cf4f978cde3a2a740c45b1d02171249ac933066224d27cac04701453c8e1968a3484f30f3433887a70f6e3c8c3a7877d08b609e45f64e9b877a3a6a7c9c33112653e463be8bec987f022461f4a9f953e27727c7c04701393e364f18f8b9eea2a9a7b5cf6b1ec53e262fa89b09f0f1d842714f8595323e0e1948a2c940f0cb4503499b93660cc44cd4f818a7a14327bfc4d702aa15426fdcdfb09c53df62608dde9ef70f3475a4f79876e122c2224f77866e28f27bac32914793dce1948a509d171a342d68e8a9eb702f405f8f5a925318042f4892891df0d944774f718662294a7b7c5ef0bea27527b6c77d1c513d361988a4c9e3317bc2f88b0894cf299c4d7835f136104861ea812094cf0d9c1b08a669bc72a1c1988a1c90073c647a68813065a200a3b3c7671bc53dae19b8a09865a2822505c32d14153da6260878294c32b0c1988a609ecf13440184f6589c6137418384da9ec726d4198899c9e7f3cfc4de49bb934626ea7b0c3cb13ad3d7e19889a09ebb04b40bb4f17877e112a329c7610f0d194678b86510ca6183474485489e2f1ec46f687651e2d3d6e137802f08952bd6293852915e928461968a109917127c6458e0494cb0ca45324e2581e6) (q (ReplayFast.packedGroup 6 0x9f65a08d69161d09ee2d68ab3158e35a454c842f079a09e413e860d04ee09ea345c5f11165077e00a868903be1a2c3fd8ff307063c1c04081490b02215c40490750ffd215e19685ef0fea41d44f047ff8bde28ea3fdc7fb06623ddc4ce47fb941226d2345c2f30d160e0c786468b83be13f643c84a9866222420efc01520522c7c337868910422614594881f1642077c4f1836d03ce3e2c7f983831e0e05242ac858120ea2cac3db87a51d16392c3be8707085a10bc24b86431c522c3414282f18786021c23641dfa0522c8459481df05e619e47f983831e0e05046e485591fda095c25f8e711d12151a0efca3d211a2a9a00ac2f103be3fcc0a88015166e19bc34584a91fe213f4598898713ce28fc59685ad06da3b5a27ec1df002a3fcc0a882f10d1612a47f88b370cde147426084fd065a294c4a685ad06da310c1808fa089fb0054345886889532cdc3378689168a263459989f72042295c2d6836d155d0bc600a8689164628cc345832d13b900560ef82f1002a416425484fd065a177c2f787ef948218ac52144fd8a4e3fcc0a881410706370481944a99fe605440a088650a4e0e0c6e08866802b0bc40ef8ff302a20504344815f0d16005446684c1079f3fd433783cf0b5a264c7fb8b3e879f04c41b690010ef22552098c7b70f4e42043b68ce514a100567fa866f13d627c43ff87fb13fe26b479084c10ab633942d68683208213f43b483c5079e04c43ae8783002a3812178c1df1fe605440a0868b0952218c58f866f05e21fbc42b89828fdf16b433787ef10af0db43d3876d11791fbe4c08949098a33943bcd0810ed11a2e82c81de89531a2446241df8ef2077c3448a9f09521a2c19b86890ef2077c54f84a913461a2e3448b45166627dc52b84c10b5a1a3433786831db112a655d84738bbe17bc55a862b15710d9e34187d883bf1a2c0ef83370ef20d9c34581df1e563e4c239866f06d23ed4198876d0fde26844cf85ef04f2339424f81191336050421684a888e70cdc2938f2b0d1a3e4c1b48331133e17bc26081191c8e11cc1e6899a83bf1a2c1b387790d12077c42b8f4f0d12215c3378ff51fb21e9c3b08f730986137c08883291fea2914622855b02823f7c64948579fea19bc4a089eb13e23c844ff83691f6a156c3b0876d192640bc70281a505f305044d541df8d160d9c3bc868903be3d04344877906ce1a2c0ef8f4f0d121de41b3868b03be3f64337868d0b5a1edc3be82f903ce26247b4895485f31a34344868b06ce1de45f6832905f228b20efc66f128226b44f58f2113fe0da434184c10d1a16b47238c43079a0ba40ef89d88d1722541b388570ef221643458767865a17d4502468b9562149c33787f11382265c80789b7137216b42608319085a10bc4d9861f0d160504254468b8ab61d9c3459040895335a4330814d0c3e0d6c1ab8fd50716006c0178f5d1c3e12a41ee846a912b0d9c42b85270ef219bc42c84731f1221f44af89671286257433e84c10d1a16b47e1487d83ce0db45038a0f10f719bc3468f9090b321642f78a1090b317bc4e1485786ce1de43378689155a2b144b589c509821a342d6836d0f6e420450944739ad219840ef43678d121de442b887b10b10be60a881df0cce15540428de10afe0bec17c908720c6322404880f31d2e11cc1b3893890f70cdc7b141df82a210dc80b814d18ee0d6c1ab8fd518f20e2c00d81df1eba078242ccf7513c5215e55385df0bde2a843158aa48ef3417c3bc82f30cf21a2442b887d1ad221ec44a8b3705e619bc80d8a2f0986411442c87b6912b2adc5548edf152521ee5a28b39131a2aec43d8b1090fb0bcc82f877910ae21f444a901b166e19bc51784c3210a413a517c331148d22562f78ab890fb1de443bc68911b1215e45f8779a0be19e434487791ad221dc42b487b86d209e243bc2f310ee21f4293904b02820cc443d487d91aa22e447188cd0a323d4a43bc2f31472149c8258141112a41545488f531555215e82f866f0d122244462904b02820cc45174779a0be1de4179866f0d12322c42b852714620cc443b887d1ea6220a518c2f3209a28c242bcb1f151e412c0a08856951f2a6c54e8aa5151e2a8c76f8fe699170bcc3378ff5118a28e445c88e311aa40ac42d4a3995662b147998a988ef3423c82f82f30d12412c0a087790a4e28e443d4a318a4e28c243dc87d20aa21ea622ca1314c62554522907114a128e629383311463225482a88928ef33fd444f830f0622239447188cd11aa216c0f181110ef2322a517ca31145e28e4838894890af215c45e83691889423e344889110f2423619888c4a117054417986791c8941d631782cf200f3f9406847198e3238a227ec4fd0a8d194e3298e288243054426490070aaa048483a42798d1a09e213dc27b1d014226346866f0ef23a2a0a6c02b02992abe84087b695272abc7a98a92a10f070c8315085912e21661b48858a1070bac3379081097e1e52642c1e705d63212840c2eb0d061e0a7b4c2eb0d063da283fc5191ef541f620d88a0a0f70f2c7234279885e09e283cc11103c60c4a799cf331ea5376e6ed8e708ef310b415e83690cde1a4c3848285010e1e943c28e2907861de472c4ff786da31146724c8982e63fdc0658195191139167228fd4a0ef1c243c4507588723ffa725c6ab0b261e6c0d28e4aa077) (ReplayFast.packedGroup 6 0x1e3c71482770c150c663fb81310d123fe4179885d05e60cc442f412182421a1c3d34121802a1fdc2d6868d02620ba4333812110163ec2090c7f702620bcc49a801502421fdc09882f306320c7a090c6891ff204c417980150cce05446f085550afe1f1c3fb86611d56048434c8f10901b16b4346880b8cde3f223fbc68910b61a24337813105d20bcc34685ad002a199c7e488708f4f3fcc7f78f068d0f05447f941318f4e04c443f86868fdf1a347f547a7826221da377c6690b6e3ba2343c131002a402c434465b87a613ba306c04f07b6151601781fe826304c434385448ab71d643774545802a19dc2ad84c70ff215147e881308ab7151430681311fa20cb42ef85ef0ab61fba2a2c1310ed6404c00a86770a8a196c3d3455b98ea0e0c2ad47a78ed618342a28c75070605046e088648ab705046e0454582621dac79243198cee19bc18c8997133e0da42ad84c50a8a17bc4cd8d6902310c6633b900f0b5a1a3c3378331136e131418c842f133635a44e185fb136118363b58131002a1e9c433832d0bbe17bc525862b149d04c600a81310c1a19dc32dc4c70ff11836344876b079f3fe4438413182621fdc344876b18ea21c40a088cd0a7e13141e741318fee0054344876b101604c40a0860c82633f64347853f0cde196c40681e713121314098465b8cb616b41e78b34901b1a3c29f8fd90cde1edc622908320691836344876b0fee202c347835b04ae18347ec8993190a298a306c80b0d1e1a242d68fd90c19202e00a86770d1219bc4ff894113d609d42ad84c50a8a27646b48809940217c44eb47f987063fb23fbc689002a23543d3c1510cee1324722476ba01600523b1cab306d2262a254c1ef03ee00c2239c16d06210ca681d89d684f7225454c42759fb240e200ac01511ae09d400a827b1fe605040a883291e0e156429383830ec62342194c01504ea0ca479189de8653416413dc275002a09ec4b28331129d09ee13a801504f60ca42398331066e2692239cf3513790ca61948abd06622962194c527113219b434683690f6e0cc4179832910122922194c2f3211612fc822427b895228d213ac01503bf1a2446f4015802a077c13a827b1fe60e0c78380810292160482c85ef065241d440687f884f7077c13d827508e60cdc4dd432994aa0cb44fa427b83be09ec4a6827503be09ec198896284f709ec13a801503be0ca2356c5ad0c1b19bc6ec4329a052225c7b883690cf217bc82d8d69119e09e445a427b84ea077c13d90591f4e277213dc1df04ea12a4519427590ee077e00a902903be09ec13a852706521ab43068ff31e0e02040a081490ab216043b587631f6d1dae3f590750bde24fa356c3830c1b3ec449a432983be09d400a827b0652183419b85df134e18ac2f7811886530ca40ef8275002a09ec814866f1fe63c1c0408141029215642c086ad06da0cb45269047101641d42f78a4e8d5b3fcc0a481410102149c356876399be40ba356c7f720ea17bc4f7460d8ece09ec7c4432983be09d400a827b20520e0c18f8329066e149c1b48fb907963f4a194c27507061d9c0ef801504f609d41c1832902320e0c2ef862b134d0ca63208762863f0bc419b8f5e85e3282c4dc42758d12216c1948689002a40a47fa81df04f619bc17882750c1a0da43db87a70efa1db44718279063e1ab40f38e29079622ca356ca0113b235a434d86610ab225241ab431fa0523fd41b48279063e079c3568894863f0da42d682bd0cde130c18f831713590c7e15e866f06d21e9438387b70eba130c45e43178d561cc41cc8317063e310a356c369211109d60ef801506520bc4261868920523fd413d8ff31e0e02040a081490ab216042a387690ed61db43be878b0d5a19bc3d3836d13fe1ff42d68db91ce241d4216842f04ee09d450089d90b8a19142ee83c3092e27ec236863d2031183634490291fea09ec4a142f18d1240a413d89f106da079c3fd9029167e16b441288231fea19bc7f98f07029215642c090751682392c3db87a510f63a2c24b86430efa1c1c587842d050a0bc42e243298d1200540ef827b07060ca44b58fcf12810ca6344801503be09ec4a583291e8227fa194d02906e60e0c306894b0cde0da47fa87b712a21df42d6895303ce0ca42e283cb1449254e31589fb0bc2275a4a8ca651401252e1c190291fea250e4e28ac506da079c2d6866f0f6e1df47d985c48c1b3fd43fd860d1e8627fa306c4c30cde18341b482bd1f6a1aac3d287610e621c1c1cc88bd834a13742c68e5889bb137c26e81110b863e7c0bc48959f0627623fdcf7313e109ee82c827a88c319bc346846084f709ec81487fb0bde225443c90290bde225429382f30bbe22f47a9894312fa18ac4bd4949828240ba4a1c6791ad224e61988952917b40a442c48958a4e0bcc33c8969113625846b48f5312b921e6198895090b30cc44a547fb8a4e19e481485ef0ff6226c1b48f4d1f720cc453083cd1ad228aa3fdc5ef0a4e0bcc33c90290cde1a343fd83691f6a0cc43db876109c6215e3ff8809898641123ffca4f1ad2289a271c3cd10f641e427147fb8bde149c2ef85f505e640a45428f530ff62a5c3158a948ff719e46b48a8a8d170bcc63b835b0626095c0888dda8c1b17c4546427b8d12216c34488e3205219e4345827b06d20bcc33c830f03c6239443d8d691171)))) (q (q (ReplayFast.packedGroup 6 0xbcc7b54097829a008c0db81e1012e09de13d8a0f1381025e0db814904ee405c13e831f1ea60a0c7d8809700290a0e1b483311f720f2c19b899884fb052413b901705e23d4c00a8767012f266c755861f0c5e025a0f0c023029a3dac0dbc277036e09f40f08f4d10f2130c347866f20a5078633c8d690cde1a340f084c31ea6414c198894683c3190442c86790cde0da41988fb503c21ffa13ec3310bbe18ac51b41b79122226c13b81b70cf235a47a9888e836f17d4542414d829a046601181b704fa0cdc08c427d9422270a13dc331066e26a20dbc5ef00450536011867920e60534832416f89520c3a0a6c14d02de0cc4441416f829a17bc561414d829a09ec49c83310be225120a6c68d09fa113433c866f0bde22741b4833110ae1eda011c01500461984344827d0d2e05340dc816e82db0f340b6416f870619241d1414d8cc21a5c6b482f305f60ba43338015029a18bc7fa8f8d05fe3d0c141856f1b02191c1c585a3036e05ba141c66f0b5a3dcc2618283131225fc19489548507079c14183cd1f090bfe7fa866f13b227fc4d689f1079a16b426187d90d0218ac4fd427d80461a243309065002a0c5c17f8015062e0bcc17d86670ade36041c4838b06a231fc0b7c16f027a145413e8d0c862f0c5c1dec4dd00290c5e17982e90cce00540a690271ff23fd433789f113fe27ac4d6831706cf16b48344329879a0d9a13ac2f305f6199c00a81511bc215542b38445003a410a0b7c017025a3fea0a6c5691bc1008e011827511c6008c0a68275002a0ca40b782ff870636020b7c01505fe3fd41de8f5312fe2a640b78ad2877b19bc3b1898b161e1edc43d875d03ce138c4f84329804609d446242ff8aca38b20a6c14d00450a0e3298ed484f725a42f8895a84eb14c400a414da02e00542b790290292360434383830a623fd413a814d13262b1459f8b0906d2130c83d414d802a405c2b781490d0e36041c1853104ea40a413d87fb04fa375c0a689950be225e213ec2830ff9053626190270b5a3fd40a49017002a05340a08db9085a391c1e183cb102a10da0a6c14d1faa0d6c00d8257025a39c40bb87910f2e021c3ae87091e120ca213dc6791ad240a400a856f1b0214c47fa8149202e1a1c1c1844d0cde09ec261868b08e6168c24b831910261fb472c882e84f719e413e85f115dd09d640f8dd706322cac3c08ef283c31d84271416f86d2396a0a4c38b02920d5a0b6c3cb15a504c62d68778812f12b46eb857301a202446da4023802a137401180970d1204c44c289931ea625fa098c09700461a2418b868f0cde05b42d6813105fe3f643db816f1ea609ea0b7c3170d1e2c748408a3c82db2ca45628b1706d23eea098c09700461a2418b8277002a405c33781311ea6276454c88190cf23ed434b90670eda18940a0814902d904c618b89e3154e2c3433c83690262419a0b6c5470ab2375a04bc02304ee1a243b18ff516422cbc1328b0e804709dc00a814d202e05b404b81e10d123f6401189851f720f2c4bc40238d1e19bc7ec87b10eca1e943838785062e09dc00a814d202e079c13a81410292151c2a48559085a1a6c1c480230d2a05bc18c82839e96204a0b7c5a302de11ba011c1491ad2008c33485a90b8a0f0c21b882b10264224417427584ee005480b83571faa0d6c63f906707120e2c01082571c3e1a5418c8283010e123c23741e184ee235413b8fc1114e17c4469409784ee00540a69017012e05b60dc8ff307063c1c1d1814906aa15cc63c82a518fa09a4010802f03a2078418c84d9089602447f6869508dd025e1de816d012e278c4a082751ec23ee204bc277002a053480b86751f82419c0a480231fda19a41c4878f0fd624fc3b580970bba24f23c7c0150cea405c0a6827720ce008c7f6838906e619a40a481411f821a3c33787a70f1e27f44e1900913d227847da84c51f721db42a483c3085a10da3d3c7f10fea0da43f98fb88f1f052400a867504ee405c33783190ed6025c2df801b0f1e0da415e86ab0e620e640d283dd0b4610dc2b9844a8f1f17744df4097802a052418c85b92006025c3c0857303623c5c0bc804d086d1e062d1863b036105b600a816d09bb06e47fe43178986131458e416d802a19e46b4868f04ee053480b866f20ce008c33485a90d1205b4415881f10261fb44088ebd09860da47da83170f4a1d840d2870709b91dae1d983bf086d0ef613b8015029a405c1de89f113ca27b44ed86750982419c01187f92022391c1e589cc877b09dc3e9816d802a405c0a682770cf2412401186790cd2052413b9017002a41ac18883190cf2047c0b685a30ae63c5c6b284368047052426c802307660ef421b868787120ac41aa4437863211b40b780910b4615cc0684319895e129c0684277802a405c0a8856906ae3f547a88f15071200847898c7f086e0342090ce891871005600a827702420bcc0ef42778ed6048400a81df91020cb4435413182821fba090c1df002b1a2409882f3002a048479e89f28243048400a813105e621a2090c7f710fe005600a81211f3a005434488e2824304c400a82f310d9005609882e90cce1fdc0908015101a214a090c121002a0c643fb813105e6199c1c18ff31e0e02040a485590b02404c13b87eb20ea24fc2fd893684ef0e842d6868d0cde06940b68591192613bc3bb83c30f02) (q (ReplayFast.packedGroup 6 0xb9e42385f510990a961838b9d170a01c45b1824301b610a46b386b119622694196884700e22d8c12189ad01e209145c68d191726020c1528f590a1a0b9c2f2839b132e2e52432c9b110ca19e444889d10bf627e416e8f3e9123219433c85f51ede0b7477b4865936219e441fcf3b107d212e33c88650cea2334425889105ba2322425c84b112719d446648918cea19e443288cd066e224a425c3391095218e33c86751e4d200e4318b8906422dca061c0f10cea19e432f81950736030c154880301a216043b34863863a0c6c5b8485d8cea19e442e88410672221a40ec0fb026d1fc614481fc8f870b248034529903a1f0c43185290fe21f0c28b88cb0cee26e421b48638cea19dc79686750a2e23343ee89b911b1207633b867910c6207433a86771e52231240ec517103a19dc44888be903b19dc465881c9123224433b88ba9123145c33a8677112223124dccd811b1a394c15b89ad104526de0dc85a091231f0c33b8337112236046c68e53070a0e1c41149b3809e26ca480cad5022a24024dac6750cee19e456e89d7022a241a3c0c3371395030e33080c30f020e32286c6951f46232c32f8c6101a2124c28649b38cee33ba4d8c6750cf221c24d6c65f032e064c28749ab90e2079c46f49a98cea19dc46247c3822219dc33c87c2904304f4015821c8fc7044433a86770cf23fec3f188209197197c02d805f0a21232646485ef1195269e24a850c934b19d445947c39ff61f0a408c38320de1a6c4088ffc9347140c63249a185663a924cfc2d107060e7a224c607085e1124614499d8036355a051c045014520361d0839f092a20324cdc5830d35257e06c82410c8624f2071c95d046a257a01ec03d01c5265e18d899482cf059c0b08be8932b0a8c10749938b9a247a4c6c2710682099a3dec5cd05461ef24c5c2b304292626837863e930f121420049838ffe1a6a328c68d0ca126062cf80f30b4125f64be816502c22fc24becbeb02ce30424b4c96917a9058e5f28bff02c630124bdcbfd02c6300a4b4cbfb02c630024b3c5f916a1257601b895c92cb09040354963806e0192429c22b10a5258601483da824f040c093495f99ea0afa4aec23500c5254e33f867d1431254605d80cd0971253e2418fe8929b022442d494b82ae252600c8940928f0bbc1a54861865a21824a1c19d02ad250601683da876700bc01682fd076524fe0bf8ce1194524f614c82c2927703bc03a49398c3a354a49ac1d7055a0852499c48b076e100a0f6c5cd03da0faa48fcdb707d6004e00680130405235e1d890368d431a8464848d399320932468c6210521233e21e8554918f15a42a8421b856a086a251c477094508060278200917b16dc1fb85da916b048c6fc48a981d606fa43cc37310f12276221854e8f1b15e46cf45198a321e348188eb4913706440ab46c380a21b0a0fdc1fb1bde31ea1e8c44f07a122661908d88912f03bc02c81a31a45225623e83ad07d1223e0c281348d970634365446f81de165c237480b8b5a202a441c0d900cd21fe303863e90fb386c033487985720e7a43bc5d904310df60c3837c90d30c8467345438d1e150a0f6c23903d9219e0c08da885c70aac171485f86363bba42cc29d0d8e1c4c7514857883a00e403248538df21adc031800504152126689841118da1e7c00880031b49210e03c8ba28c4f12b43138444905f010464742c985aa0b24068482b83e60c3a414c2f70621208e0798cd8873306ec3ff42bd86d20af41cc481f8d220d9435548198c5a374a40ac1f318d5204e3ff869b074220461cf880d855638d23ffc387070a03423fec5690b451fee0d385908ff3218c19c88488fef020404285548a4b3b042928bc481c7038c04f47f5837237723f9c6d90d651fc629488a48fdb06e40bc44e1898613823f5c54f0aaa36840ce80d08fa706d41d24565899213340ae438183220572096c04d02590cd619a8565203a0e023c0c08101060d6a18bc0850f01053e0a783168f4f02ec82e426d83a209b23cbc199020e04f23c7c19b02b91e061d880308ef304d400487448ed70b5c14a4767892614523b1c2d705220e8c157826e8d1713bc329c6670621159e2568dfc8acb407442f454989220ff2299c345108514962048bc88a43052c2a8447388e6193a28dc3af09b9140629088c689fb042c33444e3823600c226ec2f505ee00c2232c04908c91366280866888e7122425b446f890e12da21bc8a30a4e22a21e7c0551d850ef615a821c87170264237433590e20cd444f4381867620fa197c89f110e0cbc42843298a82345a081c103020a19a206ac1cd01a90bfe24c82fe863f023c0ba431789ae154217fc3c70a4a30aa17dc37f07010bc626a844485d314a445d4283918a22cc28d88cc80470ef4011427d98162eac2088c0884f3221c13bc32b10a105362888d7f0a19008e0118fd100460534792427582a21552011c023029a316c1e74023802a008c0a68533079d078625584b31c4d06de2d68608829b403401141198bc22d5204bc5f50bee17bc48f4023877a008c04b82f304ee05342d6868d012e0bcc33082e9004604646b481b703c20cdc34685ad03c219bc4cd83cd04ea24ec49984c30cfe1f6213ac36904f20c7a0f0c1e110fa3eaa0f0c66f1372265c4d984c30cfe20a20dbc6611ad209d208cc09705e604620a6c023012e) (ReplayFast.packedGroup 6 0xabe1a98ea70922068c70f8b67055e2f842a68f5b02ba185464642af86a612440d18e1f01a60abc029807d08ee1b243a488c317ca35642818bdd08a20fec1d58431005e2326303826e9187034c029847700fa02d4375858d035a0e3c70848c1801e082a3bcc7550ea21b3c3bc48bf80b203b40684597882210545f1859717c922ee0c0829d0e89225e20b824307d6347c035489380f60a8439e489185360a7c5ec8d1517ad21f66328be088df34f45ee859910fa2f7c075846f17c601d43df821f00762f4a237c46f04963f04765487d8a0621be344853a90d705ec0bf817d179a2f3c2828e1690d31a645f348658d322f6a419ce19179d208641985c7092a123c5f38be1112a13ec4108bcc906734242478be0903b08ec01b8db28fe304fc5e645a596ce006c01781db03b21fc40eb81e3017e03ac07780ed17b20a3c0eb8bd704e62f945f18bd10b1a00bc5b383fb0a12169411b89128fe31a741fd80bf00d91dce62f8f1a8ea7073c12382168e7712043f88be68c070e441bd403b8752217423c850d03da170c5ec80e10c8620742e68bd5056a00ec1f48603091e2f84251875307a1180e07580591a5a03445e681971e3500ee2e1803b07521cec39a83d117c21d0c35d87410ee621744318b9f03da123c5ec86431066180a431c0db00cd20ce2e68bd5056a01743a186bb1996143423c805701c236ac4198b9f01d603440bd81950e7a0a745ed481d903a0faa0f6cd3d17ba0ea442e847900e22f4c180803b047207b45ea8249109912960708643094921762088405173e212e69e8bdc9067171c03e8be100f62f5c5b385cd17aa184c6d88ebb18f108861398221058120767d68602900732d45e7480180f63afa3fccbdd08be253a3f8c47d08f22f845f18085112d1f8e22f8bdc8fbf21a45e647db9a1e2f323ebc23517a51f3e161839717a11e8e6258b9e8e0b348428a408f811e05e2295c52b178a1044615452b880a102c5e544538d1a114a21bd015086e409429588be8d5b012c09446a184b21ab204ac62105a6025234ec4ff0cd114262848c948d1f035c0d444558bb238ca229c68f0d2229da227c44f180e114c5f1444f88aa113c5f0467581b6352c251466b8472246a2f2c4790b1a103425244a3889e128a2e5c04300d90cd616982d70cea19e419a45c98472090c5d945b186b6066c1aa4157821a055a182c5c9060a16c42e483051769172611b823b044e2eda2d8c22d176516be16e82548aaf048c7fd452986be0bbc1ba8e5689bf130428e84de82c7230c0b1450d90021f5c2fa87ce87bf09dc73e87c4878b3344618433980fe020c72e4307882e3b3a182c233048208ec60a416582ca2fba180cbd30b862f72142cccb07d509de04180811be907f63d18d1d1d41044e267855681f700bc01682fc818715544a1854e812b07cc14840358186143404a8679006a20fc01a8095018619e443585f50bde21bc6ee80fa80c30e3c7934035812a030c01a8061022617d42f780fb1bba22c2089c67903bd03ee33c8ef680c30ce418381110cee19e43fc8115106605e469f87f116b900d604a83390186044433b8679006a044c3fc81fd022a0a240bc8832806b00d4030809506720cdc1968307018614a45bb8b85170633cc06b8ee116ea03ec35b8e190a0a1bac5c381178b16060c0d64113812a030c33a86770cf2044c46085f50bde22c46ee901e8227018404a832d060e030c0888173022609143cb85e48227030c088817902be00d4030809506720cdc19685290cf209441448f1f0056071c0e8886500d21ac43668cb1103a044c5bc8b8d16e233546748183171d044e68c820916f602bc66a40958186044433a86770cf221c446288df0fbe1f6c18283070602224c08b811302f2021c3f182b9100632641ef80d704ee2e0c144885b1e3e07f40e381cf03a2087c1428b8b1722018c38286b10efa1a741e2809487bf0ae408886790cea21c44498179010e19dc4628113022e237c3358b5916ba0a2442d8f1f03fa071c0e781d1043e0a145af8b610e0a0a7c3be84db012a0f142e086a10b961e0a04ac29f0cea237c04a85c50b921a8213bc0c30cf219d44388305060e19dc46281170226044444981790fc6200c1ef827710b90f7e06f867507be107445943df8cf219d44388677118a045c10f80630d620ae4088889302f2021c08987db0fbe237c04a869d0b62212c42d8e0905120f5c5c04095857205e4043867511be19dc1d385af1096216c7048289012a0f7c5c0484b850a41dc2e248038572021c33a87db0fbe237c33b88c50cf22df45bb8071051207f45ad885b1e3e087c06d8285038e10a4382887d0efa16bc1e285c48fc7030c286c6790cea0e9479340c38cea19e442588711096224406188930fc619d433b865f10c60e7c0ca81b9036a14f4465850d10060342449c6751352045441e450d819e032c28648919096224a432c4230852105c5cb89b3173503ee5ae80fb16dd212e06186950cf2077c2f785f50c9e22c2401c493134d14364658d0485cf124c69642a59cda1f12061c2e70a52212c43282a5060e19d433b86790a1a030c28288c50a7a3c9c08a8f051079030e06188030f3a2dbc18e8b7e8a1b0b9c28645e596ba2e0c5b7824301b603ee6b380fb194a04da286c675110d0b9e4328339066e0cb417388750bea17ec52d82dd1419))) (q (q (ReplayFast.packedGroup 6 0x32c01b8bd3039e0852036c7bd00e602ec00d806d03b21af45e641d98f7a01cc5e8819517b606445e787bd03b2075c1ae8bd68d7b2e7c3de80d700e6073c5e9803700c61ac436686bd02f6066c0108e1d0269207606680bb1db601b23dec243043e01d605d80748487090c5cf407390ee2f7c05d8073173e105c42345338342068c0cb8bcd0d7a2f42039c06d00e60104180884c86bb0d74299477397ce268c5f0471f89f60fba38ec6b10d9a3662374c31d17b51af65cf824317b60c745cf80d702f61af45e980371992018c5e786b1033a1b345f3813909e613ec22a8bde8dc71b3440140e3973e09045ed8395053a035c35e8bd3006e038c138827317ae075c61b8c2f04d22f7c2e386131b662f8235ec1a517b61e745ec839d072a0c7443943a99ac22f721bcc06d173d00860eb8bd7039e2f4c013802106f217640be877317bd0de6279802f07fe20cc5ef433f83ae2f5c0e78bd309e600bc0138021067a317c5f384fb17be17641ff433d85322f640be89628607105c05980a5052e017428683ad0606171c10d8c2f043a3b7410f8bd700562f4c14c803717b2019c358873907d213cc19e8bcd09f6258c62f8be6867b067c09f4303814a0c0c5ec879d103a2f4a181c417075a02cc1f587430d7602944b2423981da0924036804300820c045e9824904722132173c0cd006e10a443186b10e720a9c410411781b6045a0d4cc2f17ad05a62e681c900762f440bf8059041a1be463682e70272328c1cb84fb1c3a2f645f3808101da317a037c06f17c608e407ec05700762f440bf847901be03f45ea831d07260b9c19f86d30d9e1cb438f86e911260cf40d48bd70606075c0b48079016a0a745ec82490f6905a60b486e319a2371c1bc433f80762f440bf80570272328c27d80091c3a2f9c05a8081033a0a745ec80ed1a550b9e01d8bd101be05fc5b28b6918da1bac38e8cb503520cf41b78e6881fb0c740e482230546082437c8cd718da1cf40048ca280df0c7401d8bd1072605fc0378bd50392088c151820907521be2037c03b17a20dcc0378bdd189e09245ec839d043e0c741c98a0d140a17c42fa87ab067e1c74388406f81de0c7401d8bd107260dcc01d8eb3073a1024502403b81c21ef45ed80fd17be0b9c771824717a600ec5f18d3d17ba0c04204806f003234d450e846f863a2f321d4c72b06f50b9e10f80eb047208f61da8bd281fb03ac28680e101fa0ad417340fd979a03f477141ed9276313207ec0e10f7a2f6c1248bd9063a08f2070c0eb17aa3b8c10f89b117ca34f42378be701c22f7c07e8c5d0f7e2f5c00e803317a60c040e68d851cd6171c28386f3179a1bd437881eb04e62f6419086bc81c326c45f2846f17ce34f45ee8ee3043e2f5428680eb00b2173420483a909020fac3a08ccb19421d543798bd7056226cc5e681931a5a208c2478be317c207b45ec80e10c86128a4d9cbd51dc6087c2e689b117ca34f45ee8409075211bc5f3848107d61d04650873f18da0c84106800f0d9526c669e8bdd083e03ac3df8301115524ee00e806c909700743b747bd81d624ec03682b3032a03ac02c821f048e2f4c28687bd01a22f7c2448be3007700ec425493b8566065402c80170082010c5e98bdd1276087c3de8bdf0076208c5f1493b80862f740208bd30f7a0c0411c8bdf0812246a3dec05901d6065428682b31a191cde6af81388d7b016428686bd17b6065471c839b199e2f8c0f6872989262f7a35ecd3d00e20c045e9823917ba1ca45ef86bd18ba13cc00e8c65189211b42278a288e5334f45ee8481075207b42048be30f7a24ec1248bd48d7b01c45e9823901da26c403a86d3049232847778bd48c0737fc5f0423d83160a741c88603173e036411e86bd0e5a0dea301c18b01d634f43df876f17ba2f4c00e87370e52180a39bc6cf0e6e26c42798c6518922f845f183ab07a126c60c581388c070a7430140fd892603ac02c80831d060ac45ed80d11a5a0a8c0bd8191179a2f3c19280fd0da61cb46508eb917a601c43018bd881fb03f42798c5d135b007473549a98a1a17346a18bde90d70d140a346b38316014c19286050e7a334c66b800f04211816004800b0c0917963b78b9e84bf12ec5f1417d80f617645ef805701a602fc05d80bd016e05f45cf80ef01d622fc5f18bd117b211e4321829904e608dc64e82c103061c545f3875910d617945f2417d8396078c2ec8bdf0b8e034c05f8037082e08ec0338db30d621acc35c8be10dfe05f4378871317b20a64139825f03d60b0430383010c860ec45f1845f088905f607a8be302fa269e23c82a18bb22f7a0bec0f117a203d45f180d3017600dc2e3807b16ce17645ef8daf09e605f41508bdb0baa13f45e6883389f621a227ec13f021213f20bec0510f5e1d145e6817d1065258e0768b9f01e22f4407a8be301a602f44d38bd512c626a410e496381a603b45cf80f117a2269c5ea80bd12c62f7c4d6821c92c703c45e880ed173e05fc02880f517c6034c208884909f6258c5f386b5112621924d6c02f017e0ff24d4cb6708ee11e423d8be117be2f9c2848932934f05fc14f8ca6934b0a6413980e31a02338a4cbc4f309f61fc24a7c18d0312060c5e68bcf1b462f424a1c739186e30bc5ef85c7082e0fba489c50b17cd232e23d8c54855f017c15748c3994e2f5230ac5d70cd1) (ReplayFast.packedGroup 6 0x1a6010800f08522f8a010c00f17c601b423b8be108f62f9c0348bdf0042268c5f2402180422f540078be300da11ec5f381a317b606845e68325032e2f440ce8e1d018e16341c9893e80db003c5f180c700da035c5e880db173e037c5ed819f179a068c5f3858b033638745e7802117aa0c846ad893f0da60e5c6508bd900e22f4c0e482230419037e0078be3018e01b406d8b9f01be035c5e8802117aa01540bd82a3016a1bac0708bcd03422f9c2c58393035903860108bd5001e2f8c06380df02f60a8c0348bdf064a1acc3dd84f3043e207206fc00f17c6031c0348bdf00422f54066807d00f202a45f08bcf076e06640cd8bcd17b61acc27983fa81b7003c5f180c700422f5406d8079000200245e7819903362f345ed8efd1b2d036e0078be3018e01b40108bd502f608cc35f82a317b6067c0cd8bcd179e01ac35886cd1ab5035e0078be3018e00845ea817b01c2064c0ca8b9f179a3d5c5ed40c781b6037c09a407380762f42036c5c700da2e7c0348bdf019a02ec42583fc80db171c0348bdf00422f540bd80cd00da0ff46ff83af17c22f7403e8039045e1b0a036c02117aa0a8c103820517b601b41ae406980d22f340cf81a10d3501a60078be308f200845ea817b00d22f4406f807309f62f9c0d1819d17b62f3c70e82a3064a01e43864073801e2f8c0348bd101be11e40398bdb03362f3c421802117aa0a6c5ec807317b6003c5f1806917a211e406f8849173e00845ea807117a6088c190816880e7003c5f1806917a211e406f802117aa0a8c2e686b280df01bc5e94069801e2f8c23c802117aa03840c88197032a2e7c5e78be717b6036c27d87a8801f00845ea8231018e01a45ec800f173e00845ea80bb00e22f4c42f81c917b6067c5e6832100e60832063c00f173e00ec5e8802117aa05ec37c8c6d0e56031c5e68d5b06422f3c0cd8bdb054633b2039c84b00e5031e0108bd5033e2f6c1518199179e003c5cf806917b201c45e981c90df21cac37a86f100762f440bd80bb0196349c3b7831b07261bdc180801b00660ddc5eb898d03d501ce2e385cd189a2f7a034c021001e2e7c03980690572093a039c0bb0f7d01a6039800f80422f54119800f01ae2f440c98191032a2f345e78bdb064a076409986d318da001465086b70d7a171c4ca400f801e00845ea823302f601a45ef85cd082e247c1518bdb04e601b6652806a80d301b45f0807d00422f54119806917ce003c0bd80cd018e03045b3815317ca084c6788cf900c62f745e98033000a35841d78c5309fe171c2e9866904063abc7ff829f17b238c45eb421380fa00845ea86b10d6a1b3471e8bdb033e066c5e68d5b179d054e0108bd5046601a45f3842b00d61ac435a86cd1c7a2f6c0cf819b179a2f3c27a8e1d111d01b61db802117aa08cc03480cd01962d9c6ff8c650b8e01b45ee80390846019c3588cb10de62f5c3098c731c82133c0a9820f83ba09ba036cc6508be1e9c6f583d6801f00845ea8233019a02ec053806917ce120423f8bdf17c20edc00784231bfe2f7422f87a70c4e12e2007c0a700d22f9c2408bdf001e346a034c02117aa05ec0d081a3179a2ec45ed400f99621b5c36680b300422f5403485c70de6082c1078bd7038e003c0368bcd064a2f6c0ca81a317a22f9c3cf847f09e621f2036c17b019a032c0cc81a1179e2f9c23f8be1076e184c137844b068235d2034c6cd014e00845ea817b00da2f6c0348be703422ec45e6406d832a067c0cd81a317a22f3470e8be70f3e11fc279893317c101a623f8602804301b40bd82130d9a097c5ec8249173e0084299806917b62f9c35b86eb06522f4406b8393035a045c2c38be30c961ef606680bb09750ca60c9846f03b1097e12f80d981ba036409acbd100762e7a010c2130d9a05ec0cf819b04e62f3470e8bdf026a0084710425f84be0e5c1c88bd1032a2f6a12fc2130d9a05ec12f870f0e221ad43758069173e00ec5e881ad0f7a0ca45ef47bd8b0e00ec5e882b902f6033405d827317b60e743e58be70b161ef45f188038c8212ea3e5c1a1033a2f3470e8d988f7b015c24087cb10b10ca62ec80cd0196087401783fc84bf0ae4036825f06522f7c12a86e7839e3882194c25f173e01a435a805104261b340bd80cb04e62f6c14e83291dba171c2998be709021cf4006889686530ae412a806c84bf084c366806d0f7a032c01d824717a22f4c12f8bd703ae30dc5ef805704e62f6c698827104d2184c5f0807d08fa22ea139c17b033e066c0d18bcd1c3a3b445f3421380da1ef40bd86b10dce1c2c0348b9f007609241238bd117b22f4c1cb80dd035a161c1098c2f17ae097e14c82731965084e3de806d04922f6401d8bd1072e037406585c7042617645ef825f0f560b1449e8bdb04e22f5c0cf819b034609a43098bcd179e2f9c3038be109f60ca212fc0cd01761904321825e80d301b43de880317b209145e980370d7a01a420b82a09007032c06c896512ba105c5e98bdf0bb23b7235ec06300d2036c211841717c62f746298bde83b3064c0c881d886bb067c0cd81d990062f3203ac40117bd01b6036807380ea2e7a036c07300da064c5e880d700a206845f38199179e067c5ed87bd02f602ec06580630d621ae435a86ff0e26085449a81c7039e2f5c5e98efb112609745ec847b04e20b943258be280e7)) (q (ReplayFast.packedGroup 6 0xb0c5ec42138c0e16d421983ff075a2f7a106c025027206a40ed8bd483d7183c109413981aa2f6c0d48bd500aa041c5e7807900e603e400c802516ca2da405f8475038a07ac5eb849317be34ec24a848f17c62f9c5f08189081e0eb405a873d0dba332c7508139112a0d0c1a385cf0ba213e20fec22f173d07ae0838bcf03d6062424a8be683d711d40d48bd500aa041c5e7807900e602d436486dd0e92029209cc0bf0f261792052c47501f200ac2498495091e2f7c5f38be10a823a841d680a481ab06a45ea8055020e2f3c03c810900e603e40158373030e07140fe86dd01aa11d42498495091e1b245ef8be717c21d242a08ea1075a0d140f5843281ab07f436e81c5020e2f3c1b981a917aa042c084802500562d9c06a85c71b222f7c0ed820702722f5a103c18700e603e401681cd068a2004379814708fa1bd429f8be1198e112c303826083b7003c116823317b222fc5cf41398c62076a06ac025003e003c06881fd0dba07140838bcf030e0dcc0d48bd50216042407c802d0056081c09c80d517c208340ed8c6317ae14fc43540d5805a07140838bcf00f201cc0c381a917aa0154084810b004a007c00780d1040e1b1c38181fd0e561b741b980f900562d945b380d503b62f5c0e683450e020df412e8669028e0dc419383230b52150a06ac05516ce181c334861101a904e60e28107179e06a45ea802d0212042c012801f001e034410381fd0dba0dcc07c802b16ce2f9c1118be11d420d145eb813903b5088e5e7820d04271544225420d80aa181c30980d581aa2f5a103cb67040e2f9c240847f17be2f8408bc3ff022e19a2103cb6704062f7c23c8be3040e11f45f04207840e12c431490368407142c1ff41fd838a041c5e7818703522f5402a807902160424039802d16ce02d41018be703fa11e423b8bdf17c2142c6c8893283fb00b4084810b020e2f3c0c3807900e606a45ea8055038a02d4012801f001e11d4068820317ce1c4437c837300562d9c5f18e231a4a03bc5e88bd9173e0e5411582c30c8207f45ef847d17c2081c2e386f317ae184c0ed42078c7e0816307866883fb2d9c0fe420396ce12045ef81fd9b2236120e2c01f004a003c0e241eb8c0e2f5c0edc35704dd071606980c701a212245f141a996ce076a052c43306822322039c297014a00ac73d8072834309240778bd917c6190c20788b082fb2f8c07a80ef17b22e7c20b8964815300ac71040a580e60a5c015821d0c7601cc14b801f004a00ac00780d1014a09bc5eb829917b202a40be80ad8f3a2f4a054c63f05be085a052c025052e007c039802d003200ac5b38fff03b200b4012801f00323ffc1a08073052e03e4015810b09ae043c5e6844b179e2f8410e85c70bb22f7c1ab81fd10d101ce052829701f200b400c801f004a00ac0078bd505460a6c14f8bdb17b22f5c0bd8be300e638e445f8bd1173e02a41a08fff06a62f3c05682691df20b2c5e986990c7e00dc1128be70b16068426b844b17c233e43f98ea08343171c05980a516ce19a46c88bdf082236cc6568be1089a3a3a056cbd505462f6c4348bd5053e2f5c3098be10c0e0a8c5ed80a906a62f3c1a0829b17b20094039801f1c722f440bd8be3016602bc07c802d0b16150475086e10e921cbc219855d075a13cc7358bde81532f5414d8bd9001e009414b807305462f6c00f80d1053e2f5c0158c7b05aa0e32039cbd5091e2f842498bdf075a12545f3801f02f62f8c14f8bd705362f641518bdb016602bc05680a9052e03e4015863704d209bc143834106a62f4c5e781c90a823a8436d86e10d461cbc01b855f173e162c039417b801e122444841398c2219a208bc48f0c1e3902008c2b5006e087c063800f0a1a10a40bd80671a221ac435b80f105b61ce436681c50dd6045c5e68199002204e44b181a8822f2f445b381a117b60e4c08b8be7056a35fc0edc02b0212042c0ecceb10439068615a800f16ce1a645f3847b0306162c2b084f309fa076c2ea821c8333003c6cc8bdb071a37bc3448f268323062c35a8053018e224c5eb86b10e720024008874505460a745ea8bd904722e7c09c8c2e82f7124c1738bde82d3031c214806482a7062c0038003006e328c5e986d5124e1d0c09cc5c70f260a8209ac22b110504ce249800f0556143445f40dd853603740bf81c904161bd437c8ca10e6a1dc40998be708f63a7c2c5880100fa2f5c5f0861318ca31cc279853f0ab904ce2498503134635641fd8be117ba0e9c1e840e18556336206dc2ab117d01a6077848700422f7c01d8bd100b2003c28680d101b62f6406e8699056a0ac45ed8bd517ae06041ca80690b9a1bcc37c8cd70dd61c3c0d6893d0b0e200a06fc6c5049d036e02c848701de003c2868d7a804300841db83af17ba036c5f1846d089e41f206dc02101de212a010c5490042035e2ec8bd48043035c0108be3092200ec5e8800f0a1a01a406d8297053622fc5ec40db8a92171c24883fb09e6142c5e6817f00da2f6c063880110862f5c1578bce81af00ec5e8849107f6142c5e6817f09e615242e380b300d20c8439b406d864a1b444ca4069844e08b45e9807117b1008601d8bd109220fec2858bcd02fe13cc2a485c700b2003c077869917b6143419280d102720ac43698bd719423a52007c069173e00840078be301761dbc021841b17b9) (ReplayFast.packedGroup 6 0x1634071410d88f210146a3410b80762f4423c849517ce103c2c584a481f32f7c5ea829b00ae031c23a801f001e123c24a8be117ce01f41d6840f01f1041e2478be1092a2f9c20783ad00fa015c0638475003e003c0eb8bd7053203e64a7873d1996265c1f440d589261434008406789222d9c03384030a120ef2033c02f00ce087c10c4067875e2f7401c83b717c238545f284270922031c03382b501a900460078d11124e2f4c07a8be300223bfa071cbe519d22f9a070c22b01b233ea06bcbcd03161f6a06ac6b10e6611dc6288bdd08a200e433a83ab0862190443f40b598a62f72054cbd71c762f3a053c01f001e04f2052c7df173d01ce09b8be2804b2e7c05380b1016601cc286800f004a0aac692407380ba230a012cbd1173e2f640398bd50d322e7c01280e280e7029c05880b3194d009615a82b717aa3b1c5ed401f96ce00b40548bdf014a2f3c086810f003e11d4240847d17ce2f842a682050895007e05a8be7004a036400f805385562f62012c0d5179a02d45f3802501aa2f340708bd5064203545e6807301f2014c06b870c80a7014c03d82b117ad014e1558bd9017a03845ea80d5179a014c03980190e7a335c1588bd703523462070c2b5014a2f3c087810d00562d9c0ec40258316219200fc01f004a003c06980c701a2121c5f140b5814a2f3c070802b016a2f54159821d16ce043c0868eb081c3007c012800f01c22f6c0548bdf01f203545e6810b0d961b543a186cf016a2f540c684fb00a601cc0158cd3112600345eb83f1055a171c10e40b5816a2f64155810701af02945e7802d005601ec03e8bd701ae2f82083c0b517b20aac0e280d5179a06340548bdf09f601cc07c8cc0816b03545e6818d01522f7c27d807301f2036405a8b9f00762f44660802b00f601f45eb8be1020e184c7a44107814a2f3c0548bdf01aa2f3407c834106a62f6c19286cb193e36b205ac0d90169035e247861304de055422540b581aa2f34039818d194d004e6db801307e1029605280b517aa03545e6818500e6009400782ab038a035c45f8ca7173d035e06a8bcd030a01e40548bdf00a601cc23a848f092a12243648be117ce2f8c3a183ad09f6103c1f440a581aa2f3405a8bd506422f6408380b517aa02a45ef80d5179a007c012800f014a2f6c06b847508f21cec0688e23173e1e645e840d797b202945ed80d901aa2f340c2807901522f7c03980f91066334a052c10701b202d45ea80d5179a061403c80a917be014c039802b001e04e436086c70f52035c08b86d90e8e1cb427984fb09ee2f5c1a08be717ca029413786070c262f841d684330a7e16142cc837b072a2f4209cc0a917be03545e6801f004a003c23a847901a22f8c0778e23173e3b1c5e8410781b202d45ea80d5179a06140548bdf00e603e401680cf056e0ac45ed8bd7064a0d1408380d7028e11f429f8be10c72112a070c0d3018e03645f180e117b102d605a802b077902d609c8be3016a0acc0e280d5179a061403c80a917be014c039801f004a003c24480d102fa1ac43a2848110d104e605a82b3038a171c06a8bcd030a01e40548bdf00a601cc23c86c90e86103c38f8868822f02a45ef80d5179a01e40c280f900e6334c27b8be509f62f9c02986c70e5a1b0436c886706ee05145e8838f02be33da06bc0a917be03545e68079030a03e40398cd309ee2f9427d8be700a61b1c39686c10db235cc1a28d4102be219c1c78cf717a102d65ed80a917be03545e6801f004a003c15a80b508ea11e40688be31c4603d40778bd101c62f6205ac0d5056a07145e6818500f2014c03980f9016a31b40858ca28153045c06b80d5179a0c840544117805a0ff405480d5179a00ac067821d06422f52054c0a909222f9c06a8bcd08ea06342428be3018e03e4039848b17c201f438640a9803202a45f187a302722f6401683fb09e60ff406a8bcd01f2045c2818be7031a04ec63680d90b8e01cc42980d6822f04e45ec80d9005a0fec5f2811718da1adc2158964827302a45f1801f004a003c09bc0f501c102a601683fd0b8e0fec03980c7026e2f9c2818be500422e7c08b84270da631b40548ca10d6e2f540328005042104de063802d07fa171c1fd84d309e603545e6807301f22d9c0c6847b19a601e43028bcf17aa043430a411781aa2f3407c84f3026d042e06a846e820f1b7c39687030db6335c0e6832504ba082415d8d4081ab01cc07c802d16ce041c084810b179e01e406a813905560adc15882b517b22f6c5eb8bd501b20d1402a820703d62f7c1018be7022e2f84750847f195d07ae06a82ab17b20ad45ea8229056e2f6c1588bd71af2035415a8bd500aa041c5e782b717b60ac45eb8345039a0aac5ec80d90272033c03c807301f200b437a8cd7198e1b6439e8261028e11f430381ea840f035415a8bd505622f5c0e682ab17b2036415b8bdb019e041c5e7810b021201cc5b385c71b222f7c11682070df6082a0f5c53f08962f820d4c21f04560de20c3c6c517c504e606a80bd020e2f3c00f80250312061c5f38c5f17b503561068025003e003c09c80d101a603545ed81a917aa01540838bcf00f2042c084807301f200b40158b670d3219a45f3818903d62f8423f8e3f0a8202d4364870b0dba1dc43a48ea10ac60d04279821304de2f5c40085c70c7e0e34320838f059e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5402e8011124e2f4c02a8bdf026e010202ac00b01aa2e7a029c00d0a1a003c2e68bdf055641b2006c00d00be01740058b9f17be105c5ea805b100e2f32020c2e717c500ee20b869e801b143400782ab001a0342010c00b173e08cc11d8bd5124e2f4a006c00f0a1a04dc5f1800b173e123c5f0849317be34243a186bb0852031c0068bd500ca002c5cf8037015900360058b9f046601aa005c0550b8e0034005802117b1002e0208bdf001600ec0298be28077003402a85c700822f7c2868059001e11e4207864300de0ad4068848f02162f843aa83ad050900360768bd9047e01540368bd50baa03b45ec80ef17c601045ef840f08f2171c0078b67001a2f3407184a50eaa332c1f784f309f900360368bd501da2f640778be30c8601045ef840f08f2034c02a85c700ae00ec5e88059003e05fc03984a50eaa1d5c3a88ccb0e260fac08683ef0f5600341d68bdd17b61d145f08043067e0c5a039c05501de2f8c0768bd901a6171c0208bdf00762f442c58be700e60a74432407382fe103c23c805700e61ce43a2800d07d501ce3218cfc80db01045ef80ef17c6103c23c80ed17b2034c05f80bd00aa171c286803b17a2076c14d8073015501560208bdf0a1a00ec5e8805517aa173403680bd017e034c07680ef03b62f645f180ab053611e4207807381c62ea448f406d80822f7c02a8bd50b9a143401d8bd100b2003c036806f17b204dc15580db17c603445f08479081e12541d68be707d6315c3d6406f97aa01042868059001e01bc068848901f22f8a037c22d00822f7c2e6803b17a20ac415b8bd717b61bcc63887aa80db01045ef805517aa1734005850d00762f4402c800f00422f64321822d17c6122406882b717b60e541ce8914804301045ef800b0a1a00ec5e88059001e04dc15580db17c603445f080c708f2103c24a83ad17ce0fac2c58ccb0eaa008425040558016086a020c00b00aa01040378bd300da2f542d2821880db04cc5ec805501de2f8c321806f17a608dc01d8bd100da1d5c38987ab17b6010405e80d90926003c5b3829b04420b0c1608bd7071e09c463e838d08020ff41a7905080df01040998bd900aa03bc5f18643017a1d4c5ea829b045a01b43ab871301b901b6020813317b201540778be30c860364249806d07f901a64898bcc808304cc5ec805501de2f8c32180d90a1a016400f85c70bb22f5414d822d00d21c3c38a8cd70eb2082c0e381c917a60104018806d875e0edc5ee8be10836128a034c13317b217645ea822d053601540778be30c86037202ac13317b2124c005850d00762f4402c800f01a20a5c15a82b1056e2f545eb8bdb045a073402a85c70416335c3878efb0479015601d8bd1056e2f6c0c082b117ae01ec0998bd9056a2f541168055052e0364005806917c6190c3d5870f0e16335c3a28d1908ee11ec1928be117ce2f341db820280d303bc0f64053989e2f74204800b189e03bc1da8bd3060219aa010c5cb08a1002e2868059001e002c5ec8021018e01ca010c00b17b209245ea80ed0a1a00ec5e88059003e003c01088bf08ea014c057817b05462f8c5ed813301b612544d48bdf17c22f9c20783ad0b160fac39f8771132e1582029c50d001e002c5ec8021117e11d41248bd5043e00ec5e88059026e04cc24a8be317be2f9c20785cd0306247a010c0530017143402c800b17c603bc0078021090a034415c82b500da093a010c00b17c603bc06c821f0a1a00ec5e88059003e003c5ef80690042122406882b505620adc5ea8bd717b601ec0e686f3072a060475786f908fa12043758be117ce06ac0af8ed30dee2f3a036c00b030d00862c3802080d303bc2868059001e17345ea82b519b100865ef8021179a002c5f180ef043e143402c800f00d201b403d807d17ae2f842418f0e80d31204034406d80762f440368bdb053a015c07780d911761c2c06e86411fc501b6077850d1a75008606c82b900762f441cb802117b60e74036824700dd01b65ed831d00762f440bf821f17aa17344028ee500da0f94502402180162f8c15c80df001e0164077850d05663362005c21f00762f440058bd5072e029c5e6817f004203f45ef40218c86036401d8bd1004206b43768713127a30dc5eb402180762f442c5802081fb002c5ea803b17a2029c5e6817f072e091c5e980d9043e143402c840f01fa2f6c08b858b17ce317c0d08ddd1119045e2078479035a156c252400b8c86087c01d8bd1003e003c14d800b179a038c0558bdf01ba1c543ac8ead17ca10943d68d8f17cd037606c803b0f9d02ae14d8479081e173425287551996335c6b1400b8536036410f803b17a205fc0058bdf08f2103c4c9400b822e00ec5e8817f0536015432180d9043e002c0558be519fe11dc23d87728157002c01d8bd102fe0a6c02a864301b21094465802180422f9a005c03b17a205fc14d805501b201f4055800b17c20edc24580dd17ca109425287550ef2335c2798d4d0415037603e8be1076e00ec5e8850d00b2007c5b38c651bfe13fc2e3882f01ba2f4a08bc03b17a205fc00785870b1616345f38be5022e01f403c80ab17c22f3c246854d0b0a13cc2818ecd17bd045e01d8bd10b162f9c0bf829b00aa190c06c821f072e00841618bdf19d61c2a034c06917cd036e24780da821f007c007813e81c700ec5e8801f0b16) (q (ReplayFast.packedGroup 6 0x2f640018bdf0822034c035400380020a645eb829b186e2f52000c0a7179a001c069800b173e00040588005000600e4711400580762f640058b9f045600145ea40038002002c01d800701ee00245f08bd1004a2f7c0538bcd173e00345ea80030d621b346588c651bfe13cc2e388c10f3d00260538bcd001611fc004400397a200345ea80a7179a002c5cf803b000e03dc5ec8001004a2f7c06980630026000c5ee8c531dce171c279885318da1e7a006c001004a2f7c00686e717a500360058b9f00762f6400380d3017a003c4ae86b10d721bfc389804117ae3bec0068bda808300040128c3717bd001601d8bd90002002c5cf80050fad00ee00080b1014e2f3400380d300162e7c07a8be30073230c0128bdf00162e7c23d8be70bb2019a012c0a7179a001c005847909022f8c7118009804a2f9a002c1cf000e02f40058b9f043e085c002824117b1001600380f5134e2f8a000c00900022f540028011843e002c5cf8c9704762f4a002c057000900360e589a4800b00240008bd5000a00345ec800701a6002c5cf8051196e00cc01c803700a62f72002cb6700f601e45eb8bcf03ae0d4c7078dbb1e5d00060088009014e2f3400380d300162e7c0288b6516d200ec5ec8041071e000435886b70d720164375871317a20afc0bf868f0e8a0dc403c8e688003004400380d300162e7c03180550002001202cccb10d9a029c5e6800700162e7c00f81b51132356c05440418012029c5e6804100b2001202bc0a7179a06345f386990011015600380a7179a05fc5e88e23031a2f9c069800b173e215c0358bdd10ba109c5ef8d5917c9001601d8bd90022029c5e6800701a602fc0058b9f00a21d1439e8cb7079e1ac466b800509e601ac10583e70b8e01d2020c07b00f22f5c7088bce8077029c5e6800701a6002c5cf80f117a205fc653400d814e2f3400380f117a205fc07a8be301a602fc0058b9f00a21d1465b86b1000600e40358cc117ba10442798d6117bd00260538bcd000e034c0058b9f17b6062c0048f5717a900260538bcd00162e7c003800d17b203c45e88bdb01a61e745e9803700761ebc03180090e3900ee0058b9f0f3a2f4c01b8007014e2f3407a8be30316034c028821f126a2f5c44986b502d100360058b9f001a08d4115803b17a6073c5ea400d800e034c0058b9f014e2f345ed818b001a2ec45ea400d814e2f345ed818b00162e7c028800701a600343a286b100262f740208033006e014e5e981cf000e02f405c80b700162e7c00f821d0b8e00c418b83af17c21a945ef4041814e2f345ed818b00162e7c028800701a6003465b401380162e7c01c8012801b2f6c0538bcd00f600040048bd7001a2f4c0e8803b0e3a004a01dc007017a002c5cf821f045608545ea4013800e034c0058063173d00365ed800b173e00240538bcd0316001c069831d194632944ae4007803e003c0038bdf00aa00342488be7031a2f34009813e801b001c5ef800b173e01045ea805500762f340c58bdb001e017c70f8bd7001a1ac465888988077004c087400d802600ec5f1800717be002c5cf800d00822f5411580530751004e02b8bdb00aa004c02c8bcc802700ec5f18013000e2f7c0208bd5001a002c5cf85070a162f945f384270b1203843aa84a480af01540038bdf0316063c034405580aa2f5c041800717be017c0078f0f000e1ca202ac03b17c6004c0038bdf001a01045ea829b00162e7c11580d900a201ec400873d0b8e1ad40298d4917b9014e01c841d10c500ee009800717be017c006804117aa0a6c0058b9f04560364028800f090a143406882b117ae01ec01d873d10021ad42e38dab016900ee0038bdf00be1214007850d01a20adc5ed818b031e06045e68be717a235743158c588027004c5f3800d00822f5414d80d900162e7c11580a701ae2f6c0038bdf00be143462f4013801a01045ea829b01b2002c5cf822b014e035c5ed800717be017c007847b08fe2f8c5f082b71985001e00f800f002602c4003401380822f542e6800b173e0034115829b01b200ea003c0551ad6015402d801308fa12045f0800717cd004e006804117aa0a6c0058b9f045603642e68012800f014c5f1848700162e7c0078cc3000e102c2cb87e3096d001e006804117aa002c5cf822b056217345eb86f30dfa32c43a186b107da001c09a4055801a01045ea800b0149014e1f1800d00822f5414d800b173e08ac06c800f01f2104423c805317ae020c15880d100b62f3402b87c100a9015e0c5805917b5014e020800d07c603e40298bdb056e015c02c8bcd1b0602045e7818910d101660c6886880af01045ea807b08f2002c5cf8411001a0a6c11580d900ab014464d405380822f540e6807b08f2002c5cf8411001a0a6c11580d900a2007c00780530e7a355466b84f304120c943f8405388f2002c5cf8411001a01045ea829b0456007c007818b179a014c10486fd19621ac409a8007027e13cc6c5405380820c6c5ea4041856a01045f1805d001e143466c404180ba0034007850d01a201042498bdf020e0872020c2a10b8e11d40058b9f08520034321824101b2003c24a848f0c662f9c5f08d090e82332c3898755094a1eb42c38bd103860e3c4af82c517ae09c463c400d801a2f62010cc3b0971004600581fc801b002c5cf800f0a1a00342e3802100a6) (ReplayFast.packedGroup 6 0x1e443c182ef143908a656e8229150108560cb8a6b14e2177c10a423583ea023c1c3881305921f4a0cbc6891142065c113cadb15ae17bc56e4197844e02bc10182351156065c5768b071616090454582430b5a10bc26183cd0479090e1b1836112ee08e44ea42418b5a10bc26183cd06be08f672387ef1e6e1a1468141979156065c2f78aee832f089c11a88ab047a08ec11f8faf032d08fe1b183610bde025c09d823712f108f6057820306be1ec43ba8197085e06da11dc5ef151908e604b823783e60b4418a8255197a0e9211aca6b14de17bc538419f833e0192116c2ef142908a61988a16844f18c4113822915a22b342ee8aca845318c449c822d0c6202bc455823504522b6a11ac3cd046a29bc4bb83631e8a3ee211ac20318b6145c76a875d0bba29b44b983630f6d08ce1b1835f12b505fe0fa881305b605fa116cae915da1774575422b8cce09d2114c5dd15b105b656e816d15fd089e3188002844b07d40c4889d0061088e2b486630c1e153a110c33713a1087e33481f50b79082e544886d066e2c220c3c1f50ad239940c3420384161a24101416f83ea05ba105c20b1119086e0fa81ef095216ec0c541c583ea0712105c1f5038a082a10bc5391c061e5c74242158c5629b2109c32d140508462b485a0841b1484032420b8d222222104c38102f1081e0fa811f09c50816446820391660cc443a41f58d1207d20fec40b183107ee30d8de883eb1f743e685f50fa907660ec831283db048c6e8866709d507ae30c801483bb187c6f441db824613ba0ecc66709dd075e09184f08067026401941cf9f7a391a0e6c1230d15072e3108de8839306d418f41c7809a40f20e2c383200a20420e1c1c3038a2d2c2fc8b04838b17b42f18afe8387248449685e1125d06b60278d508357199433390610bb506a61b1836511d5068657d86af12e101f608a807c83330cb45114197969a2d3c78c8b56832303ac1d240978322025c2fe8afd0c0224aa0c8c1911616259c49841918bfe17f42f98920831f19bc3388b24831b0f3473f418b8cd2062626b84d50061061e34d85a1016a167a0c2c1f30629055e0cd835102ad060e07a84ba83031404459417f873e0e641d2417d8796038a0bdc66f103d01f6293866d0b5a01ac01b85c300f905c60ca899a82d718ac4e94169802e25820acc56f0d36394c0a9c19500c9051e4c081bd0b410516462883d022a21c209fc375128d04ee7b78808827312b43274135899e15e409a4137929213ba09ace031b3a143a099ce8f0a9d046674285051b3a380a08bca8713a20cdc57f410f899e15e45f982d91b3a145474286311ef104363308667041d042e333810783ba3d22082c3610d5503fe3c08a82816b03cc05a40fd832e166a07cc2d711a103de310876a80af05c402b40ef8c421d8a071c6710fb1038626787ea815b02b414140df8afe3d4206ec5f51251036e0258c8e804b00942958415081a101c5e14025804a036c2108419178d036e6128427178100960128c2681b3199c783854b18e9035e0da8f9a81ab05042aa40d39c0e379a063c62318cd02e626187d105f2151a05ac489000900960128c2c816702746178354816315ec29040af8cde19c456b40ad815a148c17440ad9146147445240aba0461682054c51101fe0532053c2ed06c20c2a052c24d013b0acc10e408f901a1a6a041c579099e3792040c0090cc6233a03ec6730f4a1a4c62187850e36136c185407b84b2371a03cc6490d2d01d63ff899b103101ce03988e906be239a039c36906c623d202fc05f0a3501ae3388dfa80cf019c035892480df0ee41fd402b803600ac094406d93a2271c1e689c880d7246403383c7123501a60268d6480cf245c48c4065998a1a6a031c1051ecd017630587250691016e3108c6680b304040ac405781ca011404e405384621722001c0030bce014c2fa85e91691014e2f3805316a101562b5852080a7179c08c4051805600640ff40418c4207d47e2403b8c420b5c327403987aa13ba01bc6570caa377a019c62305290096295841d1791007e2dd905080272dac5b6816a80230dc461f400f8a3a3dea006c3c303c638a2005c2d10749002621e8d7c800f188c1c54005856e38da001cef116063bcc5854001814e2f3400886e9001a2f5400480a7179a002c5cf80050002001c06980bd003e000c3ce8bd3006e0cf40318bd70d62075c49a86cd001e0b6c70e8198800700345ea800b173e001400080b3000e034c5ec80f70532000c5eb8bdf185e0c0c2e38be11b4e184c3fc4011801a2f540538bcd00162e7c0028001000e034c00f801117b20a6414e800317ae2f6c5ef81d7082e259400786e30d6100460068bd50002029c5e6800700222f5c19e80ac802300445ed800d17aa00240538bcd00162e7c002800701a6007c0eb800f179e3324019803717a6091414381fa8023001c07a8be3001a2f5400480a7179a002c5cf8001016602bc069815300c61ac40c88ba6801f38ec0478e0e801b0014000801f05460a7c5ed8bd7001a2f3c0bc8e3a801b029c5e68001000e02e40bd8be30012002c5cf80d31ab631b435b842900d500260058242800b000400380f117b20a6c14e8bd517b60044000800701e22f6414e8bdb05322f5c14d8bd50166029c5e6800b173e000c5ef80050d6220cc4a14005800e388c0058b9f01e2))) (q (q (ReplayFast.packedGroup 6 0x22240578b1b0a6a22ac02e8b0913ae25e412c81e7172609b45c2405d8342080c3db87b10eba177c02a862b15c5015675a85c100b9004609d80090022085409d8009001e00443148055111206dc30f80af04062c6c09a806d15ce13046ef89b50d2d01b60e782031d26082c2d687b10bbe01b202ac5690c563e6408c8538802304ec444800f001206dc30f80af03a237a40088629022e035c02a8a8d12f22c244eb825905da3c2c0f386af0e0e0e4413f40d7899e15e43c6862b1bfe3e0202ac2030f62177c02a85ad00db03fc02ec203098219f435382ed02d5015613d8a88802315a402a85391f31003e4518009027601b410a80d7027e01b402e8009111202bc00781a9041a06a458d80af04062b2c4818ae115f625c426082591bbe00440888df71de9003e31082d71156003c0b08ad3161205ec3af878517da00ec23981e31a0d003e1018365120e23f447f89050982003c33e85ad11e21d6c17786a681af07d402e8009027615a4732862b042e12cc255898280db07d402e8009027601b426785791c9e18b429080d7130501b609d800900ba18a40418889015e2c6c455806d030e0836101816115ce2c240bd8a25098216b43b082ef0d061e820b0c2030f6e1d740b0418784060d8c4bc896d12ea25bc1e685ad098219f44a282ef01c501b609d800900ba18a4057888901062c6c455853507ae080c31081cb0d2e2e640b68fbf079a01b42d68ac9045a0d84260867d1885020e0fa85691cca3c1410686970c9a12cc25587ff19b901760048889027602bc02e8083026a061c10ac5790c5604620e7c5df0481061e10181870f6e1d740bd81618bbe18ac0b0418786be0d9447c417b95a62b9c83f8af682c32b34578907f15c504d66f18afe81070174004813b0ad218ac0418119823204d2041c539030d017609d805d027e020c4448233015e22ac10187b70eba073c350897912da003c4b740838276002409f8161115618840e586970cbe020c2bc878d1ef23e02041c3d7163614d40418b9882c304fc0048889027602bc0b0820d1d7605ec02ac1f51cca15a42678054841b07d473285690cbe015602a8dd682f708cc0bd82030f6e1ec43ae8cd1041a29fc546800f150508360e782591862289450a800f1431073e5678b09001e2b920bdc95b12f20cc44a24161827e2224057820315fe2a1c57d835f0f62334411080091112072c50e8ec512e104fe3148008810705b41e6806d066e29fa040c6790c3101762678579041900de0fa80cd12a23a32004c689111204ec05782031156085411b8add0012091401b85590ad215e457b8b1b15ce324c26086ab034a377c72387770786163c24b84bd16120174350897880bb044461d8e09136900de01b8a2505de091456e8203010230ec4bc805d16362b9c2608683039d020632f8de5047500de0fa8817044d00265858add04062a341af800915ee1aac3db86930eee1d7438480370ab215e458d8ae71926163c3fd8e051d6a069424b890702220f0c0bc84bd1c12021c584897904b20a0201bc0371449017626780830a9e2c2421682591e6d00de1af82030f623344177813f1862050412b8bf30aa2020457384bf06ce2c22004ca8d06be2b7410185690012241c0bd87b1047e1cc46688659030e1a6c1b9834b00ba145c01b405d822a275c7498161057a25e2004ca8d06be28941ba824312f2002402e8b08801315a421e82230aa60024708869a80bb16b412c805c848715a461e820c847f2a341af82030f6e1ec46688a2506be080c177813f1862050412b88c7010212fc58485ad0f0508de11488b0844f3a4411b8217094e260a10bc569042e167a10ac215044d08a62f788aa842b0f5c11484b5042a2b4c585816d15ee127429e84371855085611482151156222405782030bde22dc57a82430f6e01ac723877d0eba044426d8f6503c60c544ea4229916204ec0c385170ad222ac11485ef02da080c2ee8e47160a12fc318823b8a9e3ea45844229842a22ac11f8888842b08a44558261042a09bc11d8b0a84df22241af813b015e080c3db875d0bde2b4c0b68af7101e41fc216878d15cd098645888ab111209842f7813b015e080c56985dd0f6e2c143ae8631030e2c2428b8f971ef610b46ca8ae684c30d7c10a423783ea18ec4c141978ad218ac10b8f98827708dc0cb8fc10275097e6f489c9065a285a11bc197027622cc45585df046e0cb43158a1e84bb399c0fa84ad0c5a06e478285750d32320a124c2030f6e177c3158a1f160216b411e4247865a21d2109c213135d0906101862b12e61a8458042378c3e37a40b541d198760cd401987e703a218a47a441a186c60d8449b419986c223ba09dc6890482065c05788b30006025c2868247034217bc11b8199027508de0fa8237011e25dc1b98a2305de37a430d86af160d06860d089d1065a28720d0c1f5143a023c1778373046e18c40d0424794d617bc537405d85de0172122c36306c225e474989d6848322ac10a88b30bde08ea0dbc2330c4606da11dc3311445085611d8a8a836f37a453341978d1222840cb82150c5606da11ec2ef0cfe1e0a0dbc8a7047a02bc31481b715ba177c56c41b7898609045848b050b5a10bc10181b70f22289417786810f0509062ef88ac847b02bc5748ad70c522bec11e862b15f108f62618aff0b6619ec21782030c12) (ReplayFast.packedGroup 6 0xa76333865b007106860d080d7062900e617a81a1007204620a9c1530d350a6e33384cd099605ba14cc1ab06210a5e343816a851318946f442878512382a142c02d08890a0e6e78d80835719840d542818afe0b620b3c62d050105964b4816702ca303a140c075017606d407f427f85ba09541298edd05660e7a13dc1a3074109ce0ab819b025e0c42137c25f03ee07bc10340e3879a038a130c66705ee053212fc30f062a047c08c42078232081c188425d85e631ac6e2835480a30c3c18880510d5906de17a81b6849f40c422d423b84760a42072c0e50525089e33b822684930c1c7218bc108362f1a123c84506622102122c119029706841884065842e052c2b48064825704ac000424399320952099c6630ad204ca081c103025109062bc8e84847f15bc2d140918742168404885a6847b06f42d1423b9f1e0a4a119c03b016a3cc2116cc81020506a62fa800880e701cc0d4836506e2255a0d8c02f003a07fa09cc1390362236c2f488aa841b131c28a41b18bbe17d445640b1899e02c206ec0dd03620374106891a845337cc4a58eec84273ac434a864e8407135426b84451136154a0d0c1250341071e6ea806c83530dac03941398c5604e20d3cd2f1bb904e609c85ef0bea22c209cc13911b9068608e8030827317ec455410f89260012061c0c318ed03a6268817a81ab06ec069c2db0749030e08081288183187c09c40ab898e02aa057c52d1b0d02ae6f5852d0155020e09180c109d502060dc8e5f01a626da011c6330c6a01b2004c6890011004e0d38089002500264598205001208a41c18fa50465002605788ab0cda08a40048203010203a4041802304261ec466880c305de071c19689cd099218a443685ad04b237b41a6842d01a9030e10181a08107020c057808102be08a40048fcb114e1324087853b1bf23f3408e80c2810308a405788ab0012020443081a8838f0cb449b41a980b6080c50181a1943626644a2862909920bb44058a20815f002411488ab111203a405781a110c219b433b8203128a18647e587b114422854090c7751cc503a6114805b001102be1148205111219b4057885510ea0bbc314822d1f4a39e445740af845208140048629054a222404088ab015e229416b86210cee01d426380bd041e0a4c074803a815f0d9433684c5049102060408083911222ac04180090cee08a475d81a91ce635a430c80af10aa048417786771d76215411d8259038e229a11dc6770c3222ba0e3c4c90ad2231c16c8141085a0d343928dbe824323c450a8a21143609642648569118e0b640a0842d0dca36fa057c6771d76254c0d480af0476071c47f8ac915ca050c7318121085e12fc37241c785de19b410184c5047a050c45785ad04b2071a11ec20311fa241421785ad04b23d1a11dc8f11432285451081738286131409040af8cda080c475896f12da25d44a28143098a30e42d6823d0ed1020e00486770452081475d8e731156097404180af0c32084c123866d0406272c49b89c7139a21b44cc84c51cc616b411e8790815f072c33b8d69010606e409180af02e6133410b41eb80b607aa11bc04f00b907ae33b81ea842b14ec6fc4081845200240408834841b17ac57c41218242398a0e3c7270cb9020633b81230102072c34b80150c3e071c106853b098e13bc4a48215207d08a634488b1045222ca119c875045b0ccc423414781be15a40a34227898e05ea0ecc4ef03b2133426581f903e200c20dec0bf019a06f2111c58100d908863e2813e842f1e3c0ae85750d35082631d863d00d905de1048176838f37e427584f1099a132c1ed81c70092082210ac78f13360572106c123116a14ec3c6848f1e3902be0dc87ed09de11944918f050ffa02f405d80bf015d082e31d817e83eb10d40c141e187660f6a0e3c1c707b507461288d6d049d073e05d89228183048c32940af8cee1a5c7fd81cf015e15940b940378182032c066819b032a00dc0c3846702e9073e27584ef0b3205e40b98469009225040ae41b780560c4a0d8c5f70bbe247203ac62d00e904ee1c1900507463f940d7813a80470dbc1b88936801300240e280228333039c050419783ea204a0c5c1f5031506260fa818881b707d406d40b583ea02d2069c1f501a5023e0fa808e80c707d4031418783ea3a320bdc1f50ddd01d60fa8074800b07d4002416b83ea1f0a0b0c1f5059104fe0fa87fe827707d440c40e183ea038209ac1f505f504660fa84dc822f07d418c411583ea078207fc1f51f35035e0fa84a881a307d477540af83ea06c2048c1f51ae101f60fa82ce80db07d4068403183ea00c202ec1f5186501560fa8c3480471a2410240119d761864011400f8ad2231c178855280131a240088009001e2b7430f825e802304ec0048011042a04ec004800f002218a430f8de9032e2224057820300ba01545738af71612241c4eb84c10b5a0bb408a8e050eb61a9c3418a2480ab2c6c036807d0332080c3db87b10eba177c02a407d8332080c47f8ae513960bb403e406d84062b7c57989cf098219f42d682ed12021e843b084de80bb04ec004800f032e2c6c30f8de9111200440cc80af04062b8477a8f7c802307d40088009001e187c09d8c470fee18b402e878d00ea18ac21c8dff096206d404887b3182634dc0bc405d8276003c004861f0d2e18a40e88de9032e)) (q (ReplayFast.packedGroup 6 0x15e011802f004e0c3c33384e900aa0bd40ca859d074202740b14027804e015c16e8055005e06541298fa503de0276105809c80af0154013802300ae3f2c30640578652008c02b84e90cc6132c62d8fe101b9015e02a805700450346190805384fa0c1c029402780aa0654011802f004e0344075816f051103ae068860d1bd2118c17d800881a306541748288804f008c01780550d16034407584e9032a0a6c013419584ee1f12013cde90d1604940ff81170c4a009c25784a7032d042e08582f881d703ac011868b00aa034408bcde90c4a11b4085cc65013503ae01780550cf216741d283a101ea0aa417283df070e045a068cccd0e4100be02a80230cf200bc1878c6b062a0bd43e28125048a03ac7e580d109ce0ebc00484131aee070a075c023005e0c3c17a8315024a015463587c5048a03441e9828881a300bc4378023061e199c274406f85f21c82029cbaf175900be011802f0d1214ec7e580d103ee07bc6ee8fa518de065465f81bf016e0914037802301a200bc6ee8fa5032a06fc05b829b0d1214ec7e58c6f197e0b74029830d01d610040e940d1805e008c7e580550c1a008c344853b00aa014c08580d083a7009400441c3874a31bc65f402f805e000c4378c5a830309dc3f2402f804621bc01781f703de0b7c0c083df00de09120c0c02310de00bc1ef829b09d103ce0798180805f01540e1804f005d070e437802300aa014c085c125005f34a401740578cf21a2c09284e503a50156011824300aa1a2406e40558046015418a830f05ea31ac1218e930216070c1d28057051d070e33282d50f6a3f84014821280ab008c0e1805504863c0406e41c380aa008c121886f01a3316c06e405583f207c401182430cf201546f4862302d225241ed805d075e070c275830d01a1070e273829880df0ebc0e14055851607e40f88023048619e41cf83a5032a0764345811d061a099c274806f00a9099e011868b074a167433c811d061a0024037824883b307e40f88679037e02dc0a581d900ba0c3433440f38a020b9a029c65309d9008e33c802301e60c9a011c0530c520d0c18e825500460c7402981f703de07cc13382b50589099e1eb83dd0762186c01685bb0c2e0ac413342b5804638cc15a802506860e9418e839f00a614dc0ca83df01aa0adc31b806c856b008c1a18987056a0e942ce8345015a14921a2c2b506860e942ce8c5a80470d0c18e8255063a014c0fb81ef03e60d140118008868b16d41eb83dd076235f4016863504cf099c0948dee8047008c18e86890a720d0c12985d90049008e18e805307be0ad40fd80d512a2008a15ac343056a0e921a1c31d05ba1a24001863100a50d0624484b885ff126c58c8b2b05fe2d1a18ec3050c52014a182c689012d0866428884f0bde21320dbc83b107217bc41e409b84920022029c31d01e6014c04d8ddd016b32f418a409b85a6014e079831d0b5e03cc635831d01e606dc344821901360c14056853900120d0404d831d00a60a9405a839e81370c7407981b70686026a10cc62b04310d0e7a480f880a703cc02943418c9e187c1eb8067067d026e344831d05c202b429c8009066a192c209809b075e39aa04dc41318ca0cfc033846d135a026a19fcc2b08522f1219ac5f90272237a029c1b702c61a2402981a7827221420b1c7b513160e8a079c31d01e6069c66d40f382c60cfc19a831d06823e9416e825301e611540e1c413001103ce0ca80f3037e12ac0e1434186820cfc19a805105ea07fc004801d1cd6104a1a0c31d0c8e37a219fc16304660c720b1c33f074a0e841888ccd02ae1a2429c80ad02c604e441e40ff834618b407f433f863a37741868dcd00a10cf642388b3066621d2119ce6d0465029618782f501490c6e18d8bbe866f012c0e9431b9836107460f41fd83fa0c6a19ac6890a710cc62a283dc86531e7464b839e863b04e418e4327861e0c54332803f02050c961d78412864735bc18a418b8cf209dc179818a822f1a5c08b8624863f34bc72a431d8d12032606488b2805f07fc01781d51fc10b26242818281930b24472406f87720324037431b86362ef2145c28b1bd10c6e5dc840517750c66062821283fb07f420e8411182d07f60fe8c1c862f094c04e839e858b0b14458431388da168c2b48c62860f10742058c0c814b02941cf4303809a013c18a43018852108c5fc42fb8b3e104c2488d6085f318947eb846c85e31efc3b7812506290ba627382af87a60aba173c8d90a3e233216fc4b51c9205be14d84e909d60f4c08e803902dd0b4e6558cdb06290b3e06780bf18de39da165c79d0f6a0c3c74c8314829719942db814a859317c446f42c5915a177445542c384b22612160c48905790afe24c8b1882fb1a342d6817c857b060c71283a485770aac31f42b9805a04a215acc6f1c490ace1ad85b100b10abe01c8310853b0a7418842ad8a7a0532153c53d04c106b66e18123035a0732116c22d0251088e2c18222854307cc31082d305410a8e153821c85430a4414a8c2f11a5088624983ba8073199c01c41c38706088206ec0dd0385042e330810a81fb03cc07e418f8cda063a14fc53f0891090e0c28125102a0b4414f8f2f04850a7e41581f3049a32643b787c9017a0432114c0cd0451090e0f982430f91084e31d819681d706fc07580f30426094a0a5c5b90295) (ReplayFast.packedGroup 6 0x11e01186790a5a05bc296816280431a2401081dd013900c613b83390f8900860108031013a008c02a808f00de37fc077807f062a0c4402f846d008e04641f981bf1aa2024c0cb407f8102012c67781c280df02740478021006201bc188805f00120b040b4406f804600841fc803100de012c67782bd038501be160806e80d319e412a804b061a07bc05a85d704a501560108031013a0b2403f805500d20c4202ac09d00620084164807f00aa37fc0408ccd009602a203fc01700fe0214054ccef08d90206011830f0cce020202ac02100460fe40c1805480df0c3c034c05f03850156018867900120154034816880ab0024010803100be05a201cc0bf0305008601880390cf2005c01480b7018a09dc3e282a500420f7404d4039804600c402a8311061e012c015803880ab0a9c011403980c614f40544031813a008c0ee803100aa023c0698dff007201bc188805f1d9101be01180d31bfe077433c8125023a01bc1fe8ea903e20b3a037c3d303620fcc0378d9b0126008201cc08f00460c54187812500be00e41f982bd00df11ac23686230c3601ba069c3f701a5023e13b808f0f89034e0a580391d0d0156018809d0046131c33c83df02de0ba4765811d00aa034c06d830d0771034e18782f504260c5a02ac3f7034100c604e805503020a7402a8181013a077402a8031067a0c3408e8023098e19e406987bd027a042c174814c8217131c19b866901b6083431183bf0496024c23840d388260ba412440318046131c6358315061e32e43f28009024a199417a826100620ba412483c1086a0af2047c6231ca1015604e81dd00460f7c0b782e91d96047402a808f03de0c5c16d809b0f7a092c09e820c811f0f7c0b782e90046131c187866505ea00e400483c1062e07d41244055813a0f7c0b782e91d9604740928023098e19e40bd83df00aa023a04ec689013a12d406981ab059a07640eb81ed03ee14f40858008810314f46b7801d0a920ff4040850e83af034c0d583df05b6075c011822703de07dc12283f3032d089e0ec80d30356084e16681ec83af027425a81db0356034c16681d903da07bc1ef81f7048a00b401181d7011d07b6187825105ea08720d0c14b1d0e0bdc17a81a083b70f5c04d41d983560f7c06982db042505965d0822f02c9074e0048d91049106fe0df8314838705a400440d38386027429e843701a5070e01181ab03860c540f78317062a07dc1ef81d283af1a646a7820c83a70c441cf805582320bdc6a78054838706ac0e1830d04a9070e08e812507be008c1878227037f07bc18b41ab813a025a06ec2d705c2037204ec6890139068e69c853d0a25017e181805e81bb065403a409d813a18ac06e41919a7220a409e417f864a0f7208bc11702d314f407f407d9aee01f478241638b4e168407a8d77090e12e208bc4c703b502fe06780bf05c901f62b8856d00f9042e20983d901ff01e4215841f084a2f0a073c4890505034e25a83d701cd02d67aa80e9006102060668ca880ab0fdc34c820c809f34bc05a40238046013c18f83148047013c011811f197a32ac069876e806f068c01b404f8d12013c01186790a7606e472f8cbb0a72048c0e6817906061a5c1748e0c809f316c02a810b009e008c04080ff021f155c09182ae82170154181802303da020407fc3dd00120ebc20984631bd1020602a802307ae05a44ce812303da08dc27540558046020401181d7015a039c02a802303ae02b4004852501df121415e40e7801201e619f841b08462f2a033cb0b15a6127457b405580ce015434480230a7214ec03c855705d101e63fa867900f23aec306407982461fb402481b9133a19e430c8df101de319c2b389231c1a01e42d1405580ce008c073812303da015427540e780ce07741eb406780ce19e401181cd0a6e06e472f8cbb1bce35dc07f85a280f31a647f2406780f2008c62d81cd015a37a430f80090c8e019c04ec62b04fd019e19f832900ce08c418d40798046316c0e680ad1bd2187c0048647067e16bc19a806680ab132c0278fcb07b5009e2ce82488047008c01382f105a60b6c0c84027804e18a402a802300f20c0c04e830f062a09541ef805f0232002427382db07a60d04209409d80aa07bc04e80e681d70c0c04283b10489027602a86890046009c03c82db07be07bc1818245075e0f4c0048341082614ec31b817e80f30154013802300f20c3c18a825504a20f7c33382f50012049416682db048a087404e8c65088210ec25c824880f301540f7807901cf0c5c3188026813b16d422a83c080f301540f781f7004e008c16d8079010a31941228441087612e404d407980aa0b6c1668ccd03de07dc3448027004601e41ef829b048a16ec1e08e330b760f041a083f500da13a429d81b304f6168a03cc61b08e1015e1198dcc80ab009c3148304805f19e46dd402780460154013830f062a065417a81251bd2091401783d30c4a16bc0138315004601540ca830f005e139c62d812505ea09141d781ab01b900be02b802704a2008c0178027061e199c2748055032a01e41d2839f03761674004810f049101e633c80790cf20154017802700460c3c33384e9013a0654047838505ca039c08b409d9aee167407a82e5070a0e8202bc023004e0c3c3338de9062a049402a8057013a095416e810a813b19e416589a1073d)))) (q (q (ReplayFast.packedGroup 6 0xbd433381f3000a0ef4010824d058e26241c680cd0575003e0178001801e00140238629000215e4267869b04e6044c7bc819f0a2900ae634805e800300b40008047027218a43448005001201a42f08b53164e2cf458a845716850006023802d001e18a40008d81000a19e4662822d005602ec0fb803f077a00c2000c00f008e04e43148689005a002402983d70ade36040488005198a054c05e80bb01420002016c005027200b40518689001e39cc0398111002500b602381390c521a24004800500d237dc01685e1158100b6337809d005a0f244bf8a73145a2c5c12c809680f3014c0c78045013a01ac2f08b2680d301cc5898b4f14f2243459d8041028610bc3284045957e2d3c53c8a5d0a52263a020c07d169d00b605a85e10efe29ec5a98b3d162a04844c8402382720f5c0048b1b0a6a12d403c400f8d1200b409c8005001e000c150811100e6028c009400f805a008c06b8005001e084429c80050ad219e4776808101521a5a016c6890046035c09c809d0082085401640418046035c002800f042201a429c40238082035c0118e7508a604e4016cb1b0156237a011c04501ae1a240928139005a07cc011882a808b035c3448185027200b2020c6890272036c06b80dd005a07cc19180450082027a06ec13901ae061401640db81ae04e478080db039600b206dc0dd03e620ac06d818481bb035c1444097812e0f143d840db824a008a009c1c10025035e314804681a704e4314809e81a3088c3b340cb898e04da05fc4d3190d00064be897b000102f6479890f11ee24244858911121a20dc34082ef098605f2055c88711160bbc05540b7812a18a4317810c812715a40a78667012502d62e28e290b562d4a055c8871172238446688c50d0216ac26080e2813f027c47240138026227a054c569001e191c2d1400f8ad206f4101800f0a9e0a1444d40a58b32054a009c85b117220f400988d880d337cc2b48068813f237c2ee88e0813b1a443468a7c80d301a416c409786d60d7c47b409380ca231a048c15b0336067434d408f89ce01fc1e04085848214ea040c12f1b2625443fe406d8ad23dfc112404f809e01b44b540599faa020402c406d809e01b2040c0cb04d216c203cc2ff00a630aa038c07900e101fe70a8987047a100203eca7904b2263a034cfdd11ae08a478e4039807205da011c2f5004500e604f80bb02b9008e03481d10072008a03cc36306d229a2038c95906be25aa037cb29058629d2025c04b027a073c0bc406d86d623b202ac0d103f9014e02980551649019e3db8f6d00cd01a612a82a304a1019e5948b1704ca2cd202fc0530bc238a45a94055878e0f2c589405387920f2c58640518936019a027c37106d223ea025c193032100e605e821c804319e40118c9901da02f401040378f2e35141ab403185c60932016c8e3107a233446a888b11be22e40b9885a804f19e42bc81890226110c30781190cd1008e3df876f007e0c52010c28f052a1874107400580420014038804f074900860028315197a0e9400287b9062900160028023004238ac6f38cbb1cbe19e434b807d006e00b40188e93004e0b540b083f30682076a018c6791cbe32ec03e8de7055206e417280f5047d00b600280211976379c15480231cbe09bc06a802d09a201b409e856d07e61452010c005004600840188e6d02cd00c634482390041009e12f81f103f2081a010c195000a008c0b38005004e0c4408f81230042008c344853d001200c41d28e2518b212140d1403182fe03fa013c2f70cce06540028023004e1a24156800900be03bc08b402785ea0bcc17b8195000a008c09181cd01d6043c02f903f0f2e08340ce878d02b900860108005032a059c0114021832a009c018879d000a008c33c80210622047c02581ff066200e40ea805118b6136434e800900a607f419088850be22202028c1170679012e0028311023e046c011867904de03a4023c68900050086013819500620bdc0104031800a008c09181cd201a06b41888303021e0f6c1d882cd05b60bdc14380e102ed009e0ca80050046059c002830f062a046c0ca8dc30043008c3448667001210dc29e82ad0592017c03c40058042008c002802700620e940dd8074804f008c06e80058042008c2988055000a07cc04b400580aa00840118195004e0e7c1d281b30322011c188866705ee0bd4382804b092606c41fe81bb06320012025c02301ae0fdc18b40478042009c0ca805500460c340238e7300a1011e02583a50366064401181ef00c601a418b4027832a009c023831100aa00840118ccd0f3a14c40378157073608640b281b680df0654013806f008f008c010831101aa0b3402a82f701ae011c1cd879d117a08fc1a081fb01cd011e33383a1036601b40c883f30e09009e02a81950042008c1868027008e0e6c028852d0121011e0108d810045009e02a804b032a0084013839b008e01fc15c83dc80ff0084011819500aa009c1cd8047009604a4016830d01aa333403f81fb0626129c09f407f801219e41a080ff03b6088434e4027859a008406a804b004614c41d08d39036601b42b680ab025200b41ee800900fe009c289407f87f2000a02ac0550042008c298809680df0e8407882ab05c90156010802300aa0f7c1878667062a0e940528d3900d301a43824055859a00841ef820b03d9) (q (ReplayFast.packedGroup 6 0x234414988b90042078c04383cd20fe1a5c027845d00e2125c01a80a6802f237c006877f0eea007473888e2801b006444f82d7001210b4462801d11c600ec45c8099006600346cd40098036095c00e88e3000a01a4004883d06de00fa004c0170032227c00488e505ae006c12b801d11c6001403488df1e6e0d8409d80028037006444f8017118a00e446c801d11c61a3400280690fc2006c0f180f911ca237c0f2885105a234cc14788b90096021c1e6802f0a320dbc1b08309119a20f4001805f0061006e00c889f002e001403488df00360b440228361006e000a022c01d11c62314346800500d219cc349887b0e3622e403687e7028900de00c889f002e267c00d4017800a014c0028069006e01c4176801d11c6216c3468019113e19cc3578879002d00fe79b88de806f0074471885b000a01a41b680390d1a19cc00a81450051007e00f8e80806322e400e88d50042093c270402b80a601b2014c71700d9007e1e488b2803b237c31888e10c521774472401b800a00c200cc061000b001401b401790b601c402a83631881004e33b8dbb0a5e002e09c80130016005c33b8019036a06bc1048063046a033c0224019802e016c7398677005203143e388171cc220944168ffb1062389461d83e10936209c40d83c90055005e73984c70cee004c0638051002e01e40838019096a188416b8075011a0a4a00cc4c7002601e4028801b003e006417e8677020e0074263803f009213ba01fc4c7007e3f1c147403f85a2019a00ec669003a006c026803f03a616fa03cc1c50025014600980c71ce6007c2638677038a041c02884b5001605c445481e109de049c110809a8017002c03340518c420b5c0288dcc80cb05841d2405f80ca38b42bb805e80e70d8c737404f82a2013a038c68900050006196833300d2000434481a680cb02c4716857702a201940b5401f8d12007a037c6070ce623540108fda80db0c2c175888680d301b434488708043008447140678026001401840579172253441e404f84560d6a021c689110e06a44404039827200e43448886807304e403380390d1220f201cc6890026001409c8013007222e40188069019100e601c86890272004c02b80c8807304e401c868910b500e6226813900ce02240388001009e1a24009806f00e6239403c88df05ba022422688b3079200e406a876f0f7e010c5fa40398002095401c808b015e2e9420b830118922fda03cc0010272014a039c6890c820042038c13900e20cac344801f10e101c6344885080df0514095406d8352077a034c2dd0181019e0348de700ce1a647824031806209e443840679bce32ec72f806701ea04fa033c48900cd01a6344801280cf1a2400985731e09004e0098f2680cb098c1bf835880c704f408480be807b19cc01e405f826a05440e4405d802a09aa01bc037065d00ee1e68bed03c600ec07c80f7092e095c0438e710e96117202cc1e705da16b41b181410aca01ec3ca872280ab216c12c888a80a726ac42d405181ca08ea027c6a903323e5412a404b80a22d1c15f8b0a808f198461d4041813238240208174808b131c0684041820204b201ec691020900e64ce8200806f000479340319e7220fa017c671031900ae226829e804f03ec74d402591ae3802011c5791e0d008646a842f1171007e002801380020cbc009833b20ad004e0008246802304e406440018d120002001c1391115000609c80010c560322000c689000619e46b480008013237c2f8800880031a2400080131bde046c63581f703de0bcc415827704de19e40a4813d0022018c00f83b9002a15bc28a40118272004c179882b0002403433c80d30d2e237c31280ad0021004e0118001000a004c0f9882b004e199c17a8021077a09346f4828d058e26241c68e2f033605d2009c689000a04e4011802503c6004c004818f008a0274038802a802700bc01281f70026000409181cd1b7a032c81f804b010a00e2017c0250026078c09c8023013a001403888df0cde000409c80f30a76020c0168066804b004c01180010272001418a8dc3022201c4004843700f1004e33c80010d2e008c09c8005002607dc3128025024600bc2b7862d0c5e191c3e28186805f044413681e307ae02b40168539184201bc0208f8701690096188902d05ee024c10b40138002001433c8315061e370c08f811b05ea0ef40328013014a054c07e815907ae002465e8e130049004e34b801302e9009e05b882a804719e430c8046802700f4706824c8003000463581f7005e37bc33c8013004608b40fb81ef05e609dc33c821b02aa009a011c013005e000463581f703de008c62d818b026614da011c01300020bcc4158c6b03ee37bc0618629000200bc63581f703de09dc0368023002700bc0008c6b03ee07bc17982770cf2091434480131d3a1e32009c0011bde0bcc4158c6b02223e5409c8005009e004c09c800105e620ac6358def03ee00dc0f780b304ee0914017818903c6001433c806d028e1a5c0998569011e037c03f84e70c4a0814216843f00620e240e3811518ba015446f895511e628b452f85ab01120f2474040318c5e0972017c0011bde31ac0f781f705e620ac02c802f056619e463e8102805f0bcc13b8679023a017410f402d80a605b2007c66f1a150006000882b05ea003c0168f49012900b600780011056) (ReplayFast.packedGroup 4 0x240028069000e20f41b781450d1a19cc349871b005500260028069000e20f41b78145003a238c3468673001a00243118019113e00140348007107a0dbc0a2801d11c61a3433988df0d261c6c03681e510a20b44148825708c100360f1802880130074004802111c600140348007107a0dbc0a2842d00722314346802d00d61e3458d4007800e00744718039002a0154038885b000a01a41b68009085a231446c868d0ce601cc6e587610eda050400688d50a82003c0d284370171003e002806900720074471800710b60054038805511b2372c00486730d1a10b41b68141001a23542a080730ef610dc2c8400d9c9a15542a98b1b09ae156475b9062800f006444f800d000a0264004842d1b3601040d781a5000e125c01c88d9003a238c34680690ce6003c0388361086e1652007c0070032227c3f08383008e122414b400d8072003447288df04e2006444f8009085a231400e88e3000a01a445c804b00420f3400780170006036413a4017801210b401c88c511b20074471868d000a01a433983611b961edc0a0875d1c9a41fc466400f8b5a057c216868d0ce6095c027807106c2096c01e800f1cfe1e6c0f481e500ee1912006c8df0032227c004842d0072231446c801d000a01a431082d7001a1e1c3c4874f0ec21c6c00b82570fce))) (q (q (ReplayFast.packedGroup 3 0x1e2c3b284590fd2127c47088cd0c7a002c31d8057088e005402e8055096a308a007c01d11c6002401c88d911aa0084003868d000a01a4339836d10b6002c46688df110e1314098849e801b237c0038039003a238c0028069001e00440298017001a14ec6fc8e0102220f0c38c806c801b005c3c6842d0019005e007801d11c600e446c8009000a01a4010806f001a2332008c05b000d003e003800500d20db402d885a801b007447188df0b5a002445c80070032227c00287e1001601d4029801f0176216c46f801d11c6002400380390032227c0028069010e015c0f581b500e201640ba400980223f2c003c01d11c6) (ReplayFast.packedGroup 2 0x1f84007842d05b20a042ac857d0b26069463380650c49003e00c889f0072236400488b9003a238c346800d11ca001403486730f4a1e2c003800b0cee203c3f483c311c2380431d853b00461e340138444801700e446c800d11ca002402588b9003a238c003868d000a01a433988d50042003c3d287b10e9a)) (q (ReplayFast.packedGroup 1 0x1c004800b099200341b6836f06c2216c41e800300263c0c13a853b0049003601c88d9001a00140348673003a238c004868d000e002c0258019113e) (ReplayFast.packedGroup 0 0x344804300020014034801d0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23902 : (runProg 6 (evenMask 217) (s23902,get4 s23902 0) p23902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h46 h52 h54 h64 h76 h91 h94 h100 h110 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23902 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4308,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u114 114),Z5415,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1816 u100 100),Z7069,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u52 Z2686 52)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4807 u12 12) u76 76) u91 91) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1100 u54 54),(R Z5588 u100 100),(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R u7 Z1995 7),(R u57 Z3033 57)⟩,⟨⟨(R u65 Z418 65),(R Z4995 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1291 28),(R Z5698 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2219,Z3519⟩,⟨⟨(R u7 Z713 7),Z5269,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,Z6370,Z1582,Z1582⟩,(R u127 Z2444 127),Z3776⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4584,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R (R Z5450 u91 91) u100 100),Z971,Z971⟩,⟨Z1833,Z7663,Z1833,Z1833⟩,(R u126 Z2813 126)⟩,⟨⟨Z297,(R (R (R Z4838 u12 12) u76 76) u100 100),Z297,Z297⟩,⟨(R u7 Z1143 7),Z5612,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2052,Z3319⟩,⟨⟨Z484,(R Z5136 u100 100),Z484,Z484⟩,⟨(R u28 Z1349 28),Z5766,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2248,Z3589⟩,⟨⟨(R u71 Z749 71),(R Z5319 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6715,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R Z2503 u110 110) u128 128),Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4753 u12 12) u76 76) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z989 52),(R Z5476 u91 91),(R u52 Z989 52),(R u52 Z989 52)⟩,Z1909,Z2878⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1205,Z5645,Z1205,Z1205⟩,(R u57 Z2086 57),Z3384⟩,⟨⟨Z599,Z5206,Z599,Z599⟩,⟨Z1447,Z5835,Z1447,Z1447⟩,Z2310,Z3649⟩,⟨⟨(R Z807 u76 76),Z5348,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1706,Z6856,Z1706,Z1706⟩,(R u52 Z2563 52),(R Z3927 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4787 u12 12) u76 76) u100 100),Z141,Z141⟩,⟨Z1049,(R Z5503 u91 91),Z1049,Z1049⟩,Z1960,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4896 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R (R Z5674 u100 100) u114 114),Z1228,Z1228⟩,(R Z2161 u46 46),Z3449⟩,⟨⟨Z653,Z5239,Z653,Z653⟩,⟨(R u62 Z1507 62),Z5982,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2426 u63 63),Z3713⟩,⟨⟨Z859,Z5379,Z859,Z859⟩,⟨(R (R Z1764 u100 100) u114 114),Z6895,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u52 Z2669 52),(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4330 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R Z5433 u91 91),Z938,Z938⟩,⟨(R u52 Z1821 52),Z7265,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R Z2740 u54 54) u55 55)⟩,⟨⟨Z267,(R (R (R Z4814 u12 12) u76 76) u100 100),Z267,Z267⟩,⟨Z1114,(R Z5594 u100 100),Z1114,Z1114⟩,(R u119 (R u71 Z2013 71) 119),(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128)⟩,⟨⟨(R u65 Z427 65),Z5019,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,(R Z5703 u100 100),Z1305,Z1305⟩,Z2226,Z3534⟩,⟨⟨(R u7 Z720 7),Z5283,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1594 127),Z6414,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2459,Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4700,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z975 28),(R (R Z5458 u91 91) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u52 Z1837 52),Z7803,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u127 (R u119 Z2853 119) 127)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z5618,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2059,Z3326⟩,⟨⟨(R Z488 u76 76),(R Z5178 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1395 28),Z5784,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2256,Z3609⟩,⟨⟨(R Z779 u12 12),(R Z5323 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1663 1),Z6733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2507,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4758 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,(R (R Z5482 u91 91) u114 114),Z1002,Z1002⟩,Z1922,(R u119 Z2908 119)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5654 u100 100),Z1210,Z1210⟩,(R u121 Z2115 121),Z3390⟩,⟨⟨Z628,(R Z5212 u91 91),Z628,Z628⟩,⟨Z1469,(R Z5854 u114 114),Z1469,Z1469⟩,(R Z2320 u46 46),Z3670⟩,⟨⟨(R u1 Z814 1),(R Z5353 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z6865,Z1724,Z1724⟩,(R u52 Z2617 52),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4792 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1072,Z5519,Z1072,Z1072⟩,Z1969,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z364 71),Z4924,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R (R Z5681 u100 100) u114 114),Z1235,Z1235⟩,(R Z2183 u110 110),Z3471⟩,⟨⟨(R Z677 u46 46),Z5244,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1515 62),Z6031,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u127 Z2430 127),Z3737⟩,⟨⟨Z884,Z5387,Z884,Z884⟩,⟨Z1787,Z6919,Z1787,Z1787⟩,(R u52 Z2674 52),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4362 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R Z5440 u91 91),Z943,Z943⟩,⟨Z1825,Z7299,Z1825,Z1825⟩,(R u119 Z2758 119)⟩,⟨⟨Z288,(R (R Z4828 u12 12) u76 76),Z288,Z288⟩,⟨(R Z1124 u94 94),Z5599,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u71 Z2021 71),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z440,Z5052,Z440,Z440⟩,⟨(R (R Z1337 u92 92) u94 94),Z5736,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2239 u123 123),Z3548⟩,⟨⟨(R u71 Z733 71),Z5305,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u28 Z1611 28),Z6474,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R Z2477 u46 46) u64 64),Z3805⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5465 u91 91),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,Z1894,(R u127 (R u119 Z2862 119) 127)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5628,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,Z2072,Z3351⟩,⟨⟨Z509,Z5190,Z509,Z509⟩,⟨(R u28 Z1401 28),Z5798,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2274,Z3615⟩,⟨⟨Z788,(R Z5340 u100 100),Z788,Z788⟩,⟨(R u65 Z1692 65),Z6764,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2516 57),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4766 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5486 u91 91),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z1928,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1219,(R Z5660 u100 100),Z1219,Z1219⟩,(R u121 Z2123 121),Z3427⟩,⟨⟨Z635,(R Z5218 u91 91),Z635,Z635⟩,⟨Z1485,(R Z5860 u114 114),Z1485,Z1485⟩,(R (R Z2344 u110 110) u125 125),Z3689⟩,⟨⟨(R u65 Z843 65),(R (R Z5357 u100 100) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6886,Z1735,Z1735⟩,Z2633,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4797 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1076,(R Z5530 u100 100),Z1076,Z1076⟩,(R Z1975 u110 110),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z4954 u91 91) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),(R Z5688 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2188 u110 110),Z3489⟩,⟨⟨Z689,(R (R Z5252 u100 100) u114 114),Z689,Z689⟩,⟨(R u62 Z1520 62),Z6182,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2434,Z3754⟩,⟨⟨Z895,Z5395,Z895,Z895⟩,⟨Z1791,Z6938,Z1791,Z1791⟩,(R u52 Z2678 52),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R (R Z5445 u91 91) u100 100),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1829,Z7607,Z1829,Z1829⟩,(R u126 Z2800 126)⟩,⟨⟨Z293,(R (R (R Z4832 u12 12) u76 76) u114 114),Z293,Z293⟩,⟨(R u7 Z1132 7),Z5606,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2041,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨(R Z461 u12 12),(R Z5128 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1344 28),Z5750,(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2243,Z3568⟩,⟨⟨(R u71 Z742 71),(R (R Z5315 u91 91) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1630 u64 64),Z6614,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2487,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5469 u91 91),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,Z1902,(R u127 (R u119 Z2866 119) 127)⟩,⟨⟨(R u71 Z319 71),(R (R Z4857 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5635,Z1182,Z1182⟩,(R Z2079 u100 100),Z3357⟩,⟨⟨(R Z518 u12 12),Z5199,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1409 28),Z5821,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2292 u76 76) u100 100),Z3642⟩,⟨⟨Z800,Z5344,Z800,Z800⟩,⟨(R u65 Z1700 65),Z6810,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2548 121),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4777 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5495 u91 91) u114 114),Z1032,Z1032⟩,(R (R Z1948 u46 46) u54 54),(R u57 Z2941 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z4887 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R Z5667 u100 100),Z1224,Z1224⟩,Z2131,Z3443⟩,⟨⟨Z647,Z5233,Z647,Z647⟩,⟨(R (R Z1497 u94 94) u125 125),Z5875,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2401,Z3696⟩,⟨⟨(R u65 Z851 65),Z5371,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),Z6890,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u119 Z2658 119),(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5575 u114 114),Z1082,Z1082⟩,(R u7 Z1984 7),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z387,(R Z4979 u100 100),Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R Z5693 u100 100) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2200,Z3503⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5256 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1576 u63 63),Z6298,(R Z1576 u63 63),(R Z1576 u63 63)⟩,(R u127 Z2439 127),Z3760⟩,⟨⟨Z907,(R Z5405 u114 114),Z907,Z907⟩,⟨Z1808,Z7011,Z1808,Z1808⟩,(R u52 Z2682 52),Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4318 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z916 u114 114),(R (R Z5419 u91 91) u100 100),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1817,Z7074,Z1817,Z1817⟩,(R u52 Z2689 52)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4809 u12 12) u76 76) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u54 54),(R Z5589 u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u71 Z2007 71),(R u57 Z3034 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4996 u100 100) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1299 28),(R Z5699 u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2220,Z3524⟩,⟨⟨(R u7 Z714 7),Z5273,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1583 127),Z6382,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u127 Z2446 127),Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z972 28),(R (R Z5451 u91 91) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u52 Z1834 52),Z7673,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u126 Z2818 126)⟩,⟨⟨Z298,(R (R (R Z4839 u12 12) u76 76) u100 100),Z298,Z298⟩,⟨(R u7 Z1146 7),Z5613,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2053,Z3321⟩,⟨⟨Z485,Z5138,Z485,Z485⟩,⟨Z1352,Z5772,Z1352,Z1352⟩,Z2250,Z3593⟩,⟨⟨(R u71 Z751 71),(R Z5320 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6716,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2504 u110 110) u128 128),Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4754 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5478 u91 91),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,Z1914,(R u52 Z2897 52)⟩,⟨⟨(R u71 Z325 71),(R (R Z4865 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1207,Z5647,Z1207,Z1207⟩,(R u57 Z2089 57),Z3385⟩,⟨⟨Z609,(R Z5209 u91 91),Z609,Z609⟩,⟨Z1455,Z5845,Z1455,Z1455⟩,Z2313,Z3651⟩,⟨⟨(R Z809 u76 76),Z5349,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1712,Z6858,Z1712,Z1712⟩,(R u52 Z2576 52),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4789 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1051,(R Z5504 u91 91),Z1051,Z1051⟩,Z1962,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4899 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1229,(R Z5675 u100 100),Z1229,Z1229⟩,(R Z2162 u46 46),Z3451⟩,⟨⟨Z654,Z5240,Z654,Z654⟩,⟨(R u62 Z1509 62),Z6014,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2427 u63 63),Z3719⟩,⟨⟨Z864,Z5380,Z864,Z864⟩,⟨Z1765,Z6896,Z1765,Z1765⟩,(R u52 Z2670 52),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4338 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R Z5435 u91 91),Z940,Z940⟩,⟨Z1822,Z7267,Z1822,Z1822⟩,(R (R Z2741 u54 54) u55 55)⟩,⟨⟨Z268,(R (R Z4824 u12 12) u76 76),Z268,Z268⟩,⟨Z1115,(R Z5595 u100 100),Z1115,Z1115⟩,(R u71 Z2016 71),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z428 65),Z5034,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,(R Z5705 u100 100),Z1313,Z1313⟩,Z2233,Z3545⟩,⟨⟨(R u7 Z722 7),Z5290,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1595 127),Z6430,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2463,Z3799⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4714,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R Z5460 u91 91),Z976,Z976⟩,⟨(R u52 Z1838 52),Z7808,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u127 (R u119 Z2856 119) 127)⟩,⟨⟨(R u7 Z310 7),(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5621,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,Z2064,Z3331⟩,⟨⟨(R Z489 u76 76),(R Z5180 u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1396 28),Z5786,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2259,Z3610⟩,⟨⟨Z782,(R Z5324 u91 91),Z782,Z782⟩,⟨(R u1 Z1666 1),Z6756,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2509 57),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4759 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,(R Z5483 u91 91),Z1008,Z1008⟩,Z1923,(R u119 Z2914 119)⟩,⟨⟨(R u71 Z330 71),(R (R Z4873 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,(R (R Z5657 u100 100) u114 114),Z1212,Z1212⟩,(R u121 Z2117 121),Z3417⟩,⟨⟨Z629,(R Z5214 u91 91),Z629,Z629⟩,⟨Z1470,(R Z5855 u114 114),Z1470,Z1470⟩,Z2334,Z3671⟩,⟨⟨(R u1 Z817 1),(R Z5354 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,Z6874,Z1726,Z1726⟩,(R u52 Z2622 52),(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4793 u12 12) u76 76) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1073,(R (R Z5526 u100 100) u114 114),Z1073,Z1073⟩,(R Z1971 u110 110),Z2965⟩,⟨⟨(R u71 Z365 71),(R Z4925 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R Z5682 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2185 u110 110),Z3472⟩,⟨⟨(R Z678 u46 46),Z5245,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1516 62),Z6041,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2431,Z3738⟩,⟨⟨Z887,Z5388,Z887,Z887⟩,⟨Z1788,Z6924,Z1788,Z1788⟩,(R u52 Z2675 52),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4462,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z947,(R Z5441 u91 91),Z947,Z947⟩,⟨(R u52 Z1826 52),Z7303,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u119 Z2761 119)⟩,⟨⟨Z289,(R (R Z4829 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1126 u94 94),Z5601,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u119 (R u71 Z2022 71) 119),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z450,Z5066,Z450,Z450⟩,⟨(R Z1339 u94 94),(R Z5741 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2240 u123 123),Z3550⟩,⟨⟨(R u71 Z736 71),Z5308,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u28 Z1612 28),Z6478,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R Z2478 u46 46) u64 64),Z3806⟩⟩,⟨⟨⟨Z35,(R (R Z4733 u12 12) u76 76),Z35,Z35⟩,⟨(R u52 Z980 52),(R Z5466 u91 91),(R u52 Z980 52),(R u52 Z980 52)⟩,Z1897,(R u119 Z2863 119)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z5630,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2076,Z3352⟩,⟨⟨(R Z514 u12 12),(R Z5193 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1403 28),Z5800,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2280,Z3620⟩,⟨⟨Z794,Z5341,Z794,Z794⟩,⟨(R u65 Z1694 65),Z6793,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2518 57),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5490 u91 91),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z1931,(R u57 Z2936 57)⟩,⟨⟨Z334,(R (R Z4880 u12 12) u76 76),Z334,Z334⟩,⟨Z1221,(R Z5661 u100 100),Z1221,Z1221⟩,(R u121 Z2125 121),Z3428⟩,⟨⟨Z641,(R Z5219 u91 91),Z641,Z641⟩,⟨Z1487,Z5864,Z1487,Z1487⟩,(R (R Z2345 u110 110) u125 125),Z3690⟩,⟨⟨(R u65 Z845 65),(R Z5358 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z6887,Z1743,Z1743⟩,(R u119 Z2651 119),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4800 u12 12) u76 76) u91 91),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1077,Z5540,Z1077,Z1077⟩,(R Z1976 u110 110),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z369 71),(R Z4964 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1268 121),(R Z5689 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2189,Z3498⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5253 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1553,Z6198,Z1553,Z1553⟩,(R u127 Z2435 127),Z3756⟩,⟨⟨Z901,Z5399,Z901,Z901⟩,⟨Z1802,Z6942,Z1802,Z1802⟩,(R u52 Z2679 52),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4548,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),(R (R Z5446 u91 91) u100 100),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u52 Z1830 52),Z7608,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u126 Z2806 126)⟩,⟨⟨Z294,(R (R Z4834 u12 12) u76 76),Z294,Z294⟩,⟨(R u7 Z1135 7),Z5608,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2042,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z472,(R (R Z5132 u100 100) u114 114),Z472,Z472⟩,⟨(R u28 Z1346 28),Z5754,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2244,Z3570⟩,⟨⟨(R u71 Z745 71),(R Z5316 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,Z6634,Z1640,Z1640⟩,Z2489,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4748 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u52 Z986 52),(R Z5470 u91 91),(R u52 Z986 52),(R u52 Z986 52)⟩,Z1903,(R u127 (R u119 Z2868 119) 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z4859 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z5636,Z1193,Z1193⟩,(R Z2081 u100 100),Z3359⟩,⟨⟨Z519,Z5200,Z519,Z519⟩,⟨(R u28 Z1412 28),(R Z5826 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R (R Z2293 u76 76) u100 100),Z3644⟩,⟨⟨Z804,Z5345,Z804,Z804⟩,⟨(R u65 Z1701 65),Z6811,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2550 121),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4782 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R (R Z5496 u91 91) u114 114),Z1038,Z1038⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z2945 57)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1225,(R Z5669 u100 100),Z1225,Z1225⟩,Z2145,Z3445⟩,⟨⟨Z649,(R Z5235 u100 100),Z649,Z649⟩,⟨(R (R Z1498 u94 94) u125 125),Z5970,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2402,Z3707⟩,⟨⟨(R u65 Z853 65),Z5374,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6892,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R Z2663 u116 116) u123 123),(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1084,Z5579,Z1084,Z1084⟩,(R u7 Z1986 7),(R u57 Z3020 57)⟩,⟨⟨(R u1 Z389 1),Z4989,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5694 u100 100) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2207,Z3505⟩,⟨⟨Z705,Z5263,Z705,Z705⟩,⟨(R Z1578 u63 63),Z6302,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2440,Z3762⟩,⟨⟨Z911,Z5410,Z911,Z911⟩,⟨(R Z1813 u100 100),Z7055,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u52 Z2683 52),Z4305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4319 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R (R Z5431 u91 91) u100 100),Z924,Z924⟩,⟨Z1819,Z7078,Z1819,Z1819⟩,(R u52 Z2690 52)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u54 54),(R Z5590 u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u71 Z2010 71),(R u52 Z3079 52)⟩,⟨⟨(R u65 Z422 65),(R Z4998 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1300 28),(R Z5700 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2222,Z3530⟩,⟨⟨(R u7 Z716 7),Z5275,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1588 127),Z6386,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2449,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R (R Z5452 u91 91) u100 100),Z973,Z973⟩,⟨(R u52 Z1835 52),Z7798,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R Z2821 u114 114)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z5614,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2055,Z3322⟩,⟨⟨Z486,(R Z5142 u114 114),Z486,Z486⟩,⟨Z1358,(R Z5777 u114 114),Z1358,Z1358⟩,Z2253,Z3594⟩,⟨⟨Z758,(R (R Z5321 u91 91) u114 114),Z758,Z758⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6723,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R Z2505 u128 128),Z3840⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4755 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R Z5479 u91 91),Z997,Z997⟩,Z1920,(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4866 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1208,Z5648,Z1208,Z1208⟩,(R u57 Z2095 57),Z3386⟩,⟨⟨Z620,(R (R Z5210 u91 91) u100 100),Z620,Z620⟩,⟨Z1461,Z5848,Z1461,Z1461⟩,(R Z2316 u46 46),Z3661⟩,⟨⟨(R Z810 u76 76),Z5350,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1720,Z6859,Z1720,Z1720⟩,(R Z2585 u54 54),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4790 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1060,(R Z5506 u91 91),Z1060,Z1060⟩,Z1963,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4901 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1231,(R Z5676 u100 100),Z1231,Z1231⟩,Z2166,Z3458⟩,⟨⟨Z657,(R Z5241 u114 114),Z657,Z657⟩,⟨(R u62 Z1510 62),Z6029,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2428,Z3733⟩,⟨⟨Z879,Z5382,Z879,Z879⟩,⟨Z1770,Z6897,Z1770,Z1770⟩,(R u52 Z2671 52),(R Z4168 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4342 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R (R Z5437 u91 91) u114 114),Z941,Z941⟩,⟨Z1823,Z7273,Z1823,Z1823⟩,(R Z2744 u54 54)⟩,⟨⟨Z285,(R (R (R Z4826 u12 12) u76 76) u100 100),Z285,Z285⟩,⟨Z1118,(R Z5596 u100 100),Z1118,Z1118⟩,(R u71 Z2018 71),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u65 Z430 65),(R Z5045 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5715,Z1322,Z1322⟩,(R Z2236 u123 123),Z3546⟩,⟨⟨(R u7 Z723 7),Z5296,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1600 u91 91),Z6434,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2472,Z3801⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z977 52),(R Z5462 u91 91),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1871,Z7823,Z1871,Z1871⟩,(R u127 (R u119 Z2859 119) 127)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),Z5623,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2070,Z3335⟩,⟨⟨(R Z490 u76 76),(R Z5181 u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1398 28),Z5789,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2269,Z3611⟩,⟨⟨(R Z783 u12 12),(R Z5325 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1672 1),Z6757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2512 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1017 u92 92),(R Z5484 u91 91),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1924,Z2920⟩,⟨⟨(R u71 Z331 71),(R (R Z4874 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1213,(R Z5658 u100 100),Z1213,Z1213⟩,(R u121 Z2119 121),Z3422⟩,⟨⟨Z631,(R Z5215 u91 91),Z631,Z631⟩,⟨Z1472,(R Z5857 u114 114),Z1472,Z1472⟩,Z2336,Z3675⟩,⟨⟨(R u1 Z823 1),(R Z5355 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z6884,Z1729,Z1729⟩,(R u52 Z2623 52),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4795 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1074,(R Z5527 u100 100),Z1074,Z1074⟩,(R Z1972 u110 110),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z366 71),Z4935,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5684 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2186,Z3473⟩,⟨⟨Z679,(R Z5247 u100 100),Z679,Z679⟩,⟨(R u62 Z1518 62),Z6043,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2432,Z3739⟩,⟨⟨Z888,Z5393,Z888,Z888⟩,⟨Z1789,Z6928,Z1789,Z1789⟩,(R u52 Z2676 52),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4506 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R (R Z5443 u91 91) u100 100),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1827,Z7490,Z1827,Z1827⟩,Z2764⟩,⟨⟨Z290,(R (R Z4830 u12 12) u76 76),Z290,Z290⟩,⟨(R Z1128 u94 94),Z5603,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u119 (R u71 Z2023 71) 119),(R u126 Z3204 126)⟩,⟨⟨Z459,Z5122,Z459,Z459⟩,⟨(R (R Z1340 u92 92) u94 94),Z5745,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2241 u123 123),Z3551⟩,⟨⟨(R u71 Z739 71),Z5310,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,Z6586,Z1614,Z1614⟩,(R (R Z2480 u46 46) u64 64),Z3808⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R Z5467 u91 91) u114 114),Z982,Z982⟩,Z1898,(R u119 Z2864 119)⟩,⟨⟨(R u7 Z317 7),(R (R Z4852 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5633,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R Z2077 u100 100),Z3353⟩,⟨⟨(R Z515 u12 12),Z5195,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1405 28),Z5812,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R Z2289 u100 100),Z3633⟩,⟨⟨Z798,Z5342,Z798,Z798⟩,⟨(R u65 Z1695 65),Z6795,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2544 121),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5491 u91 91),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z1937,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4881 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R Z5665 u100 100),Z1222,Z1222⟩,(R u121 Z2126 121),Z3430⟩,⟨⟨Z644,(R Z5220 u91 91),Z644,Z644⟩,⟨(R (R Z1495 u94 94) u125 125),Z5866,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2346 u110 110) u125 125),Z3691⟩,⟨⟨(R u65 Z847 65),(R Z5360 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z6888,Z1756,Z1756⟩,(R u119 Z2652 119),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1078,Z5549,Z1078,Z1078⟩,Z1977,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z370 71),Z4966,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R Z5690 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2196,Z3500⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5254 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1554,Z6238,Z1554,Z1554⟩,(R u127 Z2437 127),Z3757⟩,⟨⟨Z902,Z5400,Z902,Z902⟩,⟨Z1803,Z6951,Z1803,Z1803⟩,(R u52 Z2680 52),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4554,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5448 u91 91) u100 100) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1831,Z7613,Z1831,Z1831⟩,(R u126 Z2807 126)⟩,⟨⟨Z295,(R (R Z4835 u12 12) u76 76),Z295,Z295⟩,⟨(R u7 Z1137 7),Z5609,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2044,Z3317⟩,⟨⟨Z476,(R Z5133 u100 100),Z476,Z476⟩,⟨(R u28 Z1347 28),Z5759,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2245,Z3585⟩,⟨⟨(R u71 Z746 71),(R Z5317 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6674,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2498,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4749 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z987 28),(R Z5471 u91 91),(R u28 Z987 28),(R u28 Z987 28)⟩,Z1905,(R u127 (R u119 Z2869 119) 127)⟩,⟨⟨(R u71 Z321 71),(R (R Z4860 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,(R Z5639 u114 114),Z1197,Z1197⟩,(R Z2082 u100 100),Z3373⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5203,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5830,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R (R Z2294 u76 76) u100 100),Z3645⟩,⟨⟨(R Z805 u76 76),(R Z5346 u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1703 65),Z6813,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2551 121),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R Z5497 u91 91) u114 114),Z1044,Z1044⟩,(R (R Z1950 u46 46) u54 54),(R u57 Z2948 57)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1226,(R Z5670 u100 100),Z1226,Z1226⟩,(R Z2157 u46 46),Z3446⟩,⟨⟨Z651,Z5236,Z651,Z651⟩,⟨(R Z1499 u125 125),Z5974,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2423,Z3710⟩,⟨⟨(R u65 Z854 65),Z5375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6893,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u52 Z2667 52),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1093,Z5582,Z1093,Z1093⟩,(R u7 Z1990 7),(R u57 Z3021 57)⟩,⟨⟨(R u1 Z398 1),(R Z4991 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),(R (R Z5695 u100 100) u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2212,Z3506⟩,⟨⟨(R u7 Z707 7),Z5265,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1579 u63 63),Z6330,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u127 Z2441 127),Z3763⟩,⟨⟨(R Z912 u114 114),Z5412,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1814 u100 100),Z7060,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u52 Z2684 52),Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4322 u91 91) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R Z5432 u91 91),Z935,Z935⟩,⟨Z1820,Z7158,Z1820,Z1820⟩,Z2719⟩,⟨⟨Z247,(R (R (R Z4811 u12 12) u76 76) u91 91),Z247,Z247⟩,⟨Z1103,(R (R Z5592 u100 100) u114 114),Z1103,Z1103⟩,(R u71 Z2012 71),(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R u65 Z424 65),(R Z5000 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1302 28),(R Z5702 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2224,Z3531⟩,⟨⟨(R u7 Z719 7),Z5278,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1589 127),Z6390,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2454,Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4688 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z974 52),(R Z5456 u91 91),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1836,Z7799,Z1836,Z1836⟩,(R u119 Z2852 119)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5615,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2058,Z3323⟩,⟨⟨(R Z487 u76 76),(R Z5151 u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1359,Z5781,Z1359,Z1359⟩,Z2254,Z3596⟩,⟨⟨Z774,(R Z5322 u91 91),Z774,Z774⟩,⟨Z1659,Z6732,Z1659,Z1659⟩,(R (R Z2506 u110 110) u128 128),Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,(R Z5481 u91 91),Z999,Z999⟩,Z1921,(R u119 Z2907 119)⟩,⟨⟨(R u71 Z327 71),(R (R Z4869 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1209,Z5650,Z1209,Z1209⟩,(R u121 Z2112 121),Z3388⟩,⟨⟨Z625,(R Z5211 u91 91),Z625,Z625⟩,⟨Z1464,Z5850,Z1464,Z1464⟩,(R Z2318 u46 46),Z3663⟩,⟨⟨Z811,(R Z5352 u100 100),Z811,Z811⟩,⟨Z1723,Z6864,Z1723,Z1723⟩,Z2613,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4791 u12 12) u76 76),Z164,Z164⟩,⟨Z1070,(R Z5509 u100 100),Z1070,Z1070⟩,Z1966,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z363 71),Z4923,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,(R Z5678 u100 100),Z1232,Z1232⟩,Z2177,Z3469⟩,⟨⟨Z663,Z5243,Z663,Z663⟩,⟨(R u62 Z1513 62),Z6030,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2429,Z3735⟩,⟨⟨Z882,Z5383,Z882,Z882⟩,⟨Z1773,Z6898,Z1773,Z1773⟩,(R u52 Z2672 52),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4360 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R Z5439 u91 91),Z942,Z942⟩,⟨(R u52 Z1824 52),Z7294,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u119 Z2757 119)⟩,⟨⟨Z287,(R (R Z4827 u12 12) u76 76),Z287,Z287⟩,⟨(R Z1123 u94 94),Z5598,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u119 (R u71 Z2019 71) 119),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z431 65),Z5049,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5730,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2238 u123 123),Z3547⟩,⟨⟨(R u7 Z725 7),(R Z5301 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z6438,Z1606,Z1606⟩,(R (R Z2475 u46 46) u64 64),Z3803⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z978 28),(R Z5464 u91 91),(R u28 Z978 28),(R u28 Z978 28)⟩,Z1879,(R u127 (R u119 Z2860 119) 127)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),Z5625,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2071,Z3341⟩,⟨⟨(R Z492 u76 76),Z5185,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1399 28),Z5794,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2271,Z3613⟩,⟨⟨Z787,(R Z5328 u100 100),Z787,Z787⟩,⟨(R u65 Z1689 65),Z6759,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2515 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4765 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5485 u91 91),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z1925,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u71 Z332 71),(R (R Z4876 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,(R Z5659 u100 100),Z1217,Z1217⟩,(R u121 Z2121 121),Z3425⟩,⟨⟨Z632,(R (R Z5216 u91 91) u114 114),Z632,Z632⟩,⟨Z1484,(R Z5858 u114 114),Z1484,Z1484⟩,(R (R Z2342 u110 110) u125 125),Z3677⟩,⟨⟨(R u65 Z840 65),(R Z5356 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,Z6885,Z1732,Z1732⟩,Z2629,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4796 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R Z5529 u100 100),Z1075,Z1075⟩,(R Z1974 u110 110),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z367 71),(R Z4940 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5685 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2187 u110 110),Z3475⟩,⟨⟨Z680,(R Z5249 u100 100),Z680,Z680⟩,⟨(R u62 Z1519 62),Z6178,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u127 Z2433 127),Z3750⟩,⟨⟨Z892,Z5394,Z892,Z892⟩,⟨Z1790,Z6933,Z1790,Z1790⟩,(R u52 Z2677 52),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4508 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R (R Z5444 u91 91) u100 100),Z966,Z966⟩,⟨(R u52 Z1828 52),Z7605,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R Z2770 u125 125)⟩,⟨⟨Z291,(R (R Z4831 u12 12) u76 76),Z291,Z291⟩,⟨Z1129,Z5605,Z1129,Z1129⟩,Z2030,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z460,(R Z5127 u100 100),Z460,Z460⟩,⟨(R u28 Z1342 28),Z5748,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2242,Z3566⟩,⟨⟨(R u71 Z740 71),(R Z5314 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u28 Z1623 28),Z6610,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2485,Z3809⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4741 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z983 52),(R Z5468 u91 91),(R u52 Z983 52),(R u52 Z983 52)⟩,Z1899,(R u127 (R u119 Z2865 119) 127)⟩,⟨⟨(R u71 Z318 71),(R (R Z4856 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5634,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R Z2078 u100 100),Z3355⟩,⟨⟨(R Z517 u12 12),(R Z5196 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1407 28),Z5819,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R (R Z2290 u76 76) u100 100),Z3635⟩,⟨⟨Z799,Z5343,Z799,Z799⟩,⟨(R u65 Z1698 65),Z6807,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2547 121),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4774 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5492 u91 91),Z1023,Z1023⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z2940 57)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R (R Z5666 u100 100) u114 114),Z1223,Z1223⟩,(R u121 Z2128 121),Z3441⟩,⟨⟨Z646,Z5222,Z646,Z646⟩,⟨(R (R Z1496 u94 94) u125 125),Z5869,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2347 u125 125),Z3694⟩,⟨⟨(R u65 Z849 65),(R Z5361 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6889,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2655,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1081,Z5562,Z1081,Z1081⟩,(R u7 Z1981 7),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z386,Z4977,Z386,Z386⟩,⟨(R u121 Z1271 121),(R Z5691 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2198,Z3501⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5255 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1574,Z6294,Z1574,Z1574⟩,Z2438,Z3759⟩,⟨⟨Z904,Z5401,Z904,Z904⟩,⟨Z1805,Z7009,Z1805,Z1805⟩,(R u52 Z2681 52),Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R (R Z5449 u91 91) u100 100),Z970,Z970⟩,⟨(R u52 Z1832 52),Z7623,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u126 Z2812 126)⟩,⟨⟨Z296,(R (R Z4836 u12 12) u76 76),Z296,Z296⟩,⟨(R u7 Z1141 7),Z5610,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2047,Z3318⟩,⟨⟨Z483,(R Z5135 u100 100),Z483,Z483⟩,⟨(R u28 Z1348 28),Z5764,(R u28 Z1348 28),(R u28 Z1348 28)⟩,Z2247,Z3586⟩,⟨⟨(R u71 Z748 71),(R Z5318 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6713,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R Z2501 u110 110) u128 128),Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4752 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5474 u91 91),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,Z1908,(R u119 Z2874 119)⟩,⟨⟨(R u71 Z322 71),(R (R Z4861 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1203,(R Z5641 u114 114),Z1203,Z1203⟩,Z2083,Z3382⟩,⟨⟨(R Z541 u76 76),Z5205,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5833,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,Z2295,Z3647⟩,⟨⟨(R Z806 u76 76),Z5347,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1704 65),Z6814,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2556 u114 114),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4786 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5501 u91 91),Z1046,Z1046⟩,Z1951,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1227,(R Z5673 u100 100),Z1227,Z1227⟩,(R Z2159 u46 46),Z3447⟩,⟨⟨Z652,Z5238,Z652,Z652⟩,⟨(R u62 Z1504 62),Z5978,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2425 u63 63),Z3712⟩,⟨⟨(R u65 Z856 65),(R Z5376 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1763 u114 114),Z6894,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u52 Z2668 52),(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u54 54),(R Z5587 u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R u7 Z1992 7),(R u57 Z3022 57)⟩,⟨⟨(R u65 Z415 65),(R Z4993 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R (R Z5696 u100 100) u114 114),Z1288,Z1288⟩,Z2217,Z3517⟩,⟨⟨(R u7 Z710 7),Z5266,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,Z6366,Z1581,Z1581⟩,(R u127 Z2443 127),Z3775⟩,⟨⟨(R Z913 u114 114),Z5413,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1815 u100 100),Z7064,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u52 Z2685 52),Z4307⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23902 ok23902)
