import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s46136 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 9150404801462079504412) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 8634103147273783115830) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1103500666968145956) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727112241161) (lf 100066832859176) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 9150666036628746534988) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 138004682096720) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 6715371531134182948888) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 112161729380396) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 8486529217773582450784) (lf 5704933395) (lf 5704933395)) (node (lf 974965) (lf 882793493264105504) (lf 974965) (lf 974965))) (node (node (lf 102265051635858) (lf 8634040080386325397528) (lf 102265051635858) (lf 102265051635858)) (node (lf 450585) (lf 117659824472116) (lf 450585) (lf 450585)) (node (lf 15101272279) (lf 1130493675819008012) (lf 15101272279) (lf 15101272279)) (node (lf 2105589) (lf 1071975465952804952) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 9150539909450900865052) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042086981) (lf 112162668904506) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 855777395541000234) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 385035) (lf 3457387) (lf 385035) (lf 385035)) (node (lf 792726454291169416) (lf 1053934678895706152) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 9150593983432754987092) (lf 1679437) (lf 1679437)) (node (lf 9224444022773874507946) (lf 6051198665889813790732) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7822230220957885309060) (lf 8412490000317058220056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237843) (lf 126459138850916) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007251) (lf 7969903257133114802212) (lf 2007251) (lf 2007251))) (node (node (lf 121506572181645) (lf 8855464059666025971736) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638710399003) (lf 9150611980239078457396) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 9150638988642703196188) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 8486529196882861523002) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780391) (lf 1130522265537675312) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854107422429315212) (lf 1117010363385856086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 8781442889593360089100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214797321) (lf 98966247473176) (lf 2214797321) (lf 2214797321)) (node (lf 132503030800529) (lf 819754094268170292) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104419557713788998) (lf 137999045009434) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023543) (lf 8781650071668893925418) (lf 2023543) (lf 2023543))) (node (node (lf 14966595743) (lf 8412471988117571960860) (lf 14966595743) (lf 14966595743)) (node (lf 4094124077) (lf 8412634131997808754742) (lf 4094124077) (lf 4094124077)) (node (lf 12913153249393756454942) (lf 1130496975293464602) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162383))) (node (node (node (lf 10268778629) (lf 3424599) (lf 10268778629) (lf 10268778629)) (node (lf 127005875298467) (lf 8264952085320225423400) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909063) (lf 1008918473160212556) (lf 15503909063) (lf 15503909063)) (node (lf 9076870067985174806694) (lf 107760394567748) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220755) (lf 1035920280117379083) (lf 1220755) (lf 1220755)) (node (lf 11068316684945203691532) (lf 98967589650476) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966972615) (lf 136353804124246) (lf 14966972615) (lf 14966972615)) (node (lf 62129856913489) (lf 909808493958610964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 32437673631771) (lf 8265060162915189489688) (lf 32437673631771) (lf 32437673631771)) (node (lf 16376045732) (lf 112162266251316) (lf 16376045732) (lf 16376045732)) (node (lf 1777753) (lf 1130512367248523272) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 891817186803892286) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521223381137) (lf 6715425576528734748700) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015844192414) (lf 9150548930943806783542) (lf 105015844192414) (lf 105015844192414)) (node (lf 1585320401457315872) (lf 1130511269347491872) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178789)))) (node (node (node (node (lf 548871) (lf 3309873) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 8264979100320919928860) (lf 15235113123) (lf 15235113123)) (node (lf 6644359235) (lf 8634112154473037873206) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 1130496976098770982) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3506533) (lf 112711552868493) (lf 112711552868493)) (node (lf 7046766629) (lf 102265856147496) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233317385855918090) (lf 8412679184486756958292) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355992209000575549514) (lf 138003608305758) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 99516071190661) (lf 8412471985918548705304) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468971) (lf 8486457131592242069548) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 8634112177562782056544) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 909815092638990368) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 1008889885857890328) (lf 18143888236557) (lf 18143888236557)) (node (lf 434217) (lf 1053941275965472820) (lf 434217) (lf 434217)) (node (lf 14564384921) (lf 855760903269236748) (lf 14564384921) (lf 14564384921)) (lf 2007261))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 1116978477548650524) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295802051) (lf 9150539925943575281722) (lf 14295802051) (lf 14295802051)) (node (lf 1099008066820014244) (lf 1130514568553513002) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 81605370723245044590002182) (lf 3285391) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 8486511172588747358248) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9150611997831264501844) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 7010429357724455305228) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282224787) (lf 94568200896536) (lf 12282224787) (lf 12282224787)) (node (lf 7583703087) (lf 125355869110316) (lf 7583703087) (lf 7583703087)) (node (lf 121510599237781) (lf 131956697071716) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056419) (lf 7231979452087373643814) (lf 2056419) (lf 2056419))) (node (node (lf 990878240020267148) (lf 9150620972045170425880) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34638576050203) (lf 126455917625396) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 1130500273425743892) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 136349911810076) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8855473085556978401338) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 138000521297968) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604689) (lf 3506553) (lf 3288604689) (lf 3288604689)) (node (lf 1053944579064430763) (lf 6715425585324827770924) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465223) (lf 9150593984532266614870) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090855) (lf 855760901994168332) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805780629) (lf 8264961083723387158552) (lf 10805780629) (lf 10805780629)) (node (lf 1080961229026328720) (lf 8633895980591412068404) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881991) (lf 138001997799494) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 7969903263730184568880) (lf 7986798679) (lf 7986798679))) (node (node (lf 1564831) (lf 6641602571436743295004) (lf 1564831) (lf 1564831)) (node (lf 499741) (lf 7896161326730020814902) (lf 499741) (lf 499741)) (node (lf 123160269340878) (lf 1130512368456482842) (lf 123160269340878) (lf 123160269340878)) (lf 3293455))) (node (node (node (lf 11342585993) (lf 3440987) (lf 11342585993) (lf 11342585993)) (node (lf 1035927981128999074) (lf 8855247895680004816936) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 14564253893) (lf 9150593979034708475980) (lf 14564253893) (lf 14564253893)) (node (lf 66528037642343) (lf 1130514570432561222) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1728659) (lf 1008908577555300359) (lf 1728659) (lf 1728659)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 1117018059967332442) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662138960) (lf 720660609754202138) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 50031738707987) (lf 7896161310237346398232) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228309043) (lf 8412670159695316156468) (lf 4228309043) (lf 4228309043)) (node (lf 66526963769431) (lf 1130525561388253192) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708437720) (lf 972881979022901310) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 725166411895472272) (lf 8264952078723155656732) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 516157) (lf 1035927976699183158) (lf 516157) (lf 516157)) (node (lf 1153045214564942040) (lf 999887086058979360) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211559)))) (node (node (node (node (lf 548883) (lf 3359035) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 9150422815860589019164) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235326147) (lf 9150639002936354357302) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3457383) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 8265096200508301541416) (lf 57727649128457) (lf 57727649128457)) (node (lf 129206375243971) (lf 9150548947436481200212) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 5460866824533992112136) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525670533) (lf 92369177608216) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702699) (lf 8265105209906579554348) (lf 11879702699) (lf 11879702699)) (node (lf 963886882651390098) (lf 9150639026026098540640) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1007667) (lf 972865487422292000) (lf 1007667) (lf 1007667))) (node (node (lf 10478020867438799962124) (lf 10201284632) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8120606745) (lf 8412724202890844700724) (lf 8120606745) (lf 8120606745)) (node (lf 14564368537) (lf 1130514566540247052) (lf 14564368537) (lf 14564368537)) (lf 17249018081))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 9150593952646429409308) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182403) (lf 1008908577555562554) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 138000118644778) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433759) (lf 3441009) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 8486529186987256873000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 126458065109076) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 666609716033650700) (lf 15906676941) (lf 15906676941))) (node (node (lf 117658348617874) (lf 7896017195049270280216) (lf 117658348617874) (lf 117658348617874)) (node (lf 7583703081) (lf 9150638997438796218412) (lf 7583703081) (lf 7583703081)) (node (lf 9002984002601856041108) (lf 128658296356966) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991349) (lf 792726999885283370) (lf 991349) (lf 991349))) (node (node (lf 4228128799) (lf 128653061865496) (lf 4228128799) (lf 4228128799)) (node (lf 94905178115550791936065562) (lf 131953475846196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832804045) (lf 81372115501076) (lf 14832804045) (lf 14832804045)) (lf 3211529))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 8412490009113151242280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 9150639005135377612858) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941351) (lf 1130512370872401982) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 7896017206044386557996) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 125358687682646) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058031) (lf 7969687075554907602964) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14563942553) (lf 8855256894083166552088) (lf 14563942553) (lf 14563942553)) (node (lf 3959857203) (lf 7822257255745224917044) (lf 3959857203) (lf 3959857203)) (node (lf 16577667287) (lf 1130484879457419272) (lf 16577667287) (lf 16577667287)) (node (lf 16712130775) (lf 1071953475720249392) (lf 16712130775) (lf 16712130775))) (node (node (lf 6509830175) (lf 7822194192156302082076) (lf 6509830175) (lf 6509830175)) (node (lf 1564735) (lf 8634031089679745056822) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 1130525562596212762) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244315))) (node (node (node (lf 221195) (lf 3162463) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 7822239234749645635624) (lf 2751782949) (lf 2751782949)) (node (lf 14497136836) (lf 9150611993433217990732) (lf 14497136836) (lf 14497136836)) (node (lf 62129454227497) (lf 1130534361642156102) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46731190542357) (lf 6198808653873847435288) (lf 46731190542357) (lf 46731190542357)) (node (lf 792728653582860428) (lf 8412553061706957799468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 1117019159478976602) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192107185) (lf 792721500716531744) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957988797898440714) (lf 8486457120597125791768) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819292327) (lf 9150539922645040398388) (lf 12819292327) (lf 12819292327)) (node (lf 53332287332377) (lf 1103463281961631756) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007707) (lf 8781623061066245931070) (lf 1007707) (lf 1007707))) (node (node (lf 1008894837821472912) (lf 9150395794262824747036) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 516129) (lf 12214550582) (lf 516129) (lf 516129)) (node (lf 1153045214430691488) (lf 1130534359092019232) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 8486421093999130017820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 136351656640566) (lf 14161633475) (lf 14161633475)) (node (lf 13134604253569890156580) (lf 1130525563401519142) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 918828892453732493) (lf 3342697) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121824393) (lf 8265105207707556298792) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053955576194228418) (lf 14227816532) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9224444023324234498250) (lf 7969849198544423469064) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7822122132367603810436) (lf 7822194189957278826520) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 1026915279752085548) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623812) (lf 136354475212896) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 111830139851395718072385586) (lf 7969759141945038684196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397517) (lf 8855446045267516456984) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120508441) (lf 123157382692916) (lf 8120508441) (lf 8120508441)) (node (lf 136904298930329) (lf 1130534357749841932) (lf 136904298930329) (lf 136904298930329)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 125354795368476) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369674949) (lf 1116994970223067194) (lf 15369674949) (lf 15369674949)) (node (lf 61029808365639) (lf 1130511270421233712) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 8855473075661373751336) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062970472097464516) (lf 9150666041026793046100) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 8486313005409049673752) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 136350985551916) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775721031) (lf 9150666053121420951658) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 8191210146121038413866) (lf 2040053) (lf 2040053))) (node (node (lf 6375858207) (lf 6346436651858344083484) (lf 6375858207) (lf 6375858207)) (node (lf 1126004372998013082) (lf 8633913996089433210934) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (lf 3178765))) (node (node (node (lf 9740061023700435124228) (lf 3490133) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127004935774371) (lf 94569274638376) (lf 127004935774371) (lf 127004935774371)) (node (lf 14430036163) (lf 136351925076026) (lf 14430036163) (lf 14430036163)) (node (lf 1108016365720846502) (lf 1130525565012131902) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 24741897609229) (lf 8486313016404165951532) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 9150639020528540401750) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913600174) (lf 7969714097152671875092) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 119307280490633) (lf 8633913979596758794264) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187605) (lf 102266661453876) (lf 3557187605) (lf 3557187605)) (node (lf 14967038151) (lf 1130494775062216712) (lf 14967038151) (lf 14967038151)) (node (lf 16577650871) (lf 882809987549134910) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509830169) (lf 8633850931400998748188) (lf 6509830169) (lf 6509830169)) (node (lf 11732412989545260630046) (lf 8265105215404137693238) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 1130494776672829472) (lf 53332690018337) (lf 53332690018337)) (lf 3391773))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 24740957921293) (lf 24740957921293)) (node (lf 26940786663433) (lf 8486322021404397453352) (lf 26940786663433) (lf 26940786663433)) (node (lf 14497136776) (lf 9150621000632472748108) (lf 14497136776) (lf 14497136776)) (node (lf 13282160193960349040680) (lf 1130534361910591562) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 99516071190675) (lf 8855139800492854706200) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 9150422824656682041388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716473473078755344) (lf 15704342618) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507124990128) (lf 855771895499833376) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 102815008776339) (lf 116558433779736) (lf 102815008776339) (lf 102815008776339)) (node (lf 450613) (lf 8486466143189543338036) (lf 450613) (lf 450613)) (node (lf 123709622509781) (lf 720652914045222924) (lf 123709622509781) (lf 123709622509781)) (node (lf 208915397509180) (lf 999906875724660804) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 2885984291) (lf 819740900128636956) (lf 2885984291) (lf 2885984291)) (node (lf 401441) (lf 8855446061760190873654) (lf 401441) (lf 401441)) (node (lf 7181492323) (lf 1130507971080994852) (lf 7181492323) (lf 7181492323)) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 100066027552796) (lf 15235063971) (lf 15235063971)) (node (lf 5570601027) (lf 8855464076158700388406) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 1130525563267301412) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017453136398098442) (lf 3391845) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26940786647049) (lf 837761895707918376) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979607107) (lf 131955086458956) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801067) (lf 118755511042136) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 86321931657349) (lf 7822176175558769311768) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449485359) (lf 7896161321232462676012) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 8855464099248444571744) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 7969876233336327274528) (lf 958563) (lf 958563))) (node (node (lf 102265185853586) (lf 8855401009271242670104) (lf 102265185853586) (lf 102265185853586)) (node (lf 991287) (lf 1008905279020679220) (lf 991287) (lf 991287)) (node (lf 136904298930391) (lf 1130494775330652172) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105581) (lf 1071978764487688286) (lf 2105581) (lf 2105581)))) (node (node (node (lf 106663500726404) (lf 3547567) (lf 106663500726404) (lf 106663500726404)) (node (lf 99517413499043) (lf 9150548916650155622428) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953868503918561476612) (lf 8412670162993851039802) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099008066820260004) (lf 1130507971483648042) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 385055) (lf 3506539) (lf 385055) (lf 385055)) (node (lf 92919873962120) (lf 1080956277062582312) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535388921925) (lf 123159530176596) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177963) (lf 6124985642184786214924) (lf 16175177963) (lf 16175177963))) (node (node (lf 12282175635) (lf 8633850929201975492632) (lf 12282175635) (lf 12282175635)) (node (lf 16040583343) (lf 123156845821996) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 9150639028225121796196) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056439) (lf 972867686445547556) (lf 2056439) (lf 2056439))) (node (node (lf 720662262378037388) (lf 9150611964845915668504) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 33539064422427) (lf 125356405981236) (lf 33539064422427) (lf 33539064422427)) (node (lf 50033349713947) (lf 1130493676355878932) (lf 50033349713947) (lf 50033349713947)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 128653330300956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311429) (lf 9150611983537613340730) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 999895882152001584) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731785) (lf 3424633) (lf 2214731785) (lf 2214731785)) (node (lf 129205167022243) (lf 9150666016837537234984) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062970472097415308) (lf 14362034262) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143666798638) (lf 7305766414088694906892) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 48930482233353) (lf 6863008534118911098904) (lf 48930482233353) (lf 48930482233353)) (node (lf 797232803100295312) (lf 8264961099116549947444) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110882003) (lf 138000118751274) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 1071950177185366058) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302683) (lf 8633832917002489233436) (lf 1302683) (lf 1302683)) (node (lf 4094124061) (lf 8486421108292781178934) (lf 4094124061) (lf 4094124061)) (node (lf 12913153249393488019486) (lf 1130500273828397082) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211535))) (node (node (node (lf 11342520453) (lf 3277145) (lf 11342520453) (lf 11342520453)) (node (lf 127005875364007) (lf 8412526037910170271784) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 1117004865827717196) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 138001863278660) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403094675) (lf 1116991671687872519) (lf 10403094675) (lf 10403094675)) (node (lf 11068316686594672459788) (lf 6863008545114027376684) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040714439) (lf 1053965465221333082) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913457) (lf 909808495569223700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50029725442067) (lf 8412634115505134338072) (lf 50029725442067) (lf 50029725442067)) (node (lf 16376045716) (lf 7896161325630509187124) (lf 16376045716) (lf 16376045716)) (node (lf 53332287348821) (lf 1130514566271811592) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315284696) (lf 7969903271426765963326) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 123705863938201) (lf 6862999529118679597084) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015844126878) (lf 117659958689846) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401457250336) (lf 1130512368859136032) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195173)))) (node (node (node (node (lf 286731) (lf 3424565) (lf 286731) (lf 286731)) (node (lf 1017906985415508131) (lf 8412553052910864777244) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 13356277955) (lf 8855473083357955145782) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 1130500274633703462) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293049477) (lf 3539301) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112224777) (lf 9150503887250951602216) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 8486466160781729382484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355992209000575549482) (lf 1071978764957499486) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 117108257235077) (lf 8633832914803465977880) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243495) (lf 8634031084182186917932) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 8855473106447699329120) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 87967910199328) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 1053925882802683928) (lf 15944730714125) (lf 15944730714125)) (node (lf 434201) (lf 1080962874132348980) (lf 434201) (lf 434201)) (node (lf 15101272277) (lf 1130507969470382092) (lf 15101272277) (lf 15101272277)) (lf 1941725))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 10469720092) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369543875) (lf 116560715481146) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 138000118448170) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 8634085125178692206632) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104516) (lf 125358553464916) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177957) (lf 7231790286609372577804) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429905043) (lf 6715425574329711493144) (lf 14429905043) (lf 14429905043)) (node (lf 3288703017) (lf 8855473077860397006892) (lf 3288703017) (lf 3288703017)) (node (lf 119311307415701) (lf 136354743648356) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056403) (lf 7969849215037097885734) (lf 2056403) (lf 2056403))) (node (node (lf 990879889489035404) (lf 126454038577176) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 32439015923739) (lf 9150639001836842729524) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 1130507970007253012) (lf 15101305045) (lf 15101305045)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 6641602578033813061672) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687883331) (lf 9150620990736868098106) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 1071953476190060592) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436088337) (lf 3187075) (lf 5436088337) (lf 5436088337)) (node (lf 1053944578930204834) (lf 6862999537914772619308) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6376005711) (lf 123159664394326) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090831) (lf 909804097522712588) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876937) (lf 8412535036313332006936) (lf 10268876937) (lf 10268876937)) (node (lf 1080961229026295952) (lf 8855256909476329340980) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14967054551) (lf 138002266234954) (lf 14967054551) (lf 14967054551)) (node (lf 7986798647) (lf 8191327243009885143088) (lf 7986798647) (lf 7986798647))) (node (node (lf 1826975) (lf 6715389547731715719196) (lf 1826975) (lf 1826975)) (node (lf 4094074925) (lf 8265096208204882935862) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926440472734) (lf 1130514567479771162) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326223))) (node (node (node (lf 11342651529) (lf 3473755) (lf 11342651529) (lf 11342651529)) (node (lf 1035927981531660455) (lf 9150395800859894513704) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13356277897) (lf 123158993305676) (lf 13356277897) (lf 13356277897)) (node (lf 62129454243881) (lf 138001997496390) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161240211) (lf 1035953265466703879) (lf 14161240211) (lf 14161240211)) (node (lf 130303739125925) (lf 7527109346167288709164) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 15301640282) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662138928) (lf 792718203792261146) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 85231410240267290920763402) (lf 954846689926742040) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309031) (lf 8486457135990288580660) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348761) (lf 137997836943368) (lf 53332287348761) (lf 53332287348761)) (node (lf 140754200461528) (lf 999903577189777470) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 8264866511433774596240) (lf 8412526031313100505116) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4228358193) (lf 1053942375477100598) (lf 4228358193) (lf 4228358193)) (node (lf 1013431976714764448) (lf 1130525562998865952) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227943)))) (node (node (node (node (lf 548899) (lf 3506491) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 102265050841116) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 128655075131446) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1130514568285077542) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 774704907479523460) (lf 3178857) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046766601) (lf 8412670153098246389800) (lf 7046766601) (lf 7046766601)) (node (lf 129206509461699) (lf 117661971955796) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411962027) (lf 7010429355525432049672) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136348821) (lf 6641602569237720039448) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 9150548925446248644652) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369477) (lf 128657893703776) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 8781650066171335786528) (lf 811091) (lf 811091))) (node (node (lf 10478020865789331144716) (lf 8412724187497681911832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 335897) (lf 8634085131775761973300) (lf 335897) (lf 335897)) (node (lf 136903762026649) (lf 137998105182220) (lf 136903762026649) (lf 136903762026649)) (lf 17248952545))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 125905424130181) (lf 123155772080156) (lf 125905424130181) (lf 125905424130181)) (node (lf 14295867589) (lf 1026922976333479994) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616103) (lf 1071950177655177258) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 3457393) (lf 1695903) (lf 1695903)) (node (lf 90068884532267570048622602) (lf 8855464068462118993960) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 8855491114249139077204) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 7969660049559096819724) (lf 15906676909) (lf 15906676909))) (node (node (lf 117659959230610) (lf 810731501850624024) (lf 117659959230610) (lf 117659959230610)) (node (lf 91882494582086001678942224) (lf 128654404042796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 9150666050922397696102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958565) (lf 7231979454286396899370) (lf 958565) (lf 958565))) (node (node (lf 6375612447) (lf 9150666008041444212760) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 136351522422836) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 137998642053140) (lf 14832803997) (lf 14832803997)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 8633850937998068514856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736550504854511622) (lf 128655343566906) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143297191) (lf 1130514569895690302) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 33538393350187) (lf 810742496966901804) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731147) (lf 8634112172065223917654) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 6051252713483388846100) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14563877001) (lf 9150404799263056248856) (lf 14563877001) (lf 14563877001)) (node (lf 3959873587) (lf 837768492777685044) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 1130488177992351752) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130743) (lf 7305793463174249873470) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214830105) (lf 7895981168451274506268) (lf 2214830105) (lf 2214830105)) (node (lf 4228341815) (lf 8855392018564662329398) (lf 4228341815) (lf 4228341815)) (node (lf 122609909481630) (lf 137999044902938) (lf 122609909481630) (lf 122609909481630)) (lf 3277083))) (node (node (node (lf 352267) (lf 3211615) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 7896026211044618059816) (lf 22542605918217) (lf 22542605918217)) (node (lf 118760544960648) (lf 125358016593996) (lf 118760544960648) (lf 118760544960648)) (node (lf 66527500738601) (lf 138002265931850) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46732801155093) (lf 6346382606463792283672) (lf 46732801155093) (lf 46732801155093)) (node (lf 1062946280693907620) (lf 8486340038001930223660) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716465226540220432) (lf 15435874394) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 141303419363505) (lf 7969786161343779700768) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85232590957989897410068490) (lf 8634031073187070640152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16577454263) (lf 116560312827956) (lf 16577454263) (lf 16577454263)) (node (lf 66526426865689) (lf 666609718919331852) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007675) (lf 999903577860980798) (lf 1007675) (lf 1007675))) (node (node (lf 1008894837687255184) (lf 98966515908636) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 4228259873) (lf 8412724203990356328502) (lf 4228259873) (lf 4228259873)) (node (lf 1859683) (lf 1130494776941264932) (lf 1859683) (lf 1859683)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 9150503880653881835548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15235375299) (lf 918836584605384762) (lf 15235375299) (lf 15235375299)) (node (lf 13134604255219358924836) (lf 137999850209318) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 918828892453707908) (lf 3359083) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121808009) (lf 9150548923247225389096) (lf 97318121808009) (lf 97318121808009)) (node (lf 128656686547147) (lf 8412724220483030745172) (lf 128656686547147) (lf 128656686547147)) (node (lf 9224444023324234498218) (lf 8191210127429340741640) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7822230220957885309074) (lf 7895981166252251250712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226795) (lf 1116987273641672748) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623764) (lf 8634112179761805312100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023669) (lf 792723701350400036) (lf 2023669) (lf 2023669))) (node (node (lf 86322065875085) (lf 9150593950447406153752) (lf 86322065875085) (lf 86322065875085)) (node (lf 11511308763640348606488) (lf 8486529193584326639668) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 16711884953) (lf 1130488178797658132) (lf 16711884953) (lf 16711884953)) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 9150620974244193681436) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295801989) (lf 12482986042) (lf 14295801989) (lf 14295801989)) (node (lf 61029808365607) (lf 1130512369932877872) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1140957193) (lf 3473779) (lf 1140957193) (lf 1140957193)) (node (lf 129204227498147) (lf 9150620980841263448104) (lf 129204227498147) (lf 129204227498147)) (node (lf 990904631520952460) (lf 131955623329876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929895) (lf 7969687071156861091852) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214797333) (lf 8633886957998994522136) (lf 2214797333) (lf 2214797333)) (node (lf 97318390276241) (lf 7527091336166825705524) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641470535) (lf 131957099724906) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007269) (lf 855777394668585002) (lf 2007269) (lf 2007269))) (node (node (lf 10805829787) (lf 6641584557038233780252) (lf 10805829787) (lf 10805829787)) (node (lf 137451504222362) (lf 8855274924974350483510) (lf 137451504222362) (lf 137451504222362)) (node (lf 53332690034775) (lf 1130491477735243802) (lf 53332690034775) (lf 53332690034775)) (lf 3195149))) (node (node (node (lf 9740061028098951421958) (lf 3539285) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 100617059377319) (lf 6715425583125804515368) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503777987) (lf 116561923440716) (lf 15503777987) (lf 15503777987)) (node (lf 1071983720075411622) (lf 138001460822078) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 792721505079361672) (lf 3539325) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 33538393350181) (lf 8633886968994110799916) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198023) (lf 128657222615126) (lf 13893198023) (lf 13893198023)) (node (lf 1080995317645164718) (lf 8191075026037589147668) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 119307817394313) (lf 102264782405656) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094074901) (lf 7896125296833490157620) (lf 4094074901) (lf 4094074901)) (node (lf 16577716439) (lf 1130496974085505032) (lf 16577716439) (lf 16577716439)) (node (lf 1117028512710705334) (lf 7453376422963449479230) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88521357631641) (lf 8855211860285916020764) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015911309487) (lf 8412679167994082541622) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332689952801) (lf 1130496975696117792) (lf 53332689952801) (lf 53332689952801)) (lf 3440925))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128487) (lf 8633895973994342301736) (lf 57727649128487) (lf 57727649128487)) (node (lf 14497120392) (lf 126457528238156) (lf 14497120392) (lf 14497120392)) (node (lf 13282196222757368004648) (lf 138003608223824) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 117108257235091) (lf 9150287705672744402968) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1117024657037197402) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837104) (lf 7969849211738563002400) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 837756402579759250) (lf 8265105198911463276568) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3691421721) (lf 8634040095779488186420) (lf 3691421721) (lf 3691421721)) (node (lf 14564384981) (lf 720652914447876108) (lf 14564384981) (lf 14564384981)) (node (lf 2105595) (lf 8191327254005001420868) (lf 2105595) (lf 2105595))) (node (node (lf 3422855203) (lf 8264961085922410414108) (lf 3422855203) (lf 3422855203)) (node (lf 1441185969645944864) (lf 9150593966940080570422) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7181459491) (lf 1130512369127571492) (lf 7181459491) (lf 7181459491)) (lf 3375405))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 7527109337371195686940) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 9150611981338590085174) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 137999715991588) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293082253) (lf 3424613) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727649128485) (lf 8486340035802906968104) (lf 57727649128485) (lf 57727649128485)) (node (lf 99739700883462732043010058) (lf 136353133035596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1130534362850115672) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516339658901) (lf 7895963151853741735960) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 9150612004428334268512) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 8191237162221244547104) (lf 958547) (lf 958547))) (node (node (lf 1286173) (lf 9150548914451132366872) (lf 1286173) (lf 1286173)) (node (lf 8120623145) (lf 1026919677798596660) (lf 8120623145) (lf 8120623145)) (node (lf 123709622509721) (lf 1130496974353940492) (lf 123709622509721) (lf 123709622509721)) (lf 2105565))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 1035913683048022044) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940561512599404548) (lf 8486457139288823463994) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099004218327990436) (lf 1130511270018580522) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 647199) (lf 3162479) (lf 647199) (lf 647199)) (node (lf 96768366002312) (lf 11275026472) (lf 96768366002312) (lf 96768366002312)) (node (lf 44535388921869) (lf 8486529211176512684116) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726117) (lf 6272559594774731063308) (lf 15906726117) (lf 15906726117))) (node (node (lf 12282224793) (lf 8855211858086892765208) (lf 12282224793) (lf 12282224793)) (node (lf 8781505959783715651750) (lf 8486529189186280128556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 128658162139236) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 8781623046772594769956) (lf 2023651) (lf 2023651))) (node (node (lf 990879889489084564) (lf 125354526933016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638576115755) (lf 8855473082258443518004) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844703002698) (lf 1130494775867523092) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3490125) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 9150666010240467468316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 125356808634426) (lf 125908377182341) (lf 125908377182341)) (node (lf 65427854647335) (lf 1130525564072607792) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288473609) (lf 3449251) (lf 3288473609) (lf 3288473609)) (node (lf 837765199746654370) (lf 131952670539816) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695823) (lf 8412724221582542372950) (lf 1695823) (lf 1695823)) (node (lf 13503521126143398363182) (lf 7969849200743446724620) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5972959257) (lf 7822239225953552613400) (lf 5972959257) (lf 5972959257)) (node (lf 1080961229026328744) (lf 8412535051706494795828) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441748167) (lf 138000521404464) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 7969849220534656024624) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095707) (lf 8855193845887406506012) (lf 12819095707) (lf 12819095707)) (node (lf 499765) (lf 9150503894947532996662) (lf 499765) (lf 499765)) (node (lf 12913148743045081579550) (lf 1130507970409906202) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244303))) (node (node (node (lf 92919001391241) (lf 3359067) (lf 92919001391241) (lf 92919001391241)) (node (lf 819750800968704162) (lf 8486313014205142695976) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 127008023109831) (lf 13690945612) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 1130525565414785092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 1116991671687872523) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292645) (lf 8412535047308448284716) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1117015860944044122) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 999880487445594132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738724379) (lf 9150503878454858579992) (lf 50031738724379) (lf 50031738724379)) (node (lf 134152566636692) (lf 954862083089530932) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526426882133) (lf 137997836746760) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200477940) (lf 8191264200311683235902) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 123705863938193) (lf 7822230220953321111580) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015575691422) (lf 1008906378532306998) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401054597152) (lf 1130514567882424352) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309861)))) (node (node (node (node (lf 548875) (lf 3522869) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 8633913981795782049820) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 126456051843126) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 1130507971215212582) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479093893) (lf 3359079) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670217) (lf 112161460944936) (lf 3288670217) (lf 3288670217)) (node (lf 113813212455107) (lf 8634040113371674230868) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355992209000575352874) (lf 1130534363252768862) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 117110136316053) (lf 8855193843688383250456) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 9150539918246993887276) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 9150621011627589025888) (lf 14430134467) (lf 14430134467)) (node (lf 1007715) (lf 1071944679627030560) (lf 1007715) (lf 1007715))) (node (node (lf 18143888187405) (lf 1080947480969560088) (lf 18143888187405) (lf 18143888187405)) (node (lf 991285) (lf 1116991671688183860) (lf 991285) (lf 991285)) (node (lf 123709622493337) (lf 1130511268005314572) (lf 123709622493337) (lf 123709622493337)) (lf 1153058959936815324))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 8412724189696705167388) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289283) (lf 9150548933142830039098) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616163) (lf 1130522265135022122) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1433745) (lf 3342703) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 9150593959243499175976) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 8634112170965712289876) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177933) (lf 7305577262904345001996) (lf 16175177933) (lf 16175177933))) (node (node (lf 14429905055) (lf 7527082313574408159256) (lf 14429905055) (lf 14429905055)) (node (lf 62125695672361) (lf 9150620983040286703660) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406084) (lf 8855491124144743727206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859795) (lf 855775195645329446) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 8855491081263790243864) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 128654940913716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305037) (lf 1130511268542185492) (lf 15101305037) (lf 15101305037)) (lf 3383707))) (node (node (node (lf 73735) (lf 3293521) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 6715389554328785485864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664488512300269574) (lf 126456320278586) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 127008828350631) (lf 1130534360165761072) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (node (lf 1053944579064422562) (lf 7527082324569524437036) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449747535) (lf 8486529212276024311894) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090799) (lf 972854492306014220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14563877013) (lf 8486322012608304431128) (lf 14563877013) (lf 14563877013)) (node (lf 1080961228892078224) (lf 9150404814656219037748) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804250415303) (lf 138003608412254) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 972874283515314224) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966841503) (lf 6862963500321660567580) (lf 14966841503) (lf 14966841503)) (node (lf 4094074909) (lf 8412670160794827784246) (lf 4094074909) (lf 4094074909)) (node (lf 123160269340830) (lf 137999044706330) (lf 123160269340830) (lf 123160269340830)) (lf 3162395))) (node (node (node (lf 756688309946753156) (lf 3490139) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1035927981531652258) (lf 98967321215016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564253833) (lf 8486529206778466173004) (lf 14564253833) (lf 14564253833)) (node (lf 66527500754985) (lf 1130525565549002822) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1220629) (lf 15435874315) (lf 1220629) (lf 1220629)) (node (lf 97318390243469) (lf 7822257251347178405932) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 1053968763756265562) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792661942320) (lf 8191210137324945391642) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 85232590831888008332066826) (lf 8265096191712208519192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307680295) (lf 8634031088580233429044) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882073) (lf 1130534357481406472) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 104460584615998) (lf 2056315) (lf 2056315))) (node (node (lf 1008894837821505688) (lf 8486313007608072929308) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228358177) (lf 1080963973643976758) (lf 4228358177) (lf 4228358177)) (node (lf 1153045214564941984) (lf 87969185464352) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260711)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 8265060165114212745244) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161600707) (lf 9150666024534118629430) (lf 14161600707) (lf 14161600707)) (node (lf 13134604255219359170628) (lf 137999850012710) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 918820095555379332) (lf 3228009) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121824421) (lf 9150539916047970631720) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053955576194228418) (lf 1035944469373599828) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407411765419) (lf 7010483398720960593928) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117110136283269) (lf 6715389545532692463640) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819243183) (lf 117659287601196) (lf 12819243183) (lf 12819243183)) (node (lf 46734814781461) (lf 9150666047623862812768) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 1071944679627227168) (lf 811059) (lf 811059))) (node (node (lf 10478020867438799912972) (lf 8486511163792654336024) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 991273) (lf 8855446060660679245876) (lf 991273) (lf 991273)) (node (lf 16711950553) (lf 1130525561656688652) (lf 16711950553) (lf 16711950553)) (lf 141303889133792))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 8486529180390187106332) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369609413) (lf 1053944574500356154) (lf 15369609413) (lf 15369609413)) (node (lf 65427989127239) (lf 1130534359763107882) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 90068884532267569981440010) (lf 9150611973642008690728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 9150639019429028773972) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 8191020978444014092300) (lf 15906480301) (lf 15906480301))) (node (node (lf 117659959279768) (lf 8264952076524132401176) (lf 117659959279768) (lf 117659959279768)) (node (lf 97318524526761) (lf 9150666019036560490540) (lf 97318524526761) (lf 97318524526761)) (node (lf 9003002018649834291348) (lf 131956831289446) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958549) (lf 7305766430581369323562) (lf 958549) (lf 958549))) (node (node (lf 4228112411) (lf 131951596797976) (lf 4228112411) (lf 4228112411)) (node (lf 137451705688234) (lf 7527109351664846848054) (lf 137451705688234) (lf 137451705688234)) (node (lf 14832738461) (lf 999880489391865876) (lf 14832738461) (lf 14832738461)) (lf 3293449))) (node (node (node (lf 79790579942186610048679940) (lf 3424597) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 8855211866882985787432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 9150666026733141884986) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 138001460625470) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715081) (lf 3441021) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 8264952087519248678956) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 9150621006130030886998) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796814) (lf 7010483405318030360596) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520954912905) (lf 100065759117336) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 8412553066105004310580) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 1130491476527284232) (lf 14967038163) (lf 14967038163)) (node (lf 16577781975) (lf 7969876249829001691198) (lf 16577781975) (lf 16577781975))) (node (node (lf 53328528777241) (lf 8412490002516081475612) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341807) (lf 9150539923744552026166) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 1130534358689366042) (lf 1843297) (lf 1843297)) (lf 3326235))) (node (node (node (lf 614411) (lf 3277151) (lf 614411) (lf 614411)) (node (lf 57727112241189) (lf 8264961092519480180776) (lf 57727112241189) (lf 57727112241189)) (node (lf 13289160840) (lf 8634112166567665778764) (lf 13289160840) (lf 13289160840)) (node (lf 66528037642281) (lf 1130525565817438282) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801187861) (lf 8412417942723020161048) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062946280693907596) (lf 8633913990591875072044) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298487312) (lf 1080992560946430042) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140753663541484) (lf 792721502327144480) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 102815008792731) (lf 8855392002071987912728) (lf 102815008792731) (lf 102815008792731)) (node (lf 16577388711) (lf 8265105214304626065460) (lf 16577388711) (lf 16577388711)) (node (lf 66526963769369) (lf 1130484879725854732) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056427) (lf 8781650082664010203198) (lf 2056427) (lf 2056427))) (node (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 499761) (lf 8486511180285328752694) (lf 499761) (lf 499761)) (node (lf 6913040483) (lf 1130496975964553252) (lf 6913040483) (lf 6913040483)) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 8412670146501176623132) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 8633995063081749282874) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 1130534359494672422) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 3391851) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 117659019165736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128656552321218) (lf 8486511196778003169364) (lf 128656552321218) (lf 128656552321218)) (node (lf 9224444023324234301610) (lf 5682263784414951669772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230218758660702340) (lf 774702704831594520) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 11543461932) (lf 16040452267) (lf 16040452267)) (node (lf 12544308434414017740820) (lf 8855473108646722584676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056437) (lf 7305766427282834440228) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230805) (lf 123155503644696) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 8634103146174271488052) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843240088) (lf 720657312494387220) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 126454307012636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369543813) (lf 9150593969139103825978) (lf 15369543813) (lf 15369543813)) (node (lf 56631493189671) (lf 1130514568956166192) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 129205167038635) (lf 126455112319016) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062962225558880396) (lf 136353669906516) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856897071) (lf 7969714092754625363980) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1677893641) (lf 8855247886883911794712) (lf 1677893641) (lf 1677893641)) (node (lf 132503030833321) (lf 7822239241346715402292) (lf 132503030833321) (lf 132503030833321)) (node (lf 65427317907527) (lf 136355146301546) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007253) (lf 8781505956480817807402) (lf 2007253) (lf 2007253))) (node (node (lf 1319071) (lf 6715371533333206204444) (lf 1319071) (lf 1319071)) (node (lf 499771) (lf 9150422830154240180278) (lf 499771) (lf 499771)) (node (lf 53332690001951) (lf 1130493676758532122) (lf 53332690001951) (lf 53332690001951)) (lf 3244301))) (node (node (node (lf 9731907717) (lf 3359063) (lf 9731907717) (lf 9731907717)) (node (lf 127005338443943) (lf 7822230227550390878248) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430101703) (lf 9150548943038434689100) (lf 14430101703) (lf 14430101703)) (node (lf 1108012517094375590) (lf 1130534361105285182) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 11068316686594672508964) (lf 8855247897879028072492) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966972619) (lf 9150666042126304673878) (lf 14966972619) (lf 14966972619)) (node (lf 1076488969238724782) (lf 720657311219318804) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 972865490711117960) (lf 7822338305145354944536) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3557072917) (lf 8633995059783214399540) (lf 3557072917) (lf 3557072917)) (node (lf 16577650887) (lf 1130500272620437512) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 7969885257028256448574) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954589) (lf 9150359765465805717532) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309471) (lf 8634040096878999814198) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 1130500274231050272) (lf 53332287299617) (lf 53332287299617)) (lf 3490077))) (node (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 8855256902879259574312) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 9150639015030982262860) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044840) (lf 8255242320) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 99516339626131) (lf 85772107743256) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 8265060173910305767468) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 16107044954) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541424) (lf 8191210140623480274976) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 86871888846994) (lf 8412679151501408124952) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120623157) (lf 8855401024664405458996) (lf 8120623157) (lf 8120623157)) (node (lf 136903762043093) (lf 1130491476795719692) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056429) (lf 1071964470836527172) (lf 2056429) (lf 2056429))) (node (node (lf 2886000675) (lf 8412535038512355262492) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1130514568150859812) (lf 15504023779) (lf 15504023779)) (lf 3440941))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 837755298638151708) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 125356540198966) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 1130534359360454692) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 3457381) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751766537) (lf 8633913988392851816488) (lf 2751766537) (lf 2751766537)) (node (lf 99740291179273090748661770) (lf 8265105231896812109908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 122054045925470) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 117108525703317) (lf 8264898033328603856920) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 8412670155297269645356) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 125359358771296) (lf 14430150867) (lf 14430150867)) (node (lf 1007735) (lf 891800694129475616) (lf 1007735) (lf 1007735))) (node (node (lf 18143888236565) (lf 117657945423896) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120623129) (lf 1035926877187555380) (lf 8120623129) (lf 8120623129)) (node (lf 16711885015) (lf 1130500272888872972) (lf 16711885015) (lf 16711885015)) (lf 2007277))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 1053928081825939484) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758931139) (lf 8634031091878768312378) (lf 13758931139) (lf 13758931139)) (node (lf 9003074083391570215076) (lf 1130512369530224682) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647215) (lf 3244399) (lf 647215) (lf 647215)) (node (lf 96768365985928) (lf 8412724196293774934056) (lf 96768365985928) (lf 96768365985928)) (node (lf 42336231399437) (lf 8634103163766457532500) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726093) (lf 6493920523659648335884) (lf 15906726093) (lf 15906726093))) (node (node (lf 14429905049) (lf 9150359763266782461976) (lf 14429905049) (lf 14429905049)) (node (lf 1450033) (lf 9150611975841031946284) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 9150666049822886068324) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 8781442903887011250214) (lf 2023635) (lf 2023635))) (node (node (lf 990879889489084556) (lf 8634112137980363456536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34638576115739) (lf 9150620987438333214772) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844703002650) (lf 1130496974890811412) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855876) (lf 131951865233436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172895966150788) (lf 8634112156672061128762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 96765278486576) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957257) (lf 3473785) (lf 5435957257) (lf 5435957257)) (node (lf 1053937981860438178) (lf 136350717116456) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465227) (lf 8855446079352376918102) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 8191210129628363997196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5972893705) (lf 7896026202248525037592) (lf 5972893705) (lf 5972893705)) (node (lf 8855234388183685070992) (lf 8486322028001467220020) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384979) (lf 138001460928574) (lf 14564384979) (lf 14564384979)) (node (lf 8121147447) (lf 855780693203468336) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579355) (lf 9150341751067296202780) (lf 14966579355) (lf 14966579355)) (node (lf 499757) (lf 112162400469046) (lf 499757) (lf 499757)) (node (lf 123710025162959) (lf 1130511268944838682) (lf 123710025162959) (lf 123710025162959)) (lf 3260687))) (node (node (node (lf 10268844169) (lf 3391835) (lf 10268844169) (lf 10268844169)) (node (lf 1035923583082487970) (lf 8633886966795087544360) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1035945575865442498) (lf 8486511192379956658252) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 57731273498665) (lf 1130534361507938372) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1269907) (lf 12214255623) (lf 1269907) (lf 1269907)) (node (lf 97318390292621) (lf 8855256905078282829868) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770998051014) (lf 15033172058) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129454063665) (lf 7969714100451206758426) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738740763) (lf 112160387203096) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 8265096207105371308084) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 1130522262853320712) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284696) (lf 909831585313407038) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 123705863905425) (lf 810733700873879580) (lf 123705863905425) (lf 123705863905425)) (node (lf 860289795624386718) (lf 1026920777310224438) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179297) (lf 137999447359520) (lf 123710025179297) (lf 123710025179297)) (lf 3162407)))) (node (node (node (node (lf 286739) (lf 3227961) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 8855274910680699322396) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 8855491097756464660534) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 1130511269750145062) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552835717) (lf 3424615) (lf 112711552835717) (lf 112711552835717)) (node (lf 7046832169) (lf 7896161319033439420456) (lf 7046832169) (lf 7046832169)) (node (lf 129206509478091) (lf 8855401042256591503444) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355992207350703931434) (lf 138004682096744) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 99516339626117) (lf 9150341748868272947224) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449600047) (lf 116559775957036) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 126458870415456) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 8191327234213792120864) (lf 1007699) (lf 1007699))) (node (node (lf 10478020867438799962132) (lf 1116976278525394968) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8120606761) (lf 12080332852) (lf 8120606761) (lf 8120606761)) (node (lf 16711885013) (lf 1130512367516958732) (lf 16711885013) (lf 16711885013)) (lf 17249018097))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 8486511165991677591580) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311491) (lf 117660227125306) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273482311) (lf 1130525563669954602) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1695889) (lf 3408241) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 123156577386536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 9150621005030519259220) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177901) (lf 7453151215494289850380) (lf 16175177901) (lf 16175177901))) (node (node (lf 100066162573458) (lf 7822230218754297856024) (lf 100066162573458) (lf 100066162573458)) (node (lf 7583703085) (lf 8855491092258906521644) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406036) (lf 9150639029324633423974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1126035163149254866) (lf 972868785957175334) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 2214846491) (lf 9150638986443679940632) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124558541550665754) (lf 9150666023434607001652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304989) (lf 1130514567077117972) (lf 15101304989) (lf 15101304989)) (lf 3178761))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 6862963506918730334248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 8855491099955487916090) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 1130511271360757822) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 7822230229749414133804) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 9150611998930776129622) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 1071933684510949388) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805780617) (lf 8633895965198249279512) (lf 10805780617) (lf 10805780617)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 14564384967) (lf 1130480481410842632) (lf 14564384967) (lf 14564384967)) (node (lf 16712130791) (lf 8781650074967428808752) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 7527046286976412385308) (lf 1318945) (lf 1318945)) (node (lf 4094009373) (lf 8486457137089800208438) (lf 4094009373) (lf 4094009373)) (node (lf 123160269275294) (lf 1130522264061280282) (lf 123160269275294) (lf 123160269275294)) (lf 3195163))) (node (node (node (lf 106507) (lf 3539291) (lf 106507) (lf 106507)) (node (lf 1384489) (lf 6863008542915004121128) (lf 1384489) (lf 1384489)) (node (lf 14564237449) (lf 8855464088253328293964) (lf 14564237449) (lf 14564237449)) (node (lf 66528037642341) (lf 138001997692998) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 29139004497941) (lf 1080992560946429959) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304007577765) (lf 837764094731173932) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078771788) (lf 1080990361923141722) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1657386792259289136) (lf 7010528447911373914144) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 85232590957989897477251082) (lf 8412670144302153367576) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 65425170161703) (lf 8855392017465150701620) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 666609718516678668) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007723) (lf 972881980096708670) (lf 1007723) (lf 1007723))) (node (node (lf 1008894837821505680) (lf 8633886960198017777692) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 516145) (lf 1116992771199811638) (lf 516145) (lf 516145)) (node (lf 1153045214564909216) (lf 137999447556128) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 8412634117704157593628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235342531) (lf 131953610063926) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219359170596) (lf 1130522264866586662) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 918828891648401540) (lf 3309929) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (node (lf 113263389532354) (lf 1117009263874228308) (lf 113263389532354) (lf 113263389532354)) (node (lf 129207851638955) (lf 8191147077034557440008) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6641530511650192507012) (lf 6862963498122637312024) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 1008900880974168108) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 131956428636256) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 7010510435711887654948) (lf 679987) (lf 679987))) (node (node (lf 88521223397525) (lf 8634085116382599184408) (lf 88521223397525) (lf 88521223397525)) (node (lf 991257) (lf 9150593965840568942644) (lf 991257) (lf 991257)) (node (lf 15101272217) (lf 76974069186572) (lf 15101272217) (lf 15101272217)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 9150611967044938924060) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931077) (lf 1080966172667232314) (lf 13758931077) (lf 13758931077)) (node (lf 57731273252903) (lf 1130507971886301232) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 113261375897744) (lf 3359091) (lf 113261375897744) (lf 113261375897744)) (node (lf 102816082665643) (lf 125355600674856) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 128657088397396) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 666609717644263436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117659959279762) (lf 8412526029114077249560) (lf 117659959279762) (lf 117659959279762)) (node (lf 132503030849709) (lf 131952938975276) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 136354877866086) (lf 1761367) (lf 1761367)) (node (lf 958517) (lf 7969849217236121141290) (lf 958517) (lf 958517))) (node (node (lf 6375596059) (lf 136349643374616) (lf 6375596059) (lf 6375596059)) (node (lf 137451705688218) (lf 837769592289312822) (lf 137451705688218) (lf 137451705688218)) (node (lf 1008927826794610844) (lf 1130525562193559572) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3326217))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100616656707747) (lf 9150359772062875484200) (lf 100616656707747) (lf 100616656707747)) (node (lf 13893165251) (lf 131953878499386) (lf 13893165251) (lf 13893165251)) (node (lf 1108016365720846534) (lf 1130522266477199422) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879456905) (lf 3473789) (lf 11879456905) (lf 11879456905)) (node (lf 33538124898341) (lf 8412526040109193527340) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731143) (lf 126458199326806) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796782) (lf 720657309608706068) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 119307817394325) (lf 837753099614896152) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187621) (lf 8633913994989921583156) (lf 3557187621) (lf 3557187621)) (node (lf 14430134471) (lf 1130493675550572552) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 8191237178713918963774) (lf 16577781943) (lf 16577781943))) (node (node (lf 6509830173) (lf 8486276978811053899804) (lf 6509830173) (lf 6509830173)) (node (lf 4228341791) (lf 116560447045686) (lf 4228341791) (lf 4228341791)) (node (lf 53332690018385) (lf 1130493677161185312) (lf 53332690018385) (lf 53332690018385)) (lf 3375389))) (node (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 3288670247) (lf 8412535045109425029160) (lf 3288670247) (lf 3288670247)) (node (lf 118760544960648) (lf 8855473095452583051340) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282196226605860044900) (lf 138002266128458) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 86321931657363) (lf 8486204919017992585240) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062944631225090188) (lf 8855274919476792344620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473473078771728) (lf 1117021358502264922) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153054011731837104) (lf 8781442900588476366880) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102814874558611) (lf 9150539907251877609496) (lf 102814874558611) (lf 102814874558611)) (node (lf 135252682399910) (lf 8412679166894570913844) (lf 135252682399910) (lf 135252682399910)) (node (lf 12691900407449987498008) (lf 1130488178260787212) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2056379) (lf 1071961172301643838) (lf 2056379) (lf 2056379))) (node (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 499745) (lf 8634085132875273601078) (lf 499745) (lf 499745)) (node (lf 7181475939) (lf 1130500274499485732) (lf 7181475939) (lf 7181475939)) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 8486457122796149047324) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 9150503897146556252218) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 1130500274902138922) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (node (lf 96768366002340) (lf 1008898681950912552) (lf 96768366002340) (lf 96768366002340)) (node (lf 128656686538946) (lf 8855446078252865290324) (lf 128656686538946) (lf 128656686538946)) (node (lf 9224435015574619766954) (lf 5903624713299868942348) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7822230220957683957892) (lf 8264916047727113371672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 8486511174787770613804) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486509076) (lf 9150621013826612281444) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007267) (lf 855774096133701668) (lf 2007267) (lf 2007267))) (node (node (lf 88521223348365) (lf 8486529178191163850776) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638710399019) (lf 8855464075059188760628) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232909905947) (lf 1130491477332590612) (lf 52232909905947) (lf 52232909905947)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 3375437) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 8855491083462813499420) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 123157785346106) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780423) (lf 138000521101360) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 102816082649251) (lf 9150638995239772962856) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062970472097464460) (lf 1080981565830021206) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503521126143666995278) (lf 720652913172807692) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5972893717) (lf 9150395792063801491480) (lf 5972893717) (lf 5972893717)) (node (lf 132503030833297) (lf 7896026217641687826484) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856315822162) (lf 136355548954736) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2007221) (lf 972870984980430890) (lf 2007221) (lf 2007221))) (node (node (lf 12819112095) (lf 8264898035527627112476) (lf 12819112095) (lf 12819112095)) (node (lf 4094124085) (lf 102266795671606) (lf 4094124085) (lf 4094124085)) (node (lf 105784551419033653416149022) (lf 1130494776270176282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326221))) (node (node (node (lf 92919001325701) (lf 3408215) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 7896017203845363302440) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503843527) (lf 117661435084876) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720617126) (lf 1130512371275055172) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812111379) (lf 756688302966505483) (lf 1812111379) (lf 1812111379)) (node (lf 11068316686594672508940) (lf 9150395803058917769260) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040714443) (lf 131955757547606) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 8191210134026410508308) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 918817892907712536) (lf 1269787) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 9150503893848021368884) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 1130507969201946632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121032793) (lf 8191246185913173721150) (lf 8121032793) (lf 8121032793))) (node (node (lf 123705863954585) (lf 94568469331996) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015844192430) (lf 8855401025763917086774) (lf 105015844192430) (lf 105015844192430)) (node (lf 1585320401457315920) (lf 1130507970812559392) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522845))) (node (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046766631) (lf 9150404808059149271080) (lf 7046766631) (lf 7046766631)) (node (lf 50032947060803) (lf 128656551526476) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282196226605860028456) (lf 16845176912) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 117108525670547) (lf 6641584554839210524696) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 9150503889449974857772) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 16643981402) (lf 6107603027) (lf 6107603027)) (node (lf 140753663525040) (lf 8781505950983259668512) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 102265185861787) (lf 8486466127796380549144) (lf 102265185861787) (lf 102265185861787)) (node (lf 450601) (lf 9150548929844295155764) (lf 450601) (lf 450601)) (node (lf 119311441764505) (lf 738667312957390860) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056413) (lf 999917871512141912) (lf 2056413) (lf 2056413))) (node (node (lf 11208532131) (lf 8855256896282189807644) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 137999715794980) (lf 15772459235) (lf 15772459235)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p46136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf47f8877707c60c7c70e827920a21f9c3cc907ca0ff0664835507d851a031402687af03d2067c6dc8029027a015282dc04d0272052402a80291b7140d63bb83df20e200241768e4d0082415c6f8907d1c3a09dc1748e3503fa013c17e80731fe20b3c3be877b0eea1c8c38e836720aa053c1268dd500da1f9c3f4822d0f321e7474787650dee40d440187cf0fea0ac482d8fe5033e02446dc849b18da037c73c848102da027419986e71d01416e3bb905aa0fb3fc43948723063e07fc14b80b704ce117c32b5057a0e200241769056a0eb232c3f35071801240b4827c31520731ddc0e483e2a05b1df43bb877505ea0be418d813e9fe31ddc742c0ab207104fe10082cc8013414c71a902d20e241ec72682d51b3203448298e3520e241ec72682fd205a0b546cc82d11c0e01040df80730126025c0cf8db90332375409f8185001104fe0208e4d0efe1df43bd87290e4604e409f813d1d0a35b4237806d1d1e1bdc74084b908da0a5c37380cd1f8e39c432b8e1d0c6e33ba004d075205a414c71a907120f6393416a8d9905a2381c0208093012e128417e81bf00e600247e38e790b423a347408ff10a6e413c2ac8e70a09f131c2028051089a20a43cc884709e61b9c7474ff1837e1ddc82d85d29f8f12843ba8c6f096639c47338e8100a213241ff81711d1a13742e785d30baa14dc7e34957919620a20b8c4c900a206dc05487c10f8a1e643cf8847105a13c42dd844c8013393416a8d99033e36e406f82fd00e61dd40048e7918de12cc7388e8100a213240b88e8d036e05b441dc0a90f9e1e8646687c282e31dd463784dd0b9e179c23840099c9a0b546cc819f1b72037c25082fd00e61df43bd87751d021bec2638009209e3a344ab883b0f421f4c0b882ab065e33d24abc0730eee122424282ab080a255c73881e31fe100260b687cf0fa61e743d087c3107602a40048484a0f706fc83cc77720ef0c541f15075a0e206fc3bb83e3062a3934839c0cd1d0141c60e49070a0c341843e450719be20fe483783151c9941be3bb83e2a0db0c7c1f1506b8eee05fa834c1c52061419e070812ea0cb232c3d7502d963a07243bd87770e461c741ef83e3015a02d418a8e4d07f237c48328b15024e24a40f88397205a2ce2832c77715f641546ea816513be1dd429b85d31d1a16ec2d08b231cf2078c24f801f0261418e46e88b6a0c3093482fc7a30fdd41760c1801f093e416e05a83e2913b234c44e50598fde02a43d187c8a0af0fe472650558eee412a829c7770eea091e18d82c8847f08fc00c8246a09b06b43bb81af209941460fe824ca09f1ddc0db904d9baa412e0738182a09302a440188cb0f81411e0c28187031236e46cc9045807e024a821c77509aa1344820ce7118de39e281fc1ff04c940f63bd87230e3a1d9281dc1ff04cd22ce37587a98f5222ca81cc0ad07c540de3be87290e3a00ec01e8626a06b1ca4391825f0cb140ce06a806ca0631ddc0c1502f89c2174a816c5830ecd0f863bb83df87c202c41ef502b8eee1dd419186dd01660f8a814c73d086616c42965027840e1cba812c7391193163c3b147ab8f562322811c087098540860b2818ea03f041480ec73f06c51da639c85870ed1406e3a9888ca0331d4c80bc7390ed140567f48022a0270104120500f8e72141c2be900ea0230414806500f822614ba806c73906c5402e0f081070349402639e85070afe16cc083852ea00f1cf40868362917322e438c50058fb621564628854a0071ce43a78764a0032144432c8dd10c922fe43288dd117d3ffe06c8342911b1ce43b1485d90a2237442e43b78eee0eda405c8c510151eb600e801f0c1d1e9e104831d058d141618d82c488071de446788d50f5a1e9c432888d110a169430a86170e16100c01a864703ee14127fec319058d1e5e2d886b1087e12e2282c4ff0a0a108c00a882511961e5a7fdc73b0c421e2c2964ff984020eea7fbc3b70776080418d82c69f77035c14d806c98ef104c7dd4c6f89b6104c24f4c6d98da31bc331866f18f131be640866518ed31b66388c6f0cd231b23b5c7910ed53fd619987e71196200a1ddc77707753fce05580af0b9d3fc627081cb0ab2172a7f7c0af016607aa7f6c7330c363fae3bc8885118a23527f4c2030e5d3f9e26e849e9fcb03540de8fe3829e07a27f0c6f50dfe0c5c7efc4e5016d3f7607285109fb716b425f4fd98e9e1da227ac4c709e93f5e20784110e5d3f560a48fd381c204620f9c5ad098507b60f980ab03d93f462ca876a9f9f1ce43b54fcd816207ba7e5c7750eee314a7e4c0d906913f1e22684f11f8b20a47e1c8cb108d3f0607c8fbf8446008a7dec3170db53eee26d84969f73358c2d08d688b9b1cfc11886288b93173405985c89f6f08ec11380229f6b16d43c64fb38ee212047d8c5a50ef221947d7c8dd119d3eb618e82c89f5708141624fa99182220e46988829f4f1dc47d2c2dd1f471de43ff88b511ad3e862d6878c9f3f1dc424085a88e431c8408783629f3b039407581a49f3703ac0be4f998e5a1c9c32e86570642099264fcf99193e15946634f998ad215bc6474f97878e276a7cac5090a16008a7c9c59112793e46116823714d13e3e19786ee9f1b1dcc1a983d3077a0eb27c5c205063209b27c4c7710b76140c2d24f8787060e5453e4f85865e0b723b0c7310ec1) (q (ReplayFast.packedGroup 6 0x1dd46378fae8f3f41341f088ef0f3a1e7c71c826f219a413486bc6430c6639ba867c36720a140d63ba8dbf1b96190c6378dc88f3b072482a88ef07c241343ce8dbf0c66374a3ced04d0f3e1a140e488ef07c21e7481a8e1921963ebe70886311c351e76826879f0d0a072482a908911de38e4320863b0c86433c3ce82d321ae168c7d7876d116e0eac7e54faf9a92432c6a648b78e321de47d788b6a1af1dd467c50d59cd6432c73d50579b1e432c6ca479d83fa013c342830304de1ddc15887f50f3a1fa482b50638c2e1c648318880a19f41343cf8685206b1dd42d08cf88f3f072482a908911de413471c830304de0f843bb87751c12370402786431c4e31bc86590d51c5238bc26981b70b4202a43e187c50f3a1e7c41b87eb219e40d412650cf8eea190c7138c6f1c52134c3be877b0026122c35d86fb19f942c6020809291df072482a904d1c720c0c13783e10eea42c463790cb11de433c7048e2f1b8238a426c807521aa013c0e490cb1c5e1ddc0db80a90f8a1e7c1ef87eb06ce094a86ac0cd1c55433e3bb877506360b24166821d053d23be0e490b1219641548268e39060609bc1f088ef219a1a1486a8dbf219e386286ac073009e07f472082b10fd2434e46687f4a19f41341f0826f1c7242c486686850eea1ca439185a10cb233b2866c0730392432c3ba8c6f20aa372c7098e75036e07f426c90cd20b523be19788eea12342443f548efa1964154181826f219e134c34286c1114e1e7c3f588ef1c3243460278e4091df09bc3be877b0dee1dd44778cf51c8216846df50cf80e6432c3ba8c6f20aa0c0c6e58e131cea013c72084d9036e1fac3cf87c5015243360668e72a197138485150c9835e0624054807f218f1f0446587b8a18b010c04b50c3806e024a860c777189942fe3bf8037007206a23ccc0272116016412787af00261e64414844ea17b134c26b8e688f4742f472087ef21161e8c6b18831215542f63bb87751b7e384c3428405188e33b422781670f4b20cc05487a50f95422e3f387ef0f321e8c3d788312115421e3cf8cef8f8a02a2624d08706061ddc8448dc11c4e38ac6ad84d70dca33bc6248167217702a43e087c50f321e7c3d7882d2117422c02c50b187c21c8c3948661209a38e43be877b0df642c469a50b9815242de22787c5216b22f441650b385d20b22858c6e50dc639fa857c7ef10ee20c284ec04f00a2384284dc07306061ddc3ba909b099a1b946968cef18920aac19988030f321f043f380a91c82059c6df509b9c2a39ac72084d70fde1e8c418844f08a6101429b8e7309ba174a834c1f5059939060fe824e9c7309bc1f0904d1c16013c18690a1213a41a40e49055215e370c70f81fd054a38fc0658ddd029e426c72290b3049e1fbc3d18831216238ec227845307fe14e471c846f1c8142c670590b30eea1ca43918c6f1c7a196434285a119d9426e0e4830d009e426c41887a30fde429c12783670c8604d42ac8e3aa1374284027909b09c2137471d8e3d0c8642ae202844ea0d3072484e83e11c16413485590af1c3e41a405a81fd061a013c13790b1049e42ce3198e48a16341546e190a1061a013c3f587ef0f3e1e8c3e28831015206dc722909b1c7d41a61f08e0b209a42748578e1f03fa42ac850830d009e09bc3bb87750e521c8c1f3836720d2093405b90550fd6370c3cf87c5015206dc72284e109ba198471d8e3d0c861a14623816719d942be3bb877506360b24174829ea15b190c22750ab8eee1dd403880731b86387c818831b2153007416650a7809e1ddc3ba824d20a207d470f90a586360b3284ec777213a0f7a851c5590ba542761f0904d213a38fa850c77509a6135c71e8c6f1c75427e34284050b42122a84ece0b205a414c70f81fd061a09bc0278367049a1fac3cf87c51b0e01bc06084cd015206b482a8dc3036e3914027806f099a0c343f5879f0f8a030405481ad0fde1e8c41887e90f3a20dc84d84dd09c238f471d8685094a1014243509b899a013c2e985370ab238ec3218452a13331bc73650979b9231bc6e54805919a201284ac03900d9424e3be877b0ded424645e87c4a11f0fe46dd48098f462022846c28d1aa5422e003844ea11301c40398dc0a10f03340628d64a10b067c8225083830a061c049803f1b451f4e45487d2a0e70dc41f343e186e20f82834c77701560f8a826c77707be0dc40044fe38eee07141f140099fc6381c70e82711fc600243be877720d206b48268df120f60bcc838c31b07c541a6834904f1c9941a67f18e071c3a07dc004877d0eee1dd419382f306360b3400e90691baa01c4838907320b542062af8130a0e30c6c7f884c5208602dc0e68e8ca0b70bfc027877701521f143cf83df0fd60d9c1265057a0a240d61b383de9fc73f8c0df90569fc71ddc836905720e200241768e4d1fc635b406282e91c6a38740fe9081206a0bf47f8877721060f7c70e804f06ce093482d9065a0ca1f9a841c18503d13f8e81a81851fe23f8c82bd0571be14206838800905da393483e82771c3941f63bb906ca06b41c400482ed1c9a40d46b6828d20e20f841b390351ada013400482ed1c9a0ba471a82fd20fa1e643f3905106e2387283ed07d20e200241768e4d206a35b406290571be21ebc82d507d87c20d9c838800905da393481a8d6d009a415c6f882e91c6a) (ReplayFast.packedGroup 6 0x457c6d48d771b7a01bc0138273233b02a48b8c7c111961ebc02c506989b246d40de81ad016201343ba877700e202a43e087c50f8e232c45e88a90f5e20b43f5887507da46c48ce8dd91bca376c8b885a1059a09cc8d185c5003a41a409c853706ce04ca8cec4d9236a06b4026807101521f1445e882d07da46c43e388a910ea1f0446587af0f7206f482a80b10eea1ddc8e291c70b4238a4164915f059e46746c851c7a36a06f40d685c10bb638ac82a80b10efe457c6d481a7145607540c491a31b0147163bf8e131c1216848af81a71b06062451551c38a7a470629d88b6a37f38a42d08cf2a36302cc058804d0eea1ddc23e849f00420ff41668e09215a43b21f6c4d9236a06b4026807101521f1c4548819037a072439487230eea0fb4637866101661dd40e481bd09b206b4026807101521f1c454881907da127c1fe8c6f0f8a22f441691b11bb242b46f151b1839606f43bd877f0bda1dd405981c909b206b4026807101521f1c454881907da126c25087c11196211c3bb91b10752313461f85db21ba46f63218e14a36339542ed84f087db06b43ba91b307da46c472943ed8eda1dd43bb83a918760f6462983ed0b42167c3418e131a9646ee1b791b986da22da8d9c7750eee46cc6ef51b78d0a30d28dac1bd232546ce6f283a90d0a168461a5059a0b2093a8d8c5a1235f1a1467c514b87fa452a8d6c2cd1bb546ae1408e88a35307f41d482cf055d469e3bb8bf107a630ea8d2c2cf21f1468e02682730056015281cc0b10eea1ddc0fa81fd2071468629b85d50b914676013919ca33f18ac36e519d831201f28cdce351b52381a8ccc6dd1c9945068a08dc2a32f013402b5195860e0bf471b5193818646460638de6a31f0fc46f5518d816602c43ba84cf09a639b4746918b8ca61b728c4c3f31c15461e026802d00ad43863ba90e0a30b0c3c71a51838ef61df437f51818c56099a8bfc5db09ed45f636f834aa0d302c43ba877720a209348348ddaa2f741a4717517989b2410a8bbd09104a545d66f28c6f1bc545ce4548818a2e3376c6d48dd6a2df0a0472d516d859e0d0a8b5c4d1015137de26884cb09aa437472947f990ee1fe209fc7750eee37dc09f8e1ea2d30c5c36e5165a2ca37526d4c2011b51459e0e5854b026145961d48e34a2c7127c71e5161903620ca8afc7750eee0b9c164515da18e02a28adc20104793f0e0548fc309e1456605484f71f873f0c3e05157862e1bd28aace1f075238da8a9c42b1f6d36a63ba877705ca0b2a6d1c0270052368c6ba90b11b5145460558342a29f438c3de514d87520aba89ec5030b76169a87ec5bb1a0d423e03982aea11b1b3c819c77b0efa1bd20bfc77f0eee0c4c1a180ab01a605fc81880e303553f8e1898342947f0c4416649ad8eea1ddc89d4363a0aa3f8c8a68dc3211a40cc6dd908f229a370c1b18d9b1fc609bc3bf877b0efa1dd401c806d21de02b40d390fd1b9a375437d86e5135a074c51f5033a11e0d8c6cd8fe304de44f46a980392065423e8a68dc306c6366c7f1908f02aa4232847d14d211e370a8a6c3631b363f8c137914d0072035c0a5806ca29b44f46a9514b917a4526416844ea28f1c8c1bb5145909e1efe40d87bea27b44f46e95143804e00ac6bb91419b7a44fe06982ed068544f61498fe286c73f8c1c48362a163034c17690b086c703b438e83630eea2eb289dc20506320b3289cc31304c944de3bc88c111a6234289ac7230e5605442af513381564252898c82d225f101422647ab8f562162896c313207d219e469886691872314461512b8f9202a27f1c7751fc62b02429c8d310a53f8e82a8fe2a22f445c6ef5129893e394a88bc3f91c6d40e61668e2291df23bc7e54fe3a072370c7f183ef1b89441e02787750eee414412690691b813f8e81c8fe3220e370a81cd11720723f2c38e87290e461df43ba90551b8a44a419e88ef1a760ddc14a825f1ba6188c69886631a4944a63ba8b3291df0f4c4775117a22e3f2a88fd11d1b89445e88f9039a22e40e288fd11f224f41546e251259ca6134c72e5123838a0f9a88fd05507a6447a890c02d00b1447e3ba8c13223e36f438e87290efa1dd41b08bad0c46084c692511f87a21c8c1bb8295223b0fbc6e1511b86d636fa88cd11720dd41560e190549fc73f8c88bc323062a1e7288ac32307c5444e0689084a21f441c8878a58a22337043428dcaa21f0f8413b828f1c35443606a814f00d93ee67dc8d52a21709dc70c51098ef61df43ba84e521e9441e193879d064640e2882c7290e461dd4881c65d0db944060028058a1ff101400a50fd807243da870c4d509a2438287dc0cf218543e605590449b3f367c87c8d75030e35da87cc18d0312366a6cfcd9f1b76062c6be50f78ef61df43ba806d015e43d637f86d8a1e706b46ed81af20aa37023d0c0a90f421fd2878c8cb0fe543be067806ca1db1dd47148c6f1c4d416e0fe905aa1d70c6c3bb8775059a07d482d50e983fa190c12a50e7809e414412986431c4d439645e87eaa1c722f43d950e19c2631bc70850df819a02a2408c8dd102143763ba8c6f1cd5436e0fb824e900b1fd440283329c7306140b648ef8eea304a3cec777039241c43ce479f9c26190c734479d91de0f843ce879f1c72384a86cc8cd0f7543363bb8cfd18ae0aac0b39049a0920cca71cc3e1209a))) (q (ReplayFast.packedGroup 6 0x47461f6844901621ca439181ff052a47428eac53d116d474e1378058a3a3195c1335083a0aa0fb44d69089235a06b402690e1230a02a43e188cd0f9e1f0446587af22c602ac058834304de0a5402c8003004e00ac0b58dd7210636028e7c04d01521f1445e882d0f8623343fa87c111961ebc01683ff089e0164315826f04ce07d48b682aea363013400c8025236147361f689ad20aa472e1b191111ba94716342848a945716845155185860e46128dac7c5117a20b43e088cb0f5e0ff4010804d005a0164227918184de46028d8c05904de099a8d6d0e12357135c2648e80a1c3112405980530eea438426784c91ce6466624f917b881a11d2870c0b30eea02c436c86df0dba18ac1f69055135a42240d6804d21c245ec7188e7f060e02a48c487c509e622f4250882d0936113c2028e76a2f74384059877501621b74315905507da26b4026917b2332113c1fe8405093e06f46f25199a11206b441688bd0f8a02a418381bd1bb545ee02680b3035a0fb44d69055211202c43ba86dd0c5643848c486d90dbe46648d584f70baa45ec41688bd0f8a02a418381cb1c5d45ee0268453089e14dc20285c922f546ae8cc81cb1cf5466602680b3035a0fb44d69055211202c43ba86dd0c5643848c486d90dbe45fc7158307052642ea8c4c7751096213c45e881b105a1f2c22780a907fa1014183849f1c5145668448dc11b9a0c1c894c5db22b1438687081c91cb5438689481c921c144a689485b9039a41a2894c0b301621dd436e862b009a44a40a0829300b61ebc4658829089e10148bd512981661dd405886d90dbe1b74315804d039202cc3ba8e550bb613dc42588bd105a113c1fe84052251458e8c49163039238da8b1d189016602c43bd877d0eea458c85090f51c99458e1f689ad2312387c82a8dc3075202cc05887750eee458c71d8c6f1c7a462c72691918d0a314a8c5c7752315120e18383a90022004c0b984830569458e82a83ed135a42248c48e1f060e06b402680a90f8a22f441680b30eea39248c8844f07fa10148b15191816602c43ba862b0c62466285dc04d217546261f683f907c20fbc870517b816601343ba8e7518de127c73683fd089d45d66378e74a1c306f46ef50bda17a39c42678e78a0d3072c72c50398f8202a270dc04d00b537de8ca83011c450fb60de8df71bb2030c82a8dbf00e2386c0d6804d0396386487080a90f82232c42380b30eea02c41f686d90dbe45fc70a4df79c3602cc058877507da1b7431581bd039641540268df71ba237ac03880c320d240e48a5c0b30eea02c436e87290e46197473d8c6f098e39d2834cdf7039646aa81cc1ad01521f1445e87eb01621dd43bb90591c8245ea6fbce1b016602c43ba83ed0dba18ac0de9055035a01343bb8df7207236ec0619069212e0b3401081f5093e416403a8dcaa12f42246e081fd20b141a63ba84d109aa425a81ccdf71c3602cc058877507da1b7431581bd035a0134038903920d2464482c84d109aa45d2834c0b10eea1ddc0fa81fd235940e60388df71c3602cc058877507da1b7431581ad009a1ca43918777018619742248c6f207207d4007800503fa0b3487684d10b4202a43e087c30f8e232c46688a90f5e1f3c43a805502da07542e05039a0b2132c702c4d11ce537de6fb83ed037a072c82a827904e60a046f78dd31c9202cc3ba80b10dba1dfc39487230ef61ddc32e8e050bda39fc6378da90bb639dc71885a1075230c26fbce1b016602c43ba83ed0dba18ac0de81c9039606b402691271bbe40e472c8071018637dc8b790589c3702cc3ba80b107da1b640de81c9039641543bf877b0eee386c18582ff060a449c6ef8e591c4638dc164915f067a396c0d38d8b0bda395414090689c3702cc3ba80b107da1b640de81c9039641543bf877b0eee36fc6ec8e0d1c320c1c1808e091c160b248af8da9067a386c0d38d831be617b470a828b20d306242ed89be87db07241f69043a0860c341878e0ca08738741858e5c87db46d40de81c9039641540d680b1009a1dd43bb83ed1c3a37546f88e5d1d1a410c03880a90f82232c3d790691c6a0b341008e070282468a834d0551baa01c40d6804d208602a43e188cd0fea1f3c05980ab0eea0ea40fe82af059e411c0b5816f0022168473c8c6f093639c425081711d010fb68da81c9039641543ba83ed1c3239646e890691c5e0ea48a584d309ae426684c8e74a29741a471781fd20aa374403881ad016601343ba80a90f861f1446688bd0fea20b415a86851cea31bc24f8e6d07fa42b2834d0551ba201c40d680b3016201343ba8777059a0084100849f1c0639d4139802b09a646721f6d1b5037a07240d6804d09b241a41f6914b00e202a43e288bd105a46c48e28dd9231238328e2c0b12396471413c8273027d472e0e481bd01621dd43bb81f503ee40e4166813f238f0fcc6ed51c589b206b4026807101521f1c45488750f8a22f43f581c9037a4164126864306ce471c8e28de5239316848d351c78c5613640d680b301621dd43bb8e531ca2388c2d082cd0042119c29b85c4a38b0fcc8d385a11c79452e0e481bd20aa452a1f6c1c9037a41a482a83ed229737146dd83f31b8541a626c91b520aa06b4059804d0eea41a41b18dbf238a42246e0911101521a14637849f0f8a40d48a58dc8a38b41540d680b1009a) (q (ReplayFast.packedGroup 6 0x1340fa8013000a07f422780592302384a8e6c1850efe1df416791cd0126026402184b8a39b1dfc3be8777097e364403d8c209b5f06140578187031236bc8228d90a1ff16840db807102e247b48e690ec82e339cc265919282d3059c0b4817123f20c8c87f8e58a3f30fb43bb90ff23ef0f8c72c51f58b4247ce1f691f18eee478e1f18e5282e3478c038877523e6137c24d849f09420ff48f882fb064639540b890e0a3e31df43ba91f309be126c3bf849f081a47c426151f3a3c616841f68777222a394a87fc0710eea1ddc1d48e2f135a0c748f682cd1c3239d40fa82010616380c139802b1cf601343ba80c7098e4164054862b0f861b7446684e30f3643fc73651e99ce6132c8f451f187da1dec36c80b723df034c37f51e987da01343bb8e531ce60c8c06383e706ce0dc4709830520c307f413e90610151478e2d0816700e21dd43bb83a923c636b44d6831d059a07d410091e923db1ddc3ba91eb863a0b3401084df093d47a602687751cd239cc7098dfd09c6031c265830b04e61b743159058a3c70ea40b391cda39a13542d0807107da1dfc3be87752326137c24d849f094200841fe840d0986478c06891e5016e0c747155193809a1dd43bb8e291ce626b418e80c72325473626a85a100e20fb43bf877d0eea1ddc8e684df0936127c250802107fa103426191e323ca38ac8f3c31d059947960388171818e05c28f1c7750eee0bec18080b7059a034c70f51cd809a1dd43bb8de51c52030c4d6831d23270b347098201061637f48b8c0a904e600ac8b85163935a38aa6c6d18b1cd50fb60de919307da415405980b10eea36348b18dc918de462c8e65163837a458a8ecd1af1ca546b61d48172a2c7072c8b1518d899a43728b1cd8d07da02cc0589163039246ca8b1d1ad07da36348c6916320aa26b484481ad009a02a40e487c7115221d43e188cd106e1fd43e79089035a1dd48ec816f02da00448ed83a91ca2397463791c51ca5476e3e388a910ea376c71785c10bb638aa8ecc1ad01561dd40c291d923b647847288ddf18de061c0c48e531b56362c342803f0912128404a51e18eee477e1d48c3aa3b737c472e904707520b3c0b9800f055d47666ed8e2f03ae17028d6c3ed1b1a463482a89ad211206b405980b1009a46b442781c9103646cc8ebc7cb0151458e0de9162a3a70ea48e8c7750eee46428e7ce8d0b4241028b1c1cb22c546ce8d98307061239448c58e5ca36726b47118e272316461284fd185213d458e1f68d8d231a26b46d69055211206b402681c921c20ea418380a923661f0c46687cf0fea05ac001800f055e0b3c82a83ed135a42240d6804d01521f0446587af22c602ac05891d30685463605980b10eea473c8bc8e6d231a45d28e7d18b1cda132c73551b3830a0fb44d68d8d1b5a072487083070752415484481ad009a1dd405487c10f86232c46688470fea46b48d98e6d1d1a37ac6378187031239d46db8d950d0a43e416782b2a36743843ba85a120820fc46f18c6f236541063ba9040a35b36341f680b301621dd436c918b0dbe39b46f1917f1cd543863ba8e511cb231bc2d08e529b5b43b42d08e2e9b1b41541f689ad211206b402690e1235a36346ea8dc11b5a0c24054509f9c460c2472e4d8d9b1a46b4870905507da26b484481ad009a07248348e231cba0c2405487c3119a20dc8e7909f1ca5473e82a83ed135a42248d681ad009a36348708e5d1c460c2405480b301621dd48dac49f236a10347274d8da35a438482a83ed135a42240d6804d230a02a46d681bd1b19375e8eb84be9b5b46b487083ed20aa02cc0588775239a127c8da840d1b8d363682a83ed135a42248d681ad009a43848c280a90f8e22a443a8d8d1c56376c6d681cb1c5e176c2e04d8d9b1a41541f689ad211246b40d6804d21c2461405487c3119a1fd43e783a91bae05aa6d6d05507da26b484491ad035a0134870918501521f04465884701661dd47158ddb039638bc2d085db1c5213c46d1c4a10935363682a83ed135a42248d681ad009a43848c280a90f8623343fa87cf22c602ac05881851b1a368c6cf90830752473c0b9800f01be0abc6d682cf234b010c04950839bb6061c6d34da39b1a41541f689ad211246b40d6804d21c2461405487c3119a1fd43e78da3075205cc6ebc00f055e0b3c8414da3830a41541f689ad211246b40d6804d21c2461405487c11196211c3d79163015638ac6ed81891b0a42c401f80951bea128401584f103aa015a6c6c18520aa0fb44d69089235a06b402690e1230a02a43e188cd0fea458c193816523a2375c6c680050056368c6fa8d81234a0aba6c6c77f0ef636340e585ec9bc312842784d8d839636326ebc1891bb6375c0fc82d9055d36368b190e1235a41541f689ad211206b40269185015205948e88163030a1f0c46687f50f3602cc3bf871d0efa1dd43958de1030e06248ef80e11b1a476c8ec91e10a5a10b424f8023097e07d487c8015059e10141578e28a3c3038438e8361023d477e3bb8db31b6e47762ed8c3ea3b71c74070814d1b1a0d8408b51d9816602ac3ba849b012a36442d08d949b1b0fb44d690e1230a46b48b19055211206b405580b1008e00fc6c291cf1b1937861f689ad21c246141e891ad22c6415484481ad016602ac05887751be2376c6f591cf236637848ebc40d093d) (ReplayFast.packedGroup 6 0x127c25083fd243e26b490e521fa3761dd404180b5093e008417d8777243e0c441659221244703140638e3ea44305a43918775237631bc3948661093e103424d9179036e01c402680a90f82232c3d7912124331dfc3bd877d0eea1ddc26186fb012248640b28c53189a1aec62b52198eea4862890c04d1c3a393473382792241487e8dd8775010602d424f83fd0936128417d921d9b5a47968f28e2a810746ec0b48fc7010626b46d6859f1a8726b471a8d43241f1dd4637877b0efa1bd49074d43935a45e403881b7009a461405487c5117a20b471a8d430eda0e9c1d0840923ab18c47184fc7818a02ec0638e2b1c7e457c6c9408382d20f4482187230eea46ec63787290cc245e40db8071009a1dec3be877701521f0446587b91f8e475416482cd059e0084100849d0942020c0b28c53189a1aec62b86fb22be485c90dc0270101020e25082cf009a02a43e088cb0f721c8c39486610ef61df43ba8083242e457c04886fb2433291c52186bb1479485e6c18d8f1b0248563218273217547560b4917900e206dc1e89043009a02a43e288bd105a1c8c3ba91bb18de1ca4330859f0eda1ddc6d68d431c12190c62683a707421026026920708a610248ea4fc780e20fb43ba87771c6a0b2416682cf0042080424e8e0709423f1c01580811b31484e1b583d8a4230fbc71e4e778c6239da907c7750eee314c394872318ae1aec905c657189947de73c87290e461ddc90851bb82d216842cf9179036e01c40268e73018e46ec17d80a90f8e22a440c91f71c52482c729831f062a384c71e905b84f2416a905c5a11ce639e43bd877d0eee0ea49058313241d482e2d0920b1cf14846330879f189947de8bc8071036e39cc063804d05f602a43e48877115639e46a5876d0ef61df43bb831b135a0c447298e130df638f43728c570d8a0e9c1d086410c7622da8ddc5a11ce6031c0b48e790b3e45e40db807107da01348fb91f31c520c2405487c30f8a1f1c46688bd11521fd43f58819237648441f08e52a42339cc73c877b0efa1ddc1d480b7241a0364907c6fb1c7a1b9462b520d9ce61dfc3bd87770bda47746f251bb86120fb43bb8e132376394c1f38367241d46ee70981fd0612352c0db80710eda0ea415782b507b20f1c34191baa3ef168473980c702d239e48bc81b700e20fb4026877709ce11248fb8e29061202a43e288bd0fd6483487083e706ce483c1b88e12a41f013413e9050a41b168473c8e730ef61df41d486f50eee315c3708e76a4170ea40db830907b21684902c36b1c2547de0b485a11cf245e40db807123e70fb402687750eee26b41668e13003a07d4100830d1bfa02a4139802b0f821f1446588bd0f5e1fac02a824d23d304e487fc367025d05a63ba90ff02d231bc26f849b093e39b425083fd081a39940168e7b00e2013406384c923d20bec18b83210646391470c8e5904f206d48ce51e98992031c3ba86d90dba1b7c31584f31f8a481a0b4d0ff1cea168c6a6816900e201343b687751cf6031c26391e9016a0bec18b832106460c747228e191cb238bc13c81fd036a4164054862b0f861f1436a88cd117a1b7c3fa87eb20920ad482882d30d0e46ea8f4d0ff1cf60fb43bb91e9240a38bc8f981b523ed47ce3ba86dd0c5643fc73a84c7018e01c41f6804d0eee47f472c83e723e642ac736918b1c323a2418281fd24130a0482c50ab898e013485551fd8eea1b7431584c7018e01c4026830701521f0c3e288cd117a1f3c3fa882d0fd6120c9038e6d231638648fe8e88a40f013422752058eea1b641f6877b0efa1ddc16480b7067e1bfa8f4d0ff1cea39ec1f6877723d247da8f9ce75098e031c038804d105a22f43e280a9060a0dc470c51e9a1fe138c7368405015e131c063816900e201343ba81b522e238bc18380a90f821f0c3e288cb119a22f442387f5105a113c31586d70dbe13cc2508481094612941598e651b2a473616790c4a2e301343ba8777135a0b3470c8201061645c47015149809a1354843804d229143fe8e6832305f602d42d0877521fe43847298e550936127c25083fd23c943fe8e68321062e0bec05a859f0b4206dc0b48071009a1dd487f91e918de126c24f84a107fa10348f9862b0daa1b7c9028e151c7e39ac7318279018a1354016919ca40b06dc038804d018e132c901c0a90f82232c8fac84709e547ce0db807123e6385471f8e6b04f2031426a90baa3e706dc038804d018e132c8f28e111c7607f48f7c27920b147a6026876d0eea352c7398e3d1c26031c26581fd04f202a482c87c10f861f1431588cb119a22f436a88030fea1fac36f8333056a093416985f9237547361f6877f0ef61df43ba91e90db2473424d91ef093d47368e691f4a3d347348f985a1036e01c426f91e8a3e716841f6877723e647b4900c3e31c4547be20691ef016d47fe1f98de4a39b05a41f6877f0ef61df43ba90ff060e473426f849b093e02dc36c840d23df47bc26151cd8b4206dc038804d0eea39cc06384cb01521f043e288cb117a211c41687eb239a1b6436e86df0c5647ec734918b1c2639dc8fec2811c8147ee26580c7009a13dc2dd8452a39b01c42d08e73018e06dc02684cb01521f1445e882d0f8623343fa87cf0f82232c3d783ed015e138c7349181055e47340b591f981ba0044001844d00ae14dc09c8130a303)))) (q (q (ReplayFast.packedGroup 6 0x416c72c847f035e059c6f5907b1c8a0f843ce910b1c3219843218a8488ff3a34320830909ae01c402681fd08fe190c8309058a0b70ea482d50878ef61df43bb86e50df6315a82dd20f1d193f1e09c8134881305a40418e8d0eea0fac6378e6d09ae01c471789ad1c320c343218fc7081239640da905a9f8f020c71780c51f8e0c44722505b935a38643ba8c6f1cda416c85d906184f2391282dc31122e10fae04183eb1f5f031c73d4e0f9c323a3439487230eea1ddc7368d4d8cc220663218c468c770c448af43eb82d2020c7468e7509a60fac72c84091c5e1a1431d864187c2386231dc16901063a342048e2f06121dd423f8e450f3a09e4560447f80e20fb40268777062a41ec1f38deb06ce06bc830440987da1ddc83843eb82d2020c74683eb135a474c71743eb82d2020c74684d300e206d4026830f01521f0c46687f51c320fac7178685075207f415a43eb810638640b48e8d09a601c40da804d061e02a42d184091c8a09e41f586e31d110fae18780a90f8a22f43f58d4d0eda1dd43bb904907d60b3c16581f520b20934320863b237110263e188cd0f361f0446587b9010601c402687750eee0c448af82c9059a365416781f5004e092e90d807d08fe058e0b18014810705a48dd80830496206420480c70d870f8472a4409810605a48dd824b103239741849179036e01c402680a90f821f143e488cb117a21dc423882d115610241f08e3721c239543728de10d8510260b4917900e206dc04191bb0496206472e8309009a02a43e288bd105a1f04465884707da1ddc18984091c1e41cc72a4e0f8eea31bc3bf877b0eee314c8ee8de1809a1dd42cf86bb1f5d167e02687751bc110261f6831300e206dc184859f0eee0eac1d18e0f06261dd463783ed226a013405487c11196211c3e288bd105a0c4c3ba84090c7e18e44648faf89ee13cc2dd84a1089a0ff424e48c98e3a1c8c3b6877b0eea1aec45b87310e6a34f44648cb69c1f0f8c72a4819836e01c41d488190626488c40c8313060e45e402680a91f5e1f043e288cb117a211c416905a90331dd46378819018e3a0470780c70eea31bc73586311cfd20661839179009a02a43e087c5119622f4423882d10323ebc82dd05b07de38fa82dc7750eee314c6379179009a1dec3be86fb18ae1aec3728e3b1bc3481c22983fd0b76378424e4faf87de393240cc77518de1dec3be87771032314c70786bb0dea315a707c7290e461ddc9054819a2f2013405487c7115220643e088cb0f5e1dd46378e711d020f641b384090c5609b413581ff04de381c01580588813013405487c5117a20b43e088cb108e1dd490391fb21760ff436f826f093e0c96057834a8497020c8dd81690812092c19280c5018e395418a8e3e864b05a48dd80830812092c72e8775016a127c20683fd05f631bc8bc81b700e2013405487c10f8a232c45e87af105a0c9418a905b2292190c7058e0f005a0a3402c432582d2397402690e1215a3832125c77505f61c8c63787290cc20aa48bc81b700e201343bb83d107520c9412580a9018e437474091bd1899092e17d87230e5219840db87750eee1f1c4548819210e0f646268c530d76315c19c8a8904963eba843c7c7115220649098e1c8813421c20490cd818603140638e551c7e351e83d8de68813020c0b490871cba0c243918775237631bc394866122f206dc038804d01521f1445e87eb1a8e416c8f2917900e206dc72e8309009a02a43e288bd0fd620b42cf876d0eee43343218e41189a09e41d583a31a8a1022866c77b0efa1bec72e830900e201343ba8e0b0dca34ec14690cca0b73944708905b1c75351e0b4917900e206dc04190871cba0c2402680a90f8a22f43f587c11196211c3918775237631bc39486610efe1dec3bb92211a8e313462986bb244a4776728907b1bc617b48ee52258c8645fc706907b1bb1351e03881b706120134054859f07560e8c6a3921ea44347947354d4787da351c89a521f87da1ddc90ec3e31c19351e3e288bd0fd620b418483ed009a1db43bb81fd0c86102412a8d4724330d9c1f351e586120fb402687771c2a39540fe864307ce0d9c12a51358eee0f8c728508782d21c8c3ba91bb18de1ca43308083036e01c43bb83a9060e421c6269135018e479289ac7770eea314c3918c6f0e52198462686bb18ae1dec3be86fb22f2013405487c10f8e232c454884710320f643ba83ed0efe1df489a849b093e02dc90bc40d01a6130a89ac7770eea1c8c63787290cc231348bc80af242e190c89a8e14a42f0dac70851358eea1ddc62986bb07da190c27b917f0baa16ec6ec81f1226a30ba843d087018e3a02843ce1d060e45e402680a90f8e22a440c921281070fb43bb8083210e26b48368e22a10f05a40418e5d22f206dc0389087242e0bec18d831121c2383471b8643018a09e485d5217a10e05a40418e5d23760fb43bb8fc7242e0f8c82152178eea1ddc1668021093a128410082c9059e1c8c63787290cc245e40db8071009a02a43e088cb0f72486c90b84b322be48628f2ce150c8639aa72ed04d1cb9421e0418775237631bc0b49179036e01c40268e351c12388c18691e51f8e421c90e51e582d238d4704830d1b5a46ec3ba80b50936127c25083fd23c948763f5830d07da1ddc1f3836704fa439a041d1bb0eea020c05a82fb0936) (q (ReplayFast.packedGroup 6 0x198c201518d88fa4632731d0ad01060fb415984dd0b9e15243bd877d0eea135c2648e811cc60c8489a90f49cc71dd426e849f081a0fb42048307009a385471f8e6304f200b402c87af11961f9c8f251358eea127c206849b0efa0c4c05b80d303e542b615987750106137424f83ed0b9e126c25083fd0ba614dc2a4830700e206d402680a90f82232c42387c5117a20b489a85d509e24372159c08307da0acc85691dd2379462e190918aa3bb020c15990ad098e46ee1f684f5a19639aa159c54901060fb415984f523a646f227ac2b30a920c1c03881b5009a02a43e088cb108e020c1f684072166442427a91bca2130fb42e785d50642352c88450b387da42ca6a5c3130eea363436c86df09ed13d604183ed080e173c2ea8549060e01c40da804d01521f0c46687f50f82232c42383a90b721dd48dd81fd056a12048598d4b23021b5436f84f521a94606026862b20b209e473bc2811c91352e18b8407009a02a43e088cb108e0fb46a58daf07d639c26d7c04d0eea1b7431592091cfd352e1f684070b9e1754278440789c2139473842b38a920c1c03881b5009a02a43e288bd105a1f0c46683a9010616e41f6876d0566474c6a58daf0ba614dc22687f50f9e01c40088013080e05ac15783cf1f6136be2a4830700e206d402680a90f8623343fa82b323a61ae43e288bd105a1f0446587af075202d47399181055e0b3c6d790871c7936be03881b5009a02a43e288bd105a1f0c46687cf0f82232c42387af1b5e39dc9034daf815e02d4038804d000e004402c805702d609bc09c81851b5e0d1c6f286df22be3fba8d5c04101350ace041877b0efa1dd48ee91ab056639e42729171864243d2159c549060e01c40da804d01521f1445e882d0f8623343fa87cf01060fb42419171056546ae8ee8549060e01c40da804d01521f1445e87eb2356384c71e827923cb0dac82851dd8a920c1c03881b5009a02a43e088cb108e020c1f6877523ba0c4c1598e7909ca1b642e786df1ce6457e2ea84f6856715241838071036a013405487c5117a20b43e188cd0fea1f3c3e088cb108e1ebc1d4808307da120c8af90ab1be6113431584a10902129429b91b10566174c16780af09ca025c6cc51dd8892020c39487230eea46ac73c84e522070c5c88151ab8a920c1c03881b5009a02a43e288bd105a1f0c46687f50f9e1f0446588470752020c241915f07da01346f9844d090214dc15a85d303fa139470e515f87da01348af8fc789ca3a026f9c04d089a46842784549836a020c038854908fa37cc7e391ed235646368c69040a29f453c0404fc788fa43b42648e2a9be70fb426e85d30a6e1dd424f840d07fa008463783d1009a1ddc6f989ad23da0b34821831101521f043e288cb117a1ebc4169121226a3f1c7085135809a11326f9c3ed09ba173c2ea8775093e0ff424d84a108fa43b48ea88291196211c2788e2a8a9315246f984cd09a639ca6f9c549061e06d4041807107da013405487c5117a20b46f989ad1c5246e489a51d587da01348af51b9935a38ac8ea90aa9be7152418781b5010645240b18df3237146f68658e68a373020c0da8071237246ee1f690cb1c2146e6187804d01520fb48658fc78f8a22f43f587c11196200c3d7830f07da01343ba87771c7609e47e382cf059600740fa8201049a37ec1b391a3233704e40974fc7861e0ccc3728e6a9be70c3c03881b5009a02a43e288bd0fd620b43e088cb0f5e0fb4224824b1c261e7c71e8279049e094c009800506ce115402a85371f8d092e038804d01521f1445e882d07da10141258e0b1be645c605a915f8ba614dc2264df38f82232c3d7804d0eea1ddc16682011be600ac14180588497101402680a90f8a22f441683ed0eea1ddc32190ab08aa14dc2e980b5059a38fc0fa91ee82c701c402680a901060fb43ba8777062236a431d82c9059a0b3c0fa816307d6092c73443eb8efe1dec27085d307d6173a6c0c0d90be1092e3e188cd0f361f0446587b900e201346fd8d8f0056092a0b1c071009a02a43e188cd0f361f0446587b91b0200ac8af8e131b0610140b1515f809a190c13990589b031f0c466879b0f82232c3dc8071009a37f46c08405004e058e0b1807ca2930c3c03881b5009a02a43e288bd105a0fb47148e0921fe44d68658e26a1ff190c8558e2a8a93020c2a483ed1cf243fc86590bca1ff38d44d68e1d07a2410c0da807107da013405487c10f8a232c45e87af105a3ebc72682791c0e42ce8658e709c0f10141f6804d0eea1ddc22680590a6e009c01585d31b32381c05a90b29f5f1f1445e87eb0f82232c3d78e35135a38741e8904307da01343ba877723360c4413981f723460b341268139003a43fa2a4c1b500e20fb43ba84e50b9e17547d789ad0642462c36c8e27225e1b7c2a488291196211c27b8e2a9f5f0fb423f90611f5e432c897d0ad1cd2442e2638e6aa15b133c2648e72a0c30c041858e0a9f5f0fb423f84e5036a01c4026877501521f1445e882d0fd615248658e270c820c748cf4a858ef61df43ba831d21e9190602687750eee38447138e3b063a0b3413c81f5049d15261f684e50ba614dc026912f232511fe27284098ba6173c3bf87290e461dec3ba83170dba19741f5c5490be205a606c80b681071ca439187750eee05a40418e8d07d631bc73684091f5e) (ReplayFast.packedGroup 6 0xb3c41984a50f7e486a630c04d0f861f1446688bd0f9e20b40b1844c8567137c0da84c9010601c4026877f0ef61df42f682b301520c1c18591931c3238246ec863b0bb612fc6c184a518c10ace26f84c901060fb402687230f861f1446688bd0f9e20b40b1844d0a6e0aca841c72305670acc24ac377026d0ace0da80b500e21dd43bb801d01ba0384166817302da0ea48414163836a020c0388011080a05cc1d4919281070acc8668163092a46ec04147cba10e39720b1c16307c21f2a0b1c49501060fb40b182b3213639743e590dd0f3a432c873c77b0efa1bec7088e3b04f21b9456250dd8b9e174c3bf877b20f642b62a585f0a1371f2c843c3ed0eee44523e5c49501060fb415986c3a19639422d1c3ed0811125615984950d86168a3ddc77b0efa1dd48b845a3892a168c0b182b3010601c402687bb1cba135c3d18c49105a22f43e280a902ce1c8c22487290cc2385432190c08f7712542248163056644141918e54892b168c04183ed02c6173c2ea85d30a6e0acc038804d099212544d686391cba0f847118e3706121b9427b884f10361f2c0548167210d18e619087ba892b13242d1808307da058c2e785d50ba614dc1598071009a424472e8c492136059c05486390929426e39184490e5219848565091899201343dd82fb06460c747118e0d1c6e07f413c9091089a0ff42028fcb1ca542463ba88291062232c43b88470fde13dc12786df0c561b526c0c777035e41cc6ef48c98b0217c22d1c16301060fb42e985cf0b461dfc3bd8e630b0236023ddc4c90eea1b6436e86df0c561eea2d1c44902c60acc0418071009a1fcc72e84d70b4623243d1882d117a1f1405481af2122351c6ef5091a0f639523d1c4d708920fb42e98537009a1e8c1fe84051f961e7c2294fcb8eea127a464c30d1c291e8e26b91d48b470acc22481630fe6397426b808307da173c2ea85d30a6e01c402687a3092a168c32188c91c1a0c2483d80a9035e37622d1c04d02c6020c1f685d30a6e173c2ea82b308921fcc72e87a3092a135c39187290cc201c42d190c0919311243ba87770f3e190c24f8e09004228fa3ddc4531f8a13da24ac4d708921dd43e087c5119622f4423882d09e2113422984a107fa12543cf47a3856611240b187f31cba135c04183ed0b9e17542e9853700e20134202844d105220b446588bd108e1f1427884811f96168e0b380a905f60c3490f41638566020c3bd877d09c2139472e85a31ca235340b18e3b0df60f843ce86e51c2209e4562416387da02d43bb82b3010613842d18e5107ce0dc404184e10b460acc728907b1bc606bc3bb80b507da0f9c1b384e51cba13742628071009a3844186827d02c602a484890e68b470acc04184e51cba138439487230b4639543d18e3f07c21e7470a86610c8609e455e47a387da02d43bb82b30b4639541f383710b46020c1598e5520f6379c0d784e51cba13742628071009a3854186864304fa058c82c81fd1c5518fe1f6804d1c7a384c3cf8279213518e63e288bd105a1f044658847009a1014855844d0c8614dc70585c90dca457a2d1c2b30106137405a83ed0eee1e8c2d190731ca5168e2d182b30106139472e91d10f75168e04184dd016a0acc1f6877723c6131403882b30106139472e87bb061201340b380a90f8a22f441687c11196211c1d183ab0b461014855844d0c7218fc29b85c90baa232427b47a38566020c2728e5d0f760c2426e84e1098a01c40af804d00a61ca4391866121ba43cc709879f04fa1e8a879c08309ca1c8c27087290cc20acc72e80b507da1dd43bb8685188e190c90e50dd8566020c2728e5d0f760c2426e84c5016a01c41f6804d0eee059c05487c5117a20b43f5921f03fa190c85582552432394a3ddc2b30f7626b41f08e228f77020c272877b0efa1eec37d82b31cba137427084c5016a057c39487230eea1ddc33087bd05920b3c1258167215b430432190871c15092e6248071009a092c71e8e1304f21b948244c4986060c3470547bd809a014c70f8e0904f2190c62447bb816a0acc1f687770f7626b490047bb8566020c2728e5d09ba131405a807107da01343de91f1215a1eec31d8e231c1241ec18690ff21e61e923ddc2b31b161eec83d81af1af942b63bf877d00ee129425f877718411ef61598083098a02d403883ed02ce05943de85490f7618ec8378e228f770acc04184e51cba13742628d850f76360a3dec2b30106139472e84dd098a38a470987bb861a058a2a4c027080a129403f87bd0f7622f4466882d109237ca159c08307da0acc063854909e935362708e6a8a93020c15980c30176031c6c980c51c7e35241d480b907da014c3ba84490a92173c7318d4d0936379c25985e708e5398e18980b68a93020c26e85489a9b11243f984039ce63a0434284029a93364c31d8e2a8fe71ca439187752205152615980c7017603140418fc71ce638fc6c9863b23a638aa201c4490e521c8c3ba87771a9a3852159c08307da1dd42a4830707520acc23e8c6f09ba173c8568e63080644d473584f98ef61df43ba84cd22e24102201c7750106137424f840d18de397c6a483ed0b9e17541fe849b094211f42dc80710eda38448c686b9081238ec86e827903fa00b402680590f5e1ec43d988cb119a22f43f387f3104e212c12782b5055e109427c85f905a6))) (q (q (ReplayFast.packedGroup 6 0x101432190b8881305b404183ed089613142d1840909ea135c74045a3898a1dd42d191791d1a135c2699175235d168e26287750fe631bc7028e7a8897112c0b685a3036a01c402683ed0812410c05487c5117a20b436187a309e91b0e1f685d30a6e01346d290b28b47020c394872309c213947e38d4d21ba3852225c16d1c2a06d4038804d02da112c36190430152020c3bb85a31d02477c3ba8c6f089206d40388e7b145643b418891f294570fb451580b7062238aa515c15f0efe034c06c8d491bce069c0c48a2a8f731ca439183fd0cb2119a2d1c08307da1ca43918661235e43342d146c387da1dd418b86d922de3854715830b03fa36ba225c1b502da020c038804d0eea1ddc05a844b208602a43e088cb0f721ebc3f08e1518760ea47158d491b520b3416480271bfe006400e81f5059e09cc8d1821700fa04e41aa80ef030a045c6d945a381061ddc8ef8fae889706d40b68071009a137c2718e731c2a39ac202830b01521f1445e882d089e18dc73f416d82da112c26284c9099a131c2d190408897112c706816d01060fb46fe85a31cba1b0c879c7290e46112486e4dfd810601c427084e509ba394472e8e530c8610148558e5f105612564668836889705b41f6844b098a132426684c708124102225c16d07da125420490432196112a6f9c311016d112e1f685d30a6e102403881b5009a02a43e288bd105a36643e188cd106e1fd43e787c11196211c3d785cf0baa1dd47088e7109e21284225849b1cd1112e0418071089612948e28d8f0c76389a6ccc04d1b4912560da816d010601c402684e109ca137482180a90f821f0c3e288cb119a22f44238837105a12547088e131c3a101487f8df2892b01c40da804d01521f0c46688370fea1f3c3e088cb0f5e139427084dd010636647348495089612126ccc071036a013405487c5117a20b43e188cd0f9e1f0446587af01060fb46cc83a91bf747e40b94d9980e206d402680a90f8a22f44168faf2292190c6d490bb215609cc6fe416d810601c4026877502da36648b890f31cb2383472881b718de394c8c990431cba02a43e087c3119623343d788371bf6397a8c9c3ed0eea0c5c36c86dd22de18ac7118305232545c63ba84cb098e4262879c1b51b3205b4041807107da01343bb91a9208602a43e388a910ea46bc8798e19187617041d485db1c1237641888168a1e701c40da804d21e602a2881c36b04a943ce3e188cd0f9e1f0446587af036a020c038804d220645c41d48173000643ca8b8c77518de1f1c45488750f86233441b81b5010601c41f68faf22e217042eb91bb062247cc8b7848509d633f28ddd0ed1c5a121423484a31c4946be39487230eea1ddc738866119e630ec67c86bb075233f4713831122dd46a604183ed0eea1ddc18b86d90dba18ac8b791a923be38228d4c1b500e20c2c8c9c27d231b013405487c111961ebc02c800520b145be3ba87770592399e19f80b69b3305b40418071009a1dd405a84c51b32396472881b718de138c72990431cba02a43e087c3119623343dc88371cbe001c73391af1c45399e3ba87770c760b246c582cf094a020272fd1c5090a388c252863b1b1537ee026800722de01626ccc4c502da020c03883ed009a06d472f904301521f1c45488751bf6366473351719cea38bc242863b094a3652733c1b5098a38642e285c10a6e176c2eb8dd91c2e05444194d998eea020c3bd877d2206366467c845f19e61aec37a8cfc9b331f0c46688370f9e06d426280af010601c48208faf090a0ea425084a3094a05bc7338d99030a44160218094a2071f0446587af009a001c879c27d00b137ee05a80830e521c8c3ba87771c2239c43308c3b19f233cc1d486bb1c4e33f46d482c9067a37ec1398aa49cbf06d426280b500e21dd43bb84df09c639a4708830b01521f043e188cb119a1ee43e787f5106e125424280070906389c31d82c91b1e0b3c0404495861602bc03884a10946129472f8d8f0c76010c71391a9012d112e0da8071009a001c24180591c4e09cc6d48dfa82db020c3948723089205b43f98661089638348668e5c889711240b687f32086132403883ed009a1c8c3ba81b501521f1445e882d1b4a14dc225849f003e1252225c7c5117a20b43e188cd106e1c8c22487290cc2132404180710896481c879879f0c86121487fd1c5094a360e704863b1b0543ce3e288bd105a1324041872308921ca4330844b240e387431b8e8e8897112c6794da58892113422983fd080a3f2c3cf8e7882db112404187290e4605b472c8e0d036e369472e90dd8cc243363218cf29b4b13240418071009a137c72984051b4a42ac84dc6371cb53696415882d119a22f441b87c5090a02a425283050567362c31d8e2282db1324224807107da01340da82b32086139c05487c10f861f1446588cd117a1ebc3e7882d02da14dc84d88330272052402b80070052481c6dc86431b49426e04183ed210505b63e288bd105a1f0c46687cf0f82232c42387af036a02bc264808300e20fb40268775089a114c1fe80070022127402b817302da128409c83a9030a13c47d785d503aa190c0f58dd88f7f054409842b38f7e14dc159844907da014c419815108f120ce391837702691efe26f81b5016a1324038804d0eea1ddc63080a9060e0c2c8c98e09080a18ec164844d1b06) (ReplayFast.packedGroup 6 0x190c0018e5d22ca05ca513d1e11c6d1ef68218c490011092e3be80110eea02d43bb815f00521ef416482cd04020be41678021089201c402680a90f821f1446588bd0f5e211c4168a2718c2139c1258e1d1cf209e47034c618eea127425084b309e61b9489047bd88921c8c39486610ef61df437d87bd1c69289e705813f242a3932014c0b507da1ddc272802907c60ab2014c777016a0fb41f1802882db0fb405a877707ce0d9c705813f04e6429a014c4df016a0044038804d0eea1ddc0b68029059a08043d98e0d1c6e37e417f8279005646723d9c01100e201343bd877d0eea4184361c0a902c618ac2a4c6ff0dad05b626f80af016a0044038804d0eea465405487c102c6232c31588470dae1b7c2798dfd094238347298e37094a128c13c90491b164734727402989be02bc05a8011010601c41f6804d0eea387c7118e09060209e4054918d0f821f0c630862b1196233429b86d70f5e200c3e786df00b20ccc841802700520b3c6c290851b4d00461f6816d135a0c4c00884c50a921ecc6c69179144e397426986c2944f45e404183ed1a860fac73547b38a92131426784d50d8739ec73991350b9d152626284c9099a131c8b890410b9e462c89a8e68802305b418980110eee1b0a0b4c4e51cf500460088e5501061ddc8ef801122c605b202bc7771caa477c715401182da0c4c1f68057002206d40b48d808023152402b816d062601c41f6804d002246cc05487c11196211c3d98a271a9639641f58e509a970c4c4d6808307da1dd43bb8d430ba6173c85991351a960ea461a868507d639a26a5c5591c4d350e3ba87771cda38bc7468c6f075246dc73a4a27a316442473647b380e2013402b816d062600448d980a90f82232c42389ad01061dd45138daf0f65289e02b816d06260fb48c58d4b0bb605a46f1401180ae05b44d6808300e20fb40268a271b66427c05487c3119a20dc0088e231cba396441c85cf226a394a008c7c5117a20b43e188cd106e1f3c0b689ad010601c41f6804d1c0a174c2e78537226a11346a180112359381604180711d1a38bc82d88391ce936ce224816d062626b431c8db31cb118e61f6804d0ba6173c29b85d50c7136ce02987751c5e47f48cc8e74944f015c0b68313135a020c038804d0eea289c84f80a90f86233441b8daf1c46397441c91b51ca536be02b816d06260fb40b487c7115221d40b689ad01061ddc61d85c10752176c6ed4a2780ae05b4189808307da289c6a681691bbd35362dc8dfe944f05b418980570eea1b7431586d90dbe26b41f68169089201c402680530eea289c6a680a92332058a515c42708e9289e8c4917e80af05b418983ed0eee0f8c02b4839880a47122a4c16d07da0c4c83741718eee30ea02bc05702e206d415684e11ca105c602b816d135a05c404187750a921ece7118e511cba31bc8ec454982da26b40b8909f00e2013405487c7115221d43e188cd0f9e015c057808307da1ddc0b091df03d738bc2708e2682c326b403887770b8a30ec2e08537075217542ed85d71bb638b40a8813103d6037471c405782e205b418989ad010601c41f6804d0eea1ddc51581b51b020ab47118e5d09ba394c20286851cbe30d441c8161117a152451387b31b16067c6d58029027a015a515c16d135a05c484f808300e201340548a2b0f86233441b8daf1cb2397426e8e53080a397a6d7c16d135a05c484f8071009a02a43e188cd0fea1f3c3e088cb0f5e28ac0578313010636bc1d481730006003c02c82af04de45b26d7c9ad1c5e13746a1c7c5117a20b44d68faf237238a2515c17102da01c45158e5d1a8618c472d4d43809a02a43e288bd105a1f0446587af2176481c14383fd000e0ffc6fc80571c9e07fc024813d004603846d54a2b80e2013405484490b72139c041877723be1f1c454887502da020c2e2853b1a8505c60b689ad01061ddc27284e3055a05c4438ce5123be389a156c1b5036e39620b8c4e502da26b4038804d1b5e02a45158071009a36bc05484df09ca05b418989ad01060fb43ba8dff1a9a05c41838e53080a21c436b86df1cb60a4c6d988cb10521f3441a844d091614dc29c82ad1cae05cc0a880dd026136ce02687af108e016c02c84f7027204f401385d51b56362c0cf8fee90e31014183808300e2013431590ab1cb620a44158293119623343d787cf106e01642458003055a05ca0b8c16d135a01c40268daf0152020c2728dff1a9a137c057831307da1dd471181711b661b5c36f88710baa175c716815103e121c627b8847119621c42e04dff8efe1dec0e785db0bda339a6d9c9ad009a18ac8558e3110520a4c46587af00b601640a08147027a0094013802d1a9a38b46d38d851c4a067c2958fd49b5f137c272816d062626b40418071009a1dd43e087c302c6232c466862b0f5e211c3e786d723621b7c2798daf1cb238bc74483a9052605cc00180589b5f12843ba84df02c618ac36b80af010636cc6fe8e531cb612941498daf1b1537f604191e09b6712843ba84df02c618ac36b80af010601c471181711c6212941498d851b5f2a9419e80969a9b377c1838dda945739641838e2e82c71f1445e882d0f8623343e790ab240e058c72947a38eee0c54361c3ed07c505b61f6907902d9168e8bb80a888130c14828416d82da102472a44f59cba43cc706444b9cba)) (q (ReplayFast.packedGroup 6 0xc09f879d051a2a9209fd0870007000c72a8dfd001204fc4d683ef1c4504fe00180830e463954014c377234d002600180111c7d000e008877b0efa000c26284c9098e13e437f84c922e20fb486584c7099213348208775098a1b5439487230cb9000e00880830ef61df400186fb02c20f84004879d154600a4008800302c20f84004879d21ce1ef403883ed009a382c09f80a9036e432c722413f87da01343ba87770f8a22f43f581631c3e0c6c16683e7027e07d41b382730499058e3ba8c6f1c7a020c3428e7715410586008877b0efa000c37d808302c6092c0018161135a427c038804d010600a4008877b0efa1bec0b18641036a02a43e188cd0fea1f3c3e088cb0f5e057c361416182c2058c008877b0efa000c37d802901060fb40b6816f21460ab20b7c00302c600443bd877d0df6020c630800302c600443bd877d0df6020c1258003208601c402680a90f82232c3d781631c3a09e402c80050c7d05860b180110ef61df400186fb0052020c0b789ad213e19040da81608c831dd472e8e511c461b946378d4a82c301c402680a90f8e22a443a87c3119a1f3c4d680af00221dec3be80030df600a404183ed0c8213840b08d428d8738d48b28c488c831ddc7388e270dca0ea461b416f82c600443bd877d00061bec014808302da13841568775010600a400180110ef61df437d816302da31bc82180b500e201343bb816f1cba383472986e504f233d48248685059e0b24711416f8106000c008877b0efa1bec05a87750eee05bc16681f50c7e092c70e463f80e2013405487c5117a1fac0418279049a0d9c8d3416f80e2013405487c3119a1fd43e787c111961ebc008877b0efa000c37d80830c7d05b61258e7082c700443bd877d00061bec01480830eea38dc71d8e4d144e31bc4d68e3d02da1904722816302dd19061f690a282df06d4038804d061e02a43e4887711561f1c45488750f86233441b80030106171429b85c10d8a13ac3dc848482db00444d68e0b05520c3c0da808300e201343ba8777016a0b3409f81f504e641640b1ccf90d7633f2001d087005200440418777000626b43dd84e310e1000e014816307da05b400181b5055a428c72840038052058c0b68011010601c40268775000639447068c6f150a09e417f8e531c4602a40fe87c32302233436e86d50f9e20dc05686df20920b3c16a82d11b1637e40208097012612840c28489055605ba001c02902c601c4026830101521f043e188cb119a1ebc3e787f500060ea43614003802200a40b1830102da2a14001416d8022020c038804d0eea1ddc05a84e509c60ab47088e51061609e405487c5117a1fac0b6862b0dae1b7c82482cf234e0b241b390511c4d05b6708804d1c8219020b1c01100e21dec3be87751c6e38ec0da84e3150a462c70f8e0b20c207f48c086ff0da900a600880830e521c8c3bd877d0892058c37d802907c20024330824b219a382a014c0110ef61df40b186fb010605b44d68a27005206d4630402982c605b44d6909f01060044513802900e201343ba80a90f821f0c46588cd108e20dc3d98e5d1c461b9441c84f31b46394a3d9c16302da26b484f8071009a02a43e188cd0fea1f3c3e088cb0f5e020c008877b0efa1bec513863f8c7e0ea4624416d80221dec3be81630df600a40418071009a410c0b680a9036a39741258e3682db410c3bd877d0df61f043e288cb117a1ebc41687eb1b3205b4125853707da013470e827900b2016c0028139049a0d9c09a416d88921c8c39486611c1643347264163805200443bd877d0eea058c19190f482c7004401487bb07da058c0da82ad0ba6173c29b85d52121058e008807107da01340b1919501521f043e187c51196233445e87af0f9e1fd441687eb02da1b0c1d48e0d04f2414402c805b06ce001c09c844d0a6e04d2361c0110ef61df437f8c4882db01c40268011232a02a43e288bd105a1f0c46687cf0f82232c3d782a901060fb48aa8dfa82c700440b6816320c20bfc706416382da00a4038804d0eea02a400191ed063a467c0b1400380e2013405487c5117a1fac3e188cd0f9e1f0446587af01063824711827900b2000c002817307a609320b6c0111c6e387c8f6831d0f6500a600880830ef61df43ba8029135a05b41f086fb144e1b0c0da82ad1cba388c26e86e51a97394c3428cf48d87020c0088029135a05b41f0877b0efa1bec513909f00e2013405487c10f86232c46687af0f9e1fd43618c49075231861258e5c9893020c038804d0eee05cc61b8003001e016419682ae944f1ddc8aa8c3a8d871dec3be86fb1c3e18fe71a824b8dca33f20b6c029016a0fb43bb84e502da41cc156416d816a0fb43bb83e309be02d40088071009a1dec3be877502da4654361416d89be00a44d680b5002201c4026877b0efa1dd47118e1f06021b0a014c4490022020c0af87290e461dec3be877500521bec33087bd049606d40db8e5d19fa1b9471b8e0b1c8a05b432184dd19da1a1431f416d816a0134705813f02da190c139908a8497004401487bd0ef61df437d80b5010601c41f6804d0eee02a412587c5117a1fac51383e700121e741b390e91c162a8e372828d1545289e00880290f7a092c15480110f7a020c5138c4923c23832624c071009a02a43e188cd0f9e1f0446587af0106057c13c918d00b2) (ReplayFast.packedGroup 6 0x1fac272800f04de0f847068e51213639021f0c367234e48142d0836b1c31003e26284e3213a02a43e188cd0fea1f3c3e088cb108e1394057831706960d0c36f82cf001e0ea472a8ddf22fe3962050c4c509c6427405487c5117a1fac0508dbf1b9207f43e4825481431314271909d01521f1445e87eb0f8623343fa87cf09ca1c8c1bb80a104de41447068e1323923862050c4e3213a1394057831706860b3c00783a91c1a394472d81fd0c6e0952007c2af001e07f40b98e130b42386202dc7c7115221d43e188cd0f9e13147118e291b8238ac7178ddb0b42176c2df80158a6e420a001c77707da0054836801507da1dd43bb83e120ba005400183ed0eee016c8388dc080b7016c0018dc31b7e09e43ba83e118de372423e80a1014a02740518015009a13e48269035211639021f0d055002a0fb43bb9071002a0fb43bb9115080d016e05080a5013a028c00a800307da41ec02d90551b7e36ec0d98dd1219637241b1904d080e190c2cf436389ca1fca050c0150f6602841f6907c814302841f687750eee0d8c0c1801f093e02d421143638142016c3ba8c6f002a000c02687290e4636fc6e48dc304f20bfc1b1904d0f3a198426b8643212e2384875405b802a000c1f6804d0eee0c5483d83e706ce41546df8dbb04fa050402d87af11961f9c8838305061a37048f68dd4814300541f6877720da1ecc1f09055002a02840018dcb1b7e0bfc1828dc31b8241ec6d4863b20a636ec6de8d77059e37340a0802b234612948a744f98eee0fb488a801487c341541f044238eee0fb41f1801487c30f8400a83d10006370c6e58dbf0846134c3e5442384f2000c6e58075002a0fb40268777015243ac3e284071b8222f419187eb219e0f9a1f0c7a3002b000c00a912686df13943dd436d898a133c8c58e5086c71dd4637800307da013426f91ed1f96007c20690311b8e370c6e48dbf1b8200b4062827900b21ebc46587e70f9239020bfc04d027204bc1b391010499058671e8e1f0d0a393200ac01520aa05820b6d1951bee387a0b0c00322390056001912702da0fb43bf877d0eea05fc00a89ad062613e4203849b093e485c731401582fe000c1f687750eee00540b08c6f093e372400f818282c300540b6904302fe4154001836307da01343ba87771b9237546df8dcb080e01d42698da90c760c44164916f07d636f46bb80b702de07dc13980bb0676416435d8ac4802b05b4821817f00060fb402687750eee05842e9853707c211f424d849f0942008400f83fd081a40c46e38dd51b7e40d401684d708aa20a441588311196233443b88250f361fbc2128423147e000c1b185f71a8201343b690891b8207f472090e9002a0a04139836f06da140483143e182fe0fb40b085d30a6e05b48219055089242f4001804d1baa36fc6e584070c8610146d484551b7a20c40fb827310ee1fbc12741618e4605b439484490cc2410c0bf800307da01343ba816f02c211f424f801f07fa40c46ea903509ae113c476882d117a1f143d980a882c30f840b6800302de410c82a80c7089242f40018dd51b7e372c321816089f31dfc3bb8640880f000c8e5417f82fe0f8600184f882ff05b4001817f07c205bc20389ad230a18e2341c45f09cd101e001817f07c205bc0b690430c710f8605a800306c60fb420383eb09ba0f843428e688c73415406384c5016a000c1b1804d0eea1ddc6e48dd518de44446e58da90c760b2403a8dbd1aee0b3c054802b094a431c040417f82da41540bf439f9c6a190c704417f818e13140018363009a1db46a08dd5061e05fc4d690891b82444434184dd02de374405487c10f8a1f1c46588bd1152211c41688751bc2483c2e2839f074a470a0bfc0031baa0c3c22480c7098a0d8c39487230cc236fc321859f222213740bf8cf28b3f000c0268da90c7636f46bb82730f3105fe0018dd51b7e190c22487230e52198418780c7098a01340b784e71ba223b405487c10f8a232c45e8847105a167a0b6c7bd062e000c1f6877f0eee05b43dc816d062e0fb431c817f0fe61b0c1f5917082ff1dd418b86d900060fb48c58e631b9203641a0833f02fd1b0e3ba831702da1b6436e862b0f66000c1f6804d0fe60fac8b7816f20aa36fc6e9830b0502425a31cc775062e1b643d9844909921fcc31c800302de26b436f87b307da013473180d906820cfc0bf8dd122b236ea0b6c0030d8605b427c46c38006138c3d2416d8006137c361905500ea20e44d6800309ca05bc26280af0f660c5c193804d0eea3704183816d02c202a425084a3094a18ac3e08dc71aee1b5c4658043012e1ebc19e8dd32286450414580589073000c26f86c320aa20e2438c30b1c1120e600184e502de13143d98dbf061605843e4c6371ba51ef600191268f733734320d06b0306038c32080b68f67000c1f680c30176031c6f38d9320fe37323d2d0551b911b0e82a8dca8c83034c06c81aa8c7f255c3d744f9a0aa37321f0c00307da1dd43bb8dc91c4e42a40c1416f837241546e8416d80ea01343ba8161015218ac3e086d711961b7c8fa4161809a01d43d290aa8007000c06280c71c7e058400180c70186351a0b1ce0d1cba1ca439187750cc239443218cec82c3000c06380bb018a38fc72a8dfd1a9104fe8a391a681071dd484c401187e637c2004d0a11c99000e00880830012))))) (q (q (q (ReplayFast.packedGroup 6 0x286391800f01661fcc394866103960ddc8d385a11c320dac0b8405780624322007c0030efe1df4007863b0622015c0508dcb1aa636fc6ea8d7701ae02dc0b7845f1b9a12fc6e984a50c6631ea0b7c72300ae1ca433080a11baa36fc6e58dc5001e18ec3bf877d06ee12fc1b583628143015c00783110ef61df40508e5d02de11241f590e11caa1bd472d86e119f905be0508e0d00ae397472886430e461ca433080031abe003c15482b31ca61ddc3ba8311059a007431d877f0efa0ddc09784bf1caa052c0a784a50352367c50c40a180e2015c3bb800f0eea0c4416482cf0c7636a40da816f000602846b1416f801e1ddc3ba8311059a05bc1f5801d0c761dfc3918377025e052c0a781a91b3e0f8450140a1800635b42698d59009e02820b7c1b500e205ba1b1c63b05520d8c2258d83080638521b1c77506c62fa2225c6431cd6363c201c4a5178d0d8e6048481178505c62d08e8d21ae30320b7c72300ae42f484e8777001e1dd418882cd003a0b24167863b1b520aa43bf877d02de12fc0b880d7016e0ddc09781370296054c0a785c70352367c501836b1b06385c70a8dd90bba2854252920482df015c3bb800f0eea0c44166816f0e461ca433080031ab235b46b08fb92199015e3bb800f0eea0c44166800306c61394271805702de354a02bc00f06c6138c27287770eea0c44166800300ae05bc6af43638eea0c448b786d880af01c402b8775001e0c443bb82c9059e0b3431d8da9213a0d8c897816f02e10ab62528c6482e3000c0508d6282df0074391872b06ee04bc09b81530abd02860018d591aca355c6a7830b006212940608083a2ba0202007c7290e461dd43bb800f00ae472c0da82ad1ca638347118e5d21961a143308e5102c6190c0b38c4680af015c6e2847f02dd015e23f82ac802b138c05b400fa1121dfc3bd8015001e472c050805701ae100c8658083029e14042a781708107422400a800f2396015c20190cb0892020c72990e11cba1a1472c8ddf0efe1dec3ba85ed1caa176c6714083a19611248e583a90896474c90680828897432c22491cf23c1100e05080d70efe1c7439487230ef61df43ba872b0cc213d40a785010a6e07c47f284850baa061485f855f1f7616e4311847106ee1bd4097801f01ba038429784470942100c1d48e531c1a39742258e54880742f484e840302d61f443e788bd119a20b44248da509de39bc3708e7089eb1dfc3bd859f1ca6394427a85a108ba39622cfc3a923ee1dfc3bd81eb08bb173c85685d283d70ea43ba8777232207ac7464057801e005405080570a0211740508501029e02bc2cf85c703e1112e72d90d70d0a1b846964057802a003c262805b2112015c865909d0896394c7098e6907da39e405487c5117a1fac90290e88897003c84480150142015c865909d0b72131402d85c11c1a39441cf844a8b830ea42e08403880643522e0c3a9213a474c26280af0e4638746f881fd019602a43e188cd0f9e1fd415782cf208e05ac06e80df1b72052c1bb812e80af015c7298e750752483202bc77b0efe17b402b8e5923a63a3202bc7750b42015c8f08ddf1cba176c3428ce28b3f167c72983a923ed167e2cf8e591d1a0ea43428e0e8b3f16848f081630d0a3972050c0030e521c8c3ba87771ab2357c6b18d6d07521a1461a8fb92196198440c8d60801f0c5c00780d9016e003c06c80030e461cac27284e30142167c6a940a189c6139400780d900061c8c39585c10142167c6b445c181b2000c391872b1ac6167e280855f090b053c2c081f08143131400780d9002a42242d08485119a21cc050814f0a0214dc2df85d503e114060a78832890b168427184e5098a03643bf877b106e02840a781eb1caa394420284850946393c23781718bd207c2050c5a100061ddc8ef8d5e801f0c5c02d8003001e354c6e68dbb01ae0282007c015001e05c43f944f984fe032c82c4171a1960c5c001817102d23ee20b8c317000605c41d48d5f02d3035c05b400f802a016c272800f073e0fb40f58deb019605a21f6ce73019637921cfce550196377a0f5c5a123c100a60018d550196359200ac05b2112000c6ad8e291b82382402780291c6a134c00a814f03d60fb405484f92196174c7138e2b0a6e10141cf80c108aa3614418803721de21dc7dd826f0fde436c6fa44f99b8238a471184239c5e101e2d0813e87db38a471a84d31c12013c3e287c7117a22a4416887507da108c71743ed8006356c0a78e291c6a134c6e085a107da17042e289910ad611b471641eb9c6a382471187290e461dec3be84070b72432c0f586611c560e7c1bb86f51c620dac3708c0a880f000c6ad814f1c5e0fb422e883287db1ca43918e270cc20e7c8df40159c5200a471a84d31c12013c6e0805b2112376c00a83ed1c6a134c704804f0f8a22f441684070847432c2e98e270a6e10141cf8454880f38d42698e2f0b42476a00acddb1c5238d42698e09009e016c00a83ed8152032c71540159c6a134c704804f0f8a22f4416801503d610141cf844e802b1f1c45488750f8623343e784d31c46168400a85c48053000c6ad80d7062e02dc7148dc11c461c8c2728e2f0b4200a2050c0cb001e02da02dc05b060e0c14706405b90e2388a007c4e3213a139426290890152016c050800f22363712007c4c509c6427405487c5117a) (q (ReplayFast.packedGroup 6 0x393a014c00906261dd409f84e50dba18ac36c86df001e26b484481b5005238a473983ed1cd20c1c02884c901521f043e288cb117a211c41684f72342114a014c1b500120c4c3ba813f09ca1b74315800f135a422401480d709ca072c731416f899e442a014c0031ab600a46b28d61060e131c0288405217104fe09f8e531cb2168472c8ddf1bfe395209fc13f07e2379209fc009135a463c2d091e107e2376a06fc7a10569020e3bd877f0bda1ddc0288e271cda39ac6f183a90bb623a2007c4e323150026004800f223d002600780030ef61df403880091abe394c7068e37009e0bfc041816f1cba449409f81c11caa1bec06686e50496037c1f0424b9cba3834394872321961984728824b0c86059c860416f8e521c8c3bd877d0eea04fc0e084e521960ab209fc72306ee04fa0b5cbed070633ea09fc0031abe03543bf877b037a053c09a81f1090a17a2041c009001e445a02bc31d0db90026038800f000606d48308057001205ac0e080831ac6384c71e8e791ce6013c26680cd0dca02a406fc7c11196211c0a780d522be07c2041c00f01060fbc154877d0efe1c8c3b68e0b1a8a0ddc09f836b11de0fa4240877911ae22d43ff8bc7097e01dc16f8777177e037c5744083801e015c1f7808282d7003c908800f02d5002600781eb0012072c0b740dfa34e05945018091178d002600781eb001e015c1f7877b20c206d4038877f1c16002472684071c8a037c22e42af809e440a06fc04f09c238fc71d82b3080a190c85b40838eea1ddc0b0915518a5015e007808300ae4842041c77d001e1dd4041831d0ef6037a02bc77d001e1dd4041831d0eee0b24166820105f2015c06880b709ca05ae1f7816a80af003c0f5877b001e1df43ba8083063a015c06fc0b321e9015e3be8775063a1ddc16482cd04020be400180df09ca02dc067805683d747fc71e40838eea020c05980b10db2003c8c14083801e020c90841718f8e02a20b7c00f01bf05ac06f813e82d7101c72240df8b420fcc6f5405780ae3572041c00f01060fbc7054083801e020c027816f01be13942e785e702e205ac0f582ae87c3131c86f42af806e03543bf87290e461dec3be8775012e12e423582ad8dfe197436a41eb83fa0ea4027906100e21c74391877b0eee0b3c15787f706ee1d9c45e836b0fd641441ca8bbc82d713942e9853720c206d40388e1f1c5603340b5417189ca174c29b85cf0baa16e402790610efe1df43ba877705ea12fc0b883a903d638fc6c982d515ea2bbc2408aea83d7013c0da8071098e07ac6c380cd01521f1445e913120ad07ae263804f036a01c406084a51f8505c627285d30a6e41840da80711c3e361471580bf02d7131c05490cb0f8a389c45e913081bf013c83081b502e2108c1d481fd080e39ec26380d500e2391406680a90f8623343e787f5055e0b3c8619113030a36dc06f816a82e31dfc3be877705ea12fc0b883a9055a07ac71f8e7b05aa168457742ad880e36520f5c777094a2bac60d82d50b4239120b8cd851c5e38ac2d082ac82df003c04190610efe1dec0b78171009e06d403880a1075207f41b187c3119a1fd415782cf03d50d8e1598e3f1bce39ec064916a8567131c05480cd019637720f5c037019e1dfc391877d0e56430c04b81a5097203840a5846f08d642020b7c77b001e1dfc3be84bf034e05bc0b8c4e508b905be3be82f50efe1dec3bb85ed01420ea40b785a1140e306c6188aef00f6075c6be40a1a38e387a041d061036a01c40018d591aca356c6ae804f019a131c1d481fd01521f0c46687cf0fea0abc16782d505a2353c6ab80410106444c0688d510126037c0c2816a8107000c02bc3f31aa9003e3ba8777001e02c40d680571b8a372c6df8075009e0c2c05091cb1baa36a431d82c909a636f46bb82cf006205c404180c11b9905c62528dcc814336fc185804f1b9601d40d680b301621dd43bb86dd1ba6373431584c702e236a431d82cd1b7a35dc0fa8275014105c66e58dcd098e02c405987750dba18ac6e98dbf035a05c406581bd1b7505c6185804f04fe425a050c0c120b1015e02b8e55001e028422481bd039641a46ef90e11a99015e02b800f0efe06f48a38de502e20ea4714863b1b22069c0c49205140505c63bb9205177d058e2528c6c80af003c0e581bd00ae0284224877f0efa451c0b8863b097e069c1f0816282e307ac0b84057814201c400780b301621dd436c86df00ae384c027830b1ce611240d681bd039637941f68e7522e244a20b1d1a702c60594501405b8b2e17c202bc00f01661dd405886d9014202ac3bf871d0e521c8c3be8777037a072c02d8da90c760b241668623034e0cf400c805700da0ddc0a5846b234e367c2d08a391d12380c3098e6480af01c40018d591a9e35a46b28d550052355c027830b09a2129402b405b801e072c0de80a1089201c402d914702e2472470c81fd009e072c0de80b101661dd436e862b035a452c6f58e7b09f23a220b8c77b0efe17b47158ddb1b5a38bc2ed8ce682df1ddc6ca8deb1cf606242528a0482c71dd43bb8bb9176e12045da40a1801e02847298e0d01661fcc72e8e510c861c8c39486610efe06f48348ddf0b42058c3428e23056618ec0c481a71449028600780a101661fcc73c879f0e461ca4330877f037a47dc67983a902ca38a451e863b034d) (ReplayFast.packedGroup 6 0x72483348418f9a1a8241ec3230029201617e8805056120e6353878c906f3fac1264835803a407412248338f1e3f3a416c0d502aa4252414c69f0f86177a413c7b90d3d2096040905f0f6a0162411c1391c352086857844e9037438c02c4819809e41622d1c04f0b45205e028908a902b04247e04161809e0582407c4cb22fd20363bb8ff68d1f1ce47e84059809a016202ac04d00a91a363b7868c8d171dbc34746898ede1a2a30cc76f0d1116963b885a4849b1ccc30c4081809e0932037c06f01010ac603982b082e701c40b9445180a21142227c051089d01f6037807c890f01d4243444d80a2113222ac05108a9114e028845284a3013c1284255809e0952127c04f049d094e0278252891301d4244407f80de01fa400c4eb09550d7e39b835e8a3f1cd428f451d8e6a147228dc7350a350ad603982b4891701d424543ad8ee60eb22d4c7710b51169e3b885a687631dcc1d843af8ee60eba28cc7350a311ffe1e48f968fef0f1c7c2461b8e66186a30ac7330c29185e399861685671ce415947f5918a22e23f9c8c5111d1fbe46288608fd72314442469d91a61a723f3c8d310811f6646987d88fcb22f444a47e3917a203a3efc8cb20711f7646588a48f9f232c41a47cd904620823e5c82310291f26411880c8f8f208c40047c590461f7a3e1c87f10f91f0643f886c8f7b21fc42c47b990fe21123d9c87f0fb91e9645a88a08f4722d444847a1916a210a3cfc8b5110d1e6e46e889a8f33206c4564779903622623b6c81b109d1dae43b88aa8ecf21dc44b476590ee1f923b1c8a910e91c7645488628e33233441346c3919a1f8a350c8db0ef11a7e46c87788d3b23443bc469b919e1de234cc8d70ef1190646a87788c7722ec38c4409809e102231cc5b3201518a6067803700d9189e3b8913c8c4b1d3c81246238b66403a310c7390ed5179e39c8fd88b8b1cec31145c18eea1a6a297c73d0a5d167e3ba869e8a931cec31045358e7618a2299c73b0c4914c639d86268a5b1cf429a45018e7a14c227cc73d0a5913d639e853289df1dd434e44858eea1a82241c7750d310d9639f836488ff1ce43b243b98eee0ee21dac777076902a623e80a886c31cfc1b04003800635a222ec0031acd112e0018d628847000c6ae44078006356a201c0031aa90fb60018d4e87d7000c6af43e9800635aa1f0c1bd0292419a1cfc60b00450dbe3ca878c86db22d43ff4363837a053c09742b38b0e1d443b1416f8d6a12e20b6c1c10ba5058618581b5075241441ec87eb117a205a054d04f00110286213841c8107206c41e402980763eea008c8cb0f99002682a8008801f007c22340098022447c0088dcb001226b48e5800f1b92101426783211b8a370418380031aa6422438e87230ef60a6406b8dcd1ba600a46dd816f010636f401b806d02b605546e7876706c2366c3af828906ba29aa014c0510eea06c406580a90f821f1446588bd108e20b4227862b0dae1b7436f84e522fe3742008c009135a000c38e87230ef61df400880a11abe394c71181611c6e05b414b87651bf20bcc1b082d1055a168472c836f1cba1a1401442ad95a60e3458d416d8142004400183631abd05860018d5f01aa26b438e87230ef61df414c816f06da37e417b803700da056c0aa8e570ece0d846d5835d1cb60a243af8a6a814300244d6871d0e461dec3be80a102da0ea41cf82b3052e1d9490882ad0dfe0dbc1f787750eee39240b08e4d1c7e1b8462742ad8e3a0d841d483ef1c8a1684156439f80220acc1b1cfe5217e4432159c0a100060fbc6ae416d801226b405083ef1c3d02860088009135a1df4050816d05660a640b7836d06c60bda1b6c29901b23f8a159c3a90006358c8e88d6c82db004400489ad0006356c14c83630012004400189ad1ab605bc14c80d906261df415940a18022002400180a106da358a050c009002202840b6836d8532020c1b1c03722190ace17b834281070a6406c8313135a1df40b782f7068e020c00c8267211a092e0de80b683d70084223416f853200ec886416d8752003c0b780d900061c74391877b1ac207ac202824b052a1d941b0816d055b1ddc61c838d16a5092e00780031ac235ac02883a9060e036418989ad21121c74394877d0eea1ddc1a1913f059e355c31181f9229a1fdc45e882d089e18ac36e84e51f722a0c3338c3283d7000c6b280d90efe1df43bb8d4f097e129460d816d9f7207042728e628143002400889ad00061dfc3be8d5b1c56028401c803b006e42fc81b803d1b4e37d425f8d851c4a12940c58e310c26285a050c003135a356c041c299221900a672e89ad1c4638dc0018d5f0ef61df43ba82970dee396c6fc82f30dc60b445974011802200a488b4011805207ac0048029010602841d491d10022393209fc1ff048102864d680a081070024007832100521dec0da89ad02da42243be87750f761394050808306c61f0c3e288cd117a1f3c3fa882d090615244d6800f010618ac0b7844f1cda39ac6f185a11a9900a609f80090052000c1258d5e827f04fc0018d63001200a4125413f8052002409f824b8ef61df437a80d705320c4c1a5413f935a000c6b691d31ab500a609f80090626000c3ba84e5001e1b6436e86df0c5600a46af8e531bbe0db472a839f1ca20144202844f1052232c42384f709e617742518e5708de))) (q (q (ReplayFast.packedGroup 6 0x197e2fa86148cb7197c392865a9feb1ad404884c29433004c0028a189fdf1aac2a44fe989fa1462502c3ff14093f962fe865c9fc707dc41588310d86417c3b3821b04a20df433d46978d2a1a5c32b4fd985fe206240bc817049d3f56396820a9fa30edc1664fc783ee3f0e186824e9037206c4254fc1803600847ca85009f771b4c30286569f7302bc05686dc9f5f103424b4f97a04e09927c2c0931f6a025a0b9c5a102e53dee0dc830f07b13c16068819901253c0e2868ebd88361cba744c14902611bf618282548df31be43c186fc9d0303a42ab81369cff0e4c1c58a6a92a30e5c4a84e7b83ca399a73cc6990f4a186273bc8130f82169a73ac7a510d5287673a8e7711ea03cc50e4e7781de03d44b74e75926e27ac0788b68929b2534332894a9ce7230444186149c9f01ec1e78e4e9ce31d0c3b04e6f8a0e39b63ac872e9cd7163c8144e698bee1852733c5af0bd914563898515049939963c581a7034a00fc04b4e5f8bfa152272ec7590abd396608083649caf03ec0f44827904e200272ac6bb0bf21862729c6b501220bd2728c42b087a008a727c195200a1472007c017001d3936021809a9c8b1fac45848cf919e0162720c06b054d38fe3a585f9116d38f62fa8733116d354e20f8d52905313ac4144e3b9b92178271ccd6d1b4535ae2ca888c8b07160c6b54e378f7a146271ac4811f1138c62da84be9c5f16442974e2d80d6162423084769c57041c0d445798b5615e46a64e2989a61b143b5912a83271a843e281929c4f17dc30b4e258ae2388e27f851a9c3f13f42b3851a90bb217428d4e1d8f92216a70cc5b90b4d22ce45986989c2f1a643cf86149c2b1e943444a25899e289261ccc390d110eb63b983c10759384e3d5851a99db33b43204e119ada1462707c7310ec22304441869d0e1a185a706c18b1d79382e18c820504cd382614a8fe29c0f0c4c0ff829504cd0eb6155869b10220eb2702c2090e5d380e3978209077537fe7c485690b7637f643388790bc137ee03982fd225537e603a84d10fbd37de18581b919dd37d608483649be3155c20a84668b87175c2e14deb9bd6175c2ee8f049bd73dec2ed8f029bcf034c17380969bcb03640df80b69bc703640e080b69bc30c441728ddf84020b126eec01f1b823e5408c4ddb81aa00ec0364dd988b2008a577c5af0af2141c5774dd58bee09326e9c4a509463aaa6e8c4850d4e125a6e7c0d11d6118fe264863f08a5236634288d89b9b194c1364dcb8d0a121a6e4c7c30d3d371e18d80b69b8b1a9c2e04dc38092008a6e0c6071b7f1d5c3974dbd815e02b436c4dbb81120bd26dcc5310d621acc04d42b185fa07e416882b09b6f135c318844e9b67070c07381369b5f0ecc2824dad85520ed21a6c0d3012d0d161a680ad068936ae2da8091035536a66d48dab14d619c45d04dab8cea19bc5314da9975e29a43398b9e9b4f0f145ac46218b3218826d2c5f50c2d368e27e85630a35367e33987609b3716ac27c4d998ea604863c7847e8237048400b811a9b2b1f6443c4d93886614b26c8c4f91b1f1cb42a44d8d86360f926c5c6a30f19361e27c8d858e4e22326c1c7eb113d36063c7878c9afb1aac37f4d778d321ea43774d6d8f7a1a7a6b5c751111935a63c8888c9acf214c44186150e2614626b2c4fd10a614626b1c23706c91a3634d879b0d19358628385009abf10e42964d5d84620d926adc0d90bd207047f04d598f261e326abc7930be13556035815c9aa7215428c4d518d32353e3d2868a9a9b141c2974d4b8b1613e26a4c43f0a61351e11b83609a8b0af41dd4d438bfe120a6a0c06b08f534b643c85de99eb10e47fd4ced90aa146a636c435098531863e286a08e331c644244c49822213d2623c6030c02008a61cc79b0d3530de19b8e66986b1c6c3c641e583ca077405b4c3381ea064a618c23106c1306e2c585e886a31a6c1a888110761302689b876097d30af41da4bbd86a20ec25dbc31d176b08041634b539186227a0c8c1d703212cbe2fb868a95df044c2974aa589fe16a2551c31b0766448a550c04f106242d482f8cef0016093a542c07509a61f7a3d1c017047918ee32387a30c752a0e1d483d8947f126c24f840d03e5289e86c882a944b101450cc44f0c7f18fc02c4a17831a01f250ac6050905281e2d781aa940b00b4227863f232d26b601b809486c7039c1b1417b8386039c0bd48ef8d6a1302474c6e10c621b022f7c5970bd717bc3c285ea91c318840f748dd8e5e3fa40118601048901be09781370a960572019c0c1006612a403748db8ebe19f246cc2d103f220121cfc60d073d235e324864f0e5d235618a834891a7105c20a872e91a3458422640df80e60c1c1d480de919f419412748cd9042093a439c87304a1232e2708466918b072405b48bd8f6e1db427b48bb839604ba45cc6a70b3d22d600b806c915b17fc2a448ab862e0d0a454c36b081122962d8878c91430eec1f1489ba03a090a447c315111d21d60e6887491330d8409048978af6141c814489587fe1132448c6cb016d223e14d913e910f038409b4885849e21fe009844e90fb0dcc397487785fe18cc37186c090eb0c8c7ef4873a15e114a438c6a30b3d01fe254807e90db0bfc31986e31fea093a431c3230db5218607e821f004521662cf85ff0c1a0912427c40b08cd21161ff844e9087) (ReplayFast.packedGroup 6 0x1e246cf85170e6e26ec1ee8ed30fad145e154847d0a2d3b5e1bc8bcc9da70f146da8379071229da6cfc49f0832106c3bb91769a0b11d42cd806c9867127c20682e7098527a624f840d083615244f482e922d9299e1bc8bd093d311f41c7917505f20adc04480b7055226ec1ee89e90e6e44d41e2913693d32eb489290db055245c24f2c1d71c7526ee15c82b71fa122fe8b789e890b7033490147d787120e3455f4517a24a432c28b8db517420e545314517879227c41ca89ba871f127c00f840d08361ddc154847d02be05f40dd8c3305ce0b9419e8a3f0a6245e445f87370a620aa43eb838f21ce43fa1c7c7d70e6e007c00d811f05520f146da8517154e0e3c6824517878a145c76d47d7803e006c08f9109078a3b5c88f85178a2e03d40eb885b031e3b4c76e86130fad22fe00f801b023e103420d841908fa449426187890e5e1d04533917113ce27944f489f113d622fc4dd4a6796da2e245c98a67173a2eac45fcaa50a2e22fc6cf438593e226ec1c289e0a2f3127c20d84190e721e3c8bbc72f0e9e015c37a4c33986645b28bac78f0dfd45b624f840d22d945c61e49100a2df0f246da8b8517222e846dc8b769b031ce46c0516d898644c63c286fea1c327945b38b7116c636e60eb8dfe9a9f439c8704c33893e057c00d840d08360aa423e807705d236e46a79131218e1e3c1e287371b6a32ac3eb8c331db51f5e3eb8865154a0e34674514b8f2617b2898d14b218d353e15490c70f1e44945d6913121ce0f244f389eb154a17dc6a7886aa2d70c6c73d50cba1962eaa8b2d1592201458e1a78e3ea2bf0f14420c84107f5457639b90eb18452d465a883bd21c145661de8b58a2ab1aec6584e398ede1cd451c80f51c711a366da8d291a421aec346514f840214c28a6c7610e8a2e028a5c78f226945262ca85e8a28f08042e25143878a1cdc89b51419b6a33427bcc08f1ef144fe1bc8c12a27b0de460251379b6a449a89ac38d1a7944c68808baca25f0e0c5a2512d886a11d2893c38d1a55309e1e489f286a31cdc1a88c26a24b1cc439a8b70a247110c2615121878a36d4683511f871a344288ec437004535463b78d50a237158480b51178e4a1522888c6990f4a39545d4510b83ae3722884c38d1969441e3b7815f220731840c743b18d421a643e587a5076144066da8ba2a1ff36d4549838f195143d687390f39b6a32aa877c7070d3943b66c18616a1d70f146da50e991821d82873c3c507922792870cb6916da437e3998db4a1bb0f244f7485b81ea216a86dc9f1070627825a4c3831691435e5a58383175d43562b4896890b7147c42d87c5031f075c0c74f79886e130a780cb6913ca2d445b690d10e6617dc1e18d509b6b1dbc2fb8d5086a31dcc1a84db181ea064c6da8db10bb6367276dc38d146d3b5e1c68a4083271cd41e680f5032537ae18e86d88a2f158476b85d70bba37ac28b8eda9daf3b5c7bc85d91e010ec634587150bee0ec45aa50d18ee61dbc5ab50cf8ade158c5bf49e387920ef44f150cd87062d3a865c39514cd1a363b7868c9dcb1dbc5d64ed78a2e3b942ec8ed69f0b1ddc7c2406f839601ba430c22f10c1037e0da80de906b038441a485d8e8a21726fbc04f1bed170e26585c28c7f031c31f4a83860e2a0a474c4d711d121b613d886c8a831d142a05021878640820b9c1b702e539fe1cb8e7e9cdf1cf4737407f818201fa6f2c3151bc9285e0178a16a1931e4c37f50c78d5a1bfa407c0cb101d352e2d58d4aa0bb071c82e50c3838e05f2827c0d3209d3fd62da8ff49d1306f474450c18cc636926e6c3211b991a3e3c8868e9a871a946a145838f22160a7cdc1c71f351e9e34987a69f570c647d550bf8d5e1a8c35690bf015e025c00d849ca17f1a8c356849aa17b103427a50b98c86205a85bc7130b5142ce2098474a15f0c7405b50ad858e0c6c1db50a9878a1a62853c21305c1428e43285a8a1430cbc7d182dea13f166c7e7509d81e6387a84dc57b09f1361e2c78d86a1330c4c1355097803a005c121426983fe09a250cca1904a142562ff86a50b8937466e885c0a1230a54896508b826a221c0ae48179432205a773c4e5039a173a37ec1fd0df9217627e85410aca2172620c66f0cd2310268dc66f0cd2346a706c4211ba915062b284fd0a81061e0c38e0d1dcd42262d5852ea10f1d243a28d36a10b03642f550839b4a185c2fb8c74a103034c1768348a0ff1d5c2fe8656a0fb0a6c06b834aa0f30eec172880ca05f32bc2108c788aa7154c8174e459c8a1baa839c5dd09ed41be0fb830b010126b606789aca0db00e4070814b023141ae4e789d508422742834c2010481419e3978fd720cb1824011437d92aa25041be89b6a0c7078c0f285c702613ff61028ffca0c30c2c1b585a2884b00d43098424a0bb13742e7505b8d4e182c2488482a0b30d0c357834aa0af03640f481f106860d2c225c5af0f26112a82ac375204e1cbc20d8022a0a307241f246d783fe09b236ac6d5016a1b5a827c2e7234941362b3856b0ada3282823c3c5069e22da7e1c6431f85410e2da81aaa08316c427a4ebb89fe14626e4cdc90bc937ee84787f91bf5061e0c681871d7540e62c681e8a06f16cc6a650358a9240c639684f49f1b0aac7c6500f83fa2062805c30521a1112e357878c815302a42254ffb8bfa17127fbc73f1f69)) (q (ReplayFast.packedGroup 6 0x17ac206849f004602bc0598e56a2cb45942d8873d0eee1e343ca82b923223e547355165857246447ca9164a17b008c08b90bca32316c4220808f098545d605983e4a2cb16c421984c305ce023c1a8801f093e457626f86f8a1e70e5c4c550dd878a437285bc17d015e007c24f4c49802e006c5a8c17d0166127a49dc5b108823122409c7310e662e821dfc4331fe90d462d88433205213d42c88116841311042614149855211f41a8881316a2052465b8b7304121cdc87983bf22b9052685b8149071a47ac63782a908fa082449d50eb8ede1cd43208d51101621542f9917492771cd43b7893b21d5456605a849e82930e340a491591a79052667c847d0292344a696c8671a5945662da8791229142de1048735055211f48b28bac96a3204c8ac8b51071a082439b82a908fa42dc65a8ca9236630a25a8c2a908fa08245a84a5d872a29728acc81322b20e341049190a36b0e24563519188fa0aa48c8873522b20f146da90b71a5546ce1df8db4a2b3464439a82a908fa45646da82091745468e7388ba8a3232eb41c69190a33f006c1215191a16e34f2409c35121b646441c68812a2130e0c601493b8f4a42a2409d1a321b61cdc154847d10260f14879919f1979204e86d82b9102624ec8cf910911470e2c4db4813a346436c15b8c6f055211f487a8813114643ae8c990eb1caa1a2c2f985f71db63482875c73721d634a2409c737078a204a8d8c4fd0fe946be38b85a8a35b10d47fa51a9870630028d3c383181d468e8d1838d21b544260f18dab020603dc884802292770ae4048893aa33f16d43bb82b90122467c49d51a3a1b633e465b87710e6e1ddc04885b508fa0524689919f078a1a6c4328aa502be069c0f191a1871626ba8cfc7390f221e320a4c0910b6a05228ccc865078a1a6a0a4c7710e6e0f14320869b10aa2194552815f0352069c0768e25029226c28cac50d004546461a890db05720aa45de9191071a16d43bb8d8108fa464e39b90eb1a5546461a890db071a16d43bb8d811a79436e1549191175a2e3c5b9847d11461a2c2fc90daa3230aa423e8bad16e62e3c451868b0bee2e8a451c4ff012216d423e889f114621543e08aa502be06a4076851d231f107c7fa518b87062cf25a0c3831681462612f865aa28f137c24f9109881a3fd25dec5b50eee1cec3c680910f2624ee49d8ff493c7152420d849e927716d42178443093e008c05780b302ee06a40d380f703e11c0e1cb8936870b078c1cb893a86a30e141a883b1878a278a1a8c385055211f41d88351177a082439b8db50ede4424381816518892ef639b82a908fa0824409cdb519d50d461c283b119f2290c154847d06a1191e3a8855e86a3314c0b28bbd10261f04552835084e309c432350b78f1e47ac37a4f018f7a2222382c33d053d1c0e78087030e0a1a2c73a85a89e031a6c6a88865216d0ec61c283b10413082416680b5170b127c5abc41b081a1522104c209228d0ec6154847d07623c025aac75706ed0ec639a90d10d3621945ab8db507622d545c2816513d52d5e5ab8b8913de0594552518589be1bd21c2c385226f0f1461350dba3022ea2287c3c5226d0e16287838521b6450e1c68cbca1b70e1428790db071a450a8c1c6691ce1450e39b82a908fa34f43b786411aa2292440588550be61c4c38a80f5228544463aa86569f231cb4392855e870b11f41c2850f21b644945d98ee5175a3e448889181886a397a7c8c3951f2210d429a517f883e15228bcc22d0b8945de0e180e702f945d638a914386be1474106841f0a6140067c490011b4545061c18b42a1b7143c154847d223a450c89290daa26f0f244f8511da26a2eb2884cdb5147143d626f86d89bd715842af4d059e06127a346c7131aa1143e6378deb015e12343468d050a1d38e620f851c9a0b10d46824d4f8bfa3b6a287c7910f0a0ae463782a908fa44242618077011e008c89b8d4f0e6e447487a8737078a36d471c91410a1e415289bcbad226e32da8b8c1d7032944de1e2873719f2290c689877101ea075c630cc610329442623e841f226e353c39b90f50e6e1dbc1e28db5147244246755137975a32dc1e2841f226d45be3de851ca2db17d43318e16a26f1cdc67c8a430ee24422346cdeb015e1ce41c2877718de11f43c684af0d1a34166829121845a14d288ec7372241442607a84ff1ada1472346c2a90d1944062fc8d509a0b11d429a803b1a0937ae1c28deb220141563a885870abd37ae3c2849f081a130c0448c6f1bd6127c20d8419081a007c00d82e905ce3b6c39c87771a0a0a7c82a8f8aa203127c206841b070a31bc154847d0a921a3287fc2a505ca0a8a76dc74f0cad1a36238859b08fe1d3c76d868d1a9f353c39a90db984e440276dcbad08fe1d4c1c58379129d1a3639b83c50d193b4e1c48379150134166828470871f1ce43bb87511e050e161c784df070a1e1437a4db9804630ce287872e870b137c2468385117f1e4c37a43858df20b9c26187771b020aa423e8c33070a22fc21a91429b3f13fc6cf8aa4917f0cf43bb8d810fad0e1617384c3067a1ddc6c082a9086a2eb489283850a2e22fa1c2c12b22e20e126cfd0010a3130ce17384c3057244724f4c38d1a3126ee5308395172d145e5c789f3170236e45d9438f855211f424f841b081a0e3c4f482e5067a30dc2988c330f0a) (ReplayFast.packedGroup 6 0x52644781489e0b2d5c5ce849e911f1e3c37a915709be48520c9c7771f6905260c981490f26223c2d6914b1e0a137c45f4f05893e28fc00d80d11e0a024c1dd916b076d46161cb8932a28f0e5c4a0488f911e05220c9c1490f26223c0c991470de9223e3c987a1a30a126a0a4c7a10292223a5dec15f05520eea447cb57093e46143c28c6f09be12748fb80b3016a1dbc39a847d111e0e3467f8d37078a17e434f8d510f820aa4552815f21b9223e5708bb3078e10d489691b7098614d437c888f1b5905263d081491779474e27f8e10829305240c94bbd893a00848e94149977a0524048822505ed47962108d66a3b7097c5aa50eb879648ba3d0c7a121d50d661ac88b6a1d711f48ed91e50ede1cd41e2838d21d6464a8f2c38d19fd476e3b7873515c22e8c5c783c721be43ae34d82a910ca47e286dc3c70d3d400623e9001078a0e3486d50dd91420eda86dcd2b167248946425001a4362b825b2c06b08f11e863d08b65032605241c68e53067a46d25b2c76f0e6a11f41c68d2b190a0f1486f864105521fac8f28e0c8f43145c23e89f317462e3c5d98b9909fe15bc3d08b6121b62d9472947a18842146442b879f0f421e9470684ad165e083403b82a905ed145e0c2851721ba2eb407a873519f21dc427f864110aa146c1c68561106634f26f5c56f17e5145e28b847d245637ac5ab849f01662e748c28793079a03d40c28cff1a3213fc80090eb19c20aa43ec8379025630626f5d22b2452145c1e680f50eee11f491691db1a5637ac39c8fa0a3b70f3439a847d23b548be10991c89bd71dbc39a8c6f08fa34ac6758d07173a13fc800849f0c82334420c88550ea237ac28d522d81ea06143c9878f1a3233fc8c99001055233841bc8c1902564382915c38d0a2d43861dd90e102f948a624d849d016a008400f9229058e02cc0c287d8a453127400f80210936137c0598517030a1f64154838d0dea11f43c791d12325145e28b9228896b455c25a5229a4522e8c23e87350792476c3c78bb2a4532d5c24f8b9d1765489e2d685e88a2f1dbc39a847d0a2e0f246da869b055221945c791f9a3f22a9228bc185244e064c5d18b57093e46143c987850eba06143bb847d17324334906812b0a2d489e24e8b57174548963b791faa4470aa45974b5d9dca2d72910c767106147668ec8888a43f084452c521b878e486a90ec78b0f06452290dc76f16c247ec5d15219871a280290bc3410dfd485680186dca4270e2c4bc5157a2ae1bfa8b4d1690dfd48460ec8dc898db1cd46368bd8a41f43ec23d520d8e7610d426185490a6a1cb4392804111b9384639a8e10a40b1cd4902869ea41701dc171520986821be2903c0d30df148163de909ca4070d0419c80b6a4031d54230855ea3ff3ff41bb51fd871a2dca8fdc4210e6a1a7c3208db50f721fac25682d91c193af620c8ebca3f3057c1dd51f79ff6196c37c907f212147d63a9847ea3e715942b78cc4a3e31e3c37a51ef8d72195a8f6c7eb1c19360e6c18e0c96bb2b6c1e78b5c973b1e3c8c242e180f63e8c1704b5d8e6a2b6c5ce8b5d084201ec34f87b9095947ae02080949453462c5148b70a3170e348c551e5841a0844179833d158d477e8ef835e97f70de45fd51e38cca39c24fcc25f0cb926ee4dd838d13f1478619e822d05e506463e287cd03ae0f241dd83b502be0f440c883fb00ee0c9c17a51df8e2e14728eec38d1759476e73c86b90de947663de851ea3ab0e345a451d3803e474672885490a6a106c11c8022a39f0a9c8e6c9ad05f1467e26f86faa23f39442a44dbb80d60a826d8cd6d0a3d31b627e8cec989310847f44b858eee37025b2c33d155b0e545364a6b88e200f423c44b589be1b720c9c193096a12bc53580b313c529ae0a484b50f0a0ed453586f4896b064c25a80b3170929ae26f83231b7528a61bc8bd493f30e2455644b5829212d41dd49e794d60dfc5a644b5832605f400f849f09be31b425986f9216214d20c9c149032612d417a82f7067a425c1da87d90166071424f8ff9233d1f660be83ba832705240c98793229617a44fc83bb216e165c0f441938eee36040c9914316e5064e0a487d913f202cc24f840d003e006c08f847d13ce064c62449f9837606fc1dc41938eee3604261807716ca0f1487083b902be064c3b787351b621a7c3e08aa513f20e0c51450e187ba0ed2624c7771b0244d24f3c7d90292279c5b2c1c50775279e77280b3093e103423e83b902be130c03b8b99184e1cd4350869f0f8a1f04552819113cd1f660a483bb0eee36040a4847d02be31240be801f093e0ed405a83d107ca04ac3ec914321c22d923ecc01f093e137c00e814908fa47343ec911f0df20cf412182f700ee064e1c6876f032628c23ecc47d0292007c24f84df239a00741e286f9064e0cf412182f700ee1f641c68389138d473628b8b988fb3075c0c887d907f5472e0e2817c8fb31f6440e51c98ede17dc8e3cfeb0c2d39e63b785f71cf136ee61b8dbb016d42de05590b6a38b1ddc3c64c5198a229040b28cf6a387075c0e989929caf395c2d89191057202448df91bb1fe946fe7ca84f90a5e10348dec0ff004546ee206852b004605dc0d451b9872e26c25a9ce5516a6460a8dbc7311aa217cc2a451b38e8e2f8a8b2c5b1087e130c17485349caf0ae48b2858b23223e542d884f90a5e)))) (q (q (ReplayFast.packedGroup 6 0x1e3c2c78fce870b15f4323419182921cf43bb81910b561e4c8a585e90b1a48bc24d849d016a02cc010801f003610642069235217906460c88bb303221c0c24e840d0832006c00f80210936137c0578c6f029211f41c287d90b6613d4083922911420aa438b8737078a437c6a885f91a3d228635780b3016a228419e824305ee066c86e4c278716263a450c0b3016a0bd4613819b1141309e17a819b07711f66381849b093a007c059819108fa1f6415491930e060e1424e801f0d5e00848e849e390161c541af43858e0606440a489e3093a106420685b309ea041c8b1849b016602bc1c28d2a8e2f11d437c865b053201b21c2c5b30036025c0f881a702be1dbc39b83c50d36219432085f7190a2ce410983850e2e0e2c7cf898e93c71c0c24e8021093602d4163801f13c51c0e0c88bb30e06309c04886ad0292464439b85b103221dbc8518ff5083e46ec15c82f7041a37543cf90a8a14705248ac8d2a984f1c0c0a4873703220f1461390b709f611f48518bbd21bd44be8ff83b4a16f05242858149032216c43568777241a34aa851c76f0d36428c67f4c27878a1cdc2d8876f08fa309c69585f70c821a6c86f886505522ce41dd821302be0e148d78cfe9daf1d5c304872e984f16c4356843f229e13d4261819b07751c0e0a485b10d5a06443b787031dae395c8e58b5109ea130c0768077078a1cdc35087c5184d3b5e23e83c521be0aa48e583c50e6e1dbc32087eb1dae44bc2d886ad09ea130c01f90f9012602b485b83e5076d3b5e23e83c521be0aa439b876f0c821fac76b912f883e375484bc21316713b5e2d890e109e91c0e0c881490d5a1c0c72b91cb16a216c427a90e1227a16c45a884f521c213e4356873d23221ddc90a8dffa36e127c00f841b022e15fc3ad872e984f29248b88d1896a310fc84b495f8d5a45940a447038292064490e8d2a84130e5c4af41918412127420684190042126c05980b502921cf43bb8ed7071a082424e840d0832006c010814908fa2d4438181910b6646fc27a8107184d24ae1c183971255309e5c78b99128207646ff857b1701064630881908e072d441c68209093a103420d84190292309c2d984f5020e1c0c3578548984f31bc1c682090936137c24e801f16a202cc39887d905521abc23e8191184e47dc8808ba896a30e34104849d081a106c20c801f0042126c05a814908fa0b1c4f185b309ea041c5a84939872e24e25a8c777171e2e6486689411cde07646ff8b8093c702cc3ec42098292082400e8021093e02cc4f182b9077e1f624f1c149071a48bc5a8847d0e621dbc5708b8f17320f1c34d88651f122e04804914686a3180c2a44209829216c4356820923220d4404891bb09850d460a486ad041246447ca85b1071a395c4f18611212e13d487091b7093e007c1a849e38d5a16c48c88f9513c6425c27a90e1225d278e35685b123223e5421f84f521c246dc4f14a5f872a297a870d0e101c60eea104c14904122d4291cc3c715b148de1e38ad4a4572b845cc8941240f0f1c90842098b621ab4856817722ea3e540468208a2eb16c449d8023081a130c0cd84f4a15b42b41dd4b578b621ab421f8b57229e130c1dd808d02ee008a5a8c149071a1cc423e921d0f422e8c73c90df0d720aa491592070a122d4424f80b522e9481e0a49207081a46dc24f522b88fa05241c687a1243a2e8c86f82a90e6239e4915850b21c148ae35c922a9daf16ac3c9914b1dae48d627a81970f1a1abc16390dca46701ac23a52319f521d828e5c50b16a2472c1dd522f8b621ab439e87932389456621f8ff4a29f2d5c8ac914ea37746ec8df4c098e623022916c3d1077148ae21992078b621ab426184f5007e481c0494b518a12142c5a883b89daf02cc2d58ed6a4531abc8e850978d5a1034259849f05ea0bdc059833d212e1f6290ec5b10d5a10fc5ab84c3093e02d405780b3229e024c00b87d8870b202c3f5835f070a09328a1c6030442171281cc6ab1cbd31ee3a18c7a844b180c11285c49e0b1d543974ed78f2602bc8a590390bd10e1620f80ed09e9064640986af0ede11f461389f317462e6486f86a1055206420a4c3850d5a052476b8b6d22862e7424f841908363c128b1c6ab16ad439e1c68b6c9e0b486c5334ed7a2860e143568f0522c60e1435691430e721e3c0c9814921ce1ab45ce849f0832106c90d847d23e21ae439b8e791dad47c635691f0870b126c05a91430166127420c841b24360f940108385058e0ed21c2c4df0f1e0e1290dc7390eee1d4c397514fa29e0b1a90ac6ab18de17f48fb854909be10bc24f51438292450c8b151f986f22f2a8dbc0b501660f941da516b867a0be28b1c14916e5432e1bc8beaa17f39a471bce371111408e2d787d8a00313fc5aec4fd198127260e783fa8f430f241e389c88a2f16d481143858d5e1bd20a4c1490f4248740a487830d5a1e8435786ab08fa145c89a8bab16ba0e123d0c1490d5a127424d8c6f0f421abc05a8021058e006c206801f016602bc85f878b0fb211c42cd81f1023a06aa4f7cbc722c631ea3d0c1490d5a1aac35790cb0a2f052435786ab0d5a40020a4c14922d6145c3c787391486064c3d0438593de0e14733516b829244728a7c603229d432e67c8d25175a2ccc69e8d1318fe1dc427f83cb22d51f5e3eb90caa2d715bc447c4211c21) (q (ReplayFast.packedGroup 6 0x24fa89ec5f90d761a225a6c93f07022d327c9c65d0cae097436c4d87822640721b7c36f0b66163c6c384f90f06363a569cb8f0b762e021b7c5b30f2e0dba49cc3c715c10e161e38ada86df0e14569811323fe041c5d992352476044407f922906de44f4299923d0b6613e439d87770a661cbc4068175241a23047c991830cea24e490a8757247d48363988ee510ce1a7490686690cea48e43ab8a4b247f088492083b51ffa0b1c18e923ea4830f94191831f247f008c915c45b0cb5292e1e38a4a86df2b4c083838506de044c8ff922aa47b057c406523b872e24d2915cbb3245648d69168b98a4573b945cc8bb30e624534460869d245e2d84275922aa45f0f1c56e522d8aea15a4498522995a6041c39680ff0a6620340ba813095a716cc296917509ea142c284872d06de47fc1c2921102be14cc7db8bb31dca13ec2b0873115a623048a68f930cea485490ec22104663e5290ac39711fd3e4e1cb8f92a42347141db81bf034948365be862717150dbe1b791ff8b661aac2a4872d0c06180427a80ff0222008a569c8670d3a0f1c56d8acd1f3e2b4a8e9c02323a305dc8564ef99df23dac2ee8efc9df317642eb8ef8a3970e341bc838b12a547160d281a901a207c28dfc1070b6606a485686390032025a8ddcd39065e2cc28dbc7710ede33da8d7c5bb1f6546463588548a3030de41c48a7ea17b0c4416350b78d3621947cf509b8e761ddc301872e870b42f421c838d0b661ddc1c2909b18ca33fc85b9159198633f42758b49132215ac67c876f0e6e2c741e59210969316cc5a4509b8e6e16cc84d856109f214b42838107022246048c883cb162a15ac49451918ac213e439684fb0ee21a6c4329191235e3e7c7ca815f1ff214ca8c8c5bb0ad63ecc4b3518199b615ac4d8509b8b66426c8c083cb16662ce459b8b01216e13ac2408d2d1629460684d87710e6e16cc3bb869f0f8646443b887370d321e942d99193235e12048c08783236e42dc66f8e552006335a8dbcd3f19c213ac8048dc903b226da8c0c5b30e761e343ca9181216e37242758cdea35f321485b8c5ea3271dc434d88650b6616ec7c486271c7612040af81cf034a07640838966a32334f469d8c7f216e13ac66d85bb0bbd426e3b887370b661ddc8ac83c5190a34f434d848110ca3e2467087978a0e426a1c2c3850f2d46062d98795216e40d408381d9130d34b62dd8d2d1f1145d62d981070b2214b28b8c75704be17f432c50bd8872344c59183cb0ede339c1c287370b661ddc1c68d1922b2345c85e8c6b0d3212043d28e551a1e1d3c72f91658f0611fa8acc6ab1b012f961bc8be4a29f1d4c2c79016a27b16cc39686030c0246f427a51358ea643d62c99016a17b1ac42d984c121ba066c85e50dd901a14d285ec6b1206942de283857d09f142a61c68bfa9a9f10e481c4385870a137482e85cf13d307341db438586aa0e12381c6b123010efe39d86b103250dbe39d87770d6216d41b743858b6631bc1c28703077e126c24e80b30832106c20684f52436221a1c2c385071a2ce21c2c351070a27a46a785b3077e126c24e80b3003e106420684f5020e04ba82ac2a92459353e1e58c6f0ede1cdc23e90550e0637fc1ed90f51a9e1a6434d87a510ca428c72a8cf31f12335a851ccfd1f12337a1dfc6b1087e0efa82ac3cb0b661cec3b787370eee11f43ca878d0d62127420c8b850d321e941c68d3f1caa34da4f4c38506a22c8c23e876f07961cdc34c87a51a2e395463789e91a1e17f43a78d4f0cba137c19086d89caf164c2f34dff8ea644ba5a4c593169127261e889c89aff1dc467c4647839e06921c2c3c508fa0d441c28d131a762ccc39b8d2519f2084c3b886410c8e1fac8608d31223a161c2f34b9d8b36179a5bdc751202d0e161c2840d086a12725abc77123a5290e26190fb08e90e3e19786ec870b0e3c1c28d1308fa428c39b8cb7148633e407a877106f219043238c1310aa389409389b0871f0d441c28d13071a2d5c24e873708fa0f1467c8d3d071e191a5abcd130e761ddc35885b50f1a31bc39b847d078a1e5465b8cf90ee21a6c3238865154a057c82a872d0832203424e86b10a612d4603d8d7e92bf1ddc833438588fa31bc1c6895f093a10641c28d1292bf0e34689895f1cd634f24afc47d19f2141c39b83c50c8d204e206849c870b33e439b83c50ee21a6c4328f891a7a0e1466d47038a0e0e121dfcd8f077e1522323c7710d3e1f047c48cda877f16c421f84f50d62180c20d90ad093e038c059917502f90d460a4873d06a216ac3c9922f1142452c2f4849b093a163405a80b30042007c00d8419081a42f416384f5032e43721a8c191175a0d440c88149071a126c24e8419081a34f45ce878b0e050d460c8814908fa1ab42d8864706a237fc5c48bab1726204c5bd8adb2322395c1df8b5716a2257a1dfc14903220efc56d4b7b8ee20f1c34d88651f12225c5bd4dff8322052432391349693041c296495f89ea43845a443518d5a05242d8843f242a191c39e877706a246447fa8b5712be13d427c90e11bfd2d5e8e582b91f290d4621f86ad243a0d445ab50a3879a0f2c4ec47c58fb61f1440586a10e220d7a450c6af23891f6635585348e2f1ddc73747038b1e13e2323c78f0e7a1ab42d88193173a127c010801f0036106420690bd0b2613e20c8c1490322) (ReplayFast.packedGroup 6 0xdbc046875d029235fc159838f19322c74632856f09d61cc4903909a871f0e5c80f898c85670dbc046875d029227bc6bf82b318b62c3c65d848123a613ac398832f078e209c6bb841f0cea14cc1188a96856715bc27f873105660e3c5808997878e45921c7c56f09fe12042758d2d1e92407c2b78b530e620e3c49481d90bca456443d438f8dda481c35c898724ba26aa159c4ff19062cdc1e3869b0d3e2d5c43287bd083e492488d851a811b0e3c159808d172634448088c31132e0e4c555408d811a0acc69e838f14b2454c5d64a5994b20e3c5d64a5986de35fc8088cb7166631fc69d8a5913610ace1c782b3151a2e0c6729011186226241c98a9e951b02341598cff071e2e3c1b79153202235fc64c8b1d18ca264467e8a598e6a13ac2b892068ddb0cbc37688af078e1a72159c2b31a320e3c5cc8c3120222abc1c9899c8bbf1da471242b3811a35fc1b782b302922ce465e83c70e6a1a6c432913f24950ace1c7836f05662dcc8088c3112f20e4c54b42b39afe0e3c39a84ff0bbe24e45b0869b1f66219456992510566057c3c192448bbf454c8088c3114b21ddc1a292631e92177a52cca8d0726259a2efcd7f0bbe16ec39a873b090213ac52c8571130e24a41e382b3104e1e0c8bf4f4993de474a52cd27914b22a741978f48a4f349e458a83311e9149e66bf832d1e92481c4c34f498ea2161c3978f490a1a12722efc7350bbe2c044b383c70ae2338a2efc4ff0e6a12042758fb30b4a219c43c85df0ae20f1c4945263958a0e4c4da515393de474c35592631fde454c2e2527789ba126a8a9c17722a549c61188532a4db407c4ce52538a1a1cba91fc19b06c94596320915990aa437289fc15f1f3d446e0769252a1bb1da428d509ba03e2642823c32f11653e7e40683609c7f21942d34ce383b238ea4f7c10f04760d923b4c0ed20390e3e1aa838e8c5b493402181a8871f0f14671814906de18b44f7838f1f3e1c0c86e874f0e6e35fc34f87c10ed238fc24088271f12107c72f878305660de45f14e3f86f22f1a3b4c7371afe1a7c3e08cbb24e2320c0af8481208e49b4851467b8ece19ea1c7c9ef0c5a35fc671873702920dbc046869d0d3622bc3cd876924ee0e3c27f8e3f06f2303271fc7370d361e6c71f834f213538fe34d879b1c7e426e60b9275178d1da66bf836f0d3e1f0434e88af2136057c3b4838f98ca33f46798b1d09d61aec1c747698ea61da488d49ef82921e3c8018777029245642da862d06de36644f7511b8c4e317c9248c9293df498c0af89ef21bb0de45f849ef8e6e35fc34f87c121ba13fc92489eea1bb0de45eb462d99c605243168f9f227d411e91f90dc9f3f05243a785fd06de486c84d817722c918b693c836f1afe1cdc7cf808d0d3a22bc65b8b331a7631fc6988cf918260cbc275874b09fe1bbc376862d208d3e7e1b78753011a32dc63f8cf922363e7a046c6b1011a10d48e98548a4f31e3c6bf87370d3e498c3e0815f056633e43138cdaa4ef316c64c8cb1197649d62408e54a4e7363405581bf1cc949c6641924919f936361dd8d8d076d49be19786eaa47b006400e923c99c7338c0a4836f06f22ff484dc753215a4914010909b24db1e0c15951018d76343a671cce302be1cdc1b783c522021a7c3e08d1324d749a46515165a2ca397c935842b0a2149ae2fe8e5f0b8a394423081ff0cb949a6635924919cd49563a88768a24b1e3c1595101878a338c39b81490eee1ac42da8d8122021a8434f87c70f82345c04685b502be2c8c673832f23a62a9423e9124a47f107c88d8b56a24b1ac425f85c500ee0834171510186de328a56fc435097105268808b8f06de440492a8b7102922d7c5cb8ee5224a13fc5d5848115be0f1c34f869b0d323ecc3e0879b0f5216ec5528b7f02be48fc9318baf09d639541978ba70dda118435c9110a4cf17f492e5255a2020dbc5cc8b730ade0dbc0a49101224a2dcc77289390d3e1ef43e09254a4cb03cc71252638d564912880c149071a33fc1e29100a4b7118423c5101a4c6499469e87371a32158c8db869f0f82492c0af83bb05523214240910124b63382932d2630e6e46dc34f87bd09fe146c0768b57083e1f04925925382be494a92dd25b1a6d498e1b78cbca4c3080485e525f8bfa14ca7cfc4ff0ee21cdc34f8b570f7a1f0420f851b01da03cc929815f0c4e3e7c4d8812719b549762309110a4b748fc23087550cba3ff41dd52578eae495a92cc6ab1ff5495e230865c8d1b120425584ad0bae0b6434685a4a4ab13fc9288b570a36057c20f80ed24a748fc40690ad0a6200643c5924ca4a32a945b084811759493e27f85a6a49b06940d480d1012d492e5528c85090234f2924c4ff1f3d338e3b8876f19c5491e3858e10a48b48fc40685c4a4871cec2fe8dbe9aff1dbc6bf5241846614d2891c3c5078e2b7a52dc383072a296a5e7c7470e862f3a046c5b50d62023489151d38c0618048e94149877e1e5421a8148a47f180c856523d823a484291cc743196141761c4890e82931ac486e85b50d620dbc0a4905d097105260bb85b50d621cec3bb8149098202342a485350e5a1c9446e523589fa384284dc01d0a22426a914c149097148563a3874318190dbe21c836e8c7316cc0838639218a06a2906c3c7159947fe1e38ad0a30716cc2b0852d020e48d45cb8b7f0ad6))) (q (q (ReplayFast.packedGroup 6 0x57c4b0474d8e722d4c1dd874f05521d3491e4afd97ca2e0a56ac9250ede052457e8ad5160a2c4448f83c524092bf63998a9f0f7a328c6658b99213a26724b0caa524d2084c5cc49258e6605248088b33124a16cc4b08a9f0f8244fc93549259b0e2ccc80881490e72258449287531bfe0f745a9817702612626469847492c32c5c57e8b15160924960a4901116661ccc3bb8a9f0f8224946c0926b02be49cc1db49258ede0f1c34c836d0d3a207468b82b3124a0f1c1c08145027631b45e549258ede26244b6892512c12cce6c38149164605242da8777248a3e7c0af85b50ede1ccc54f87c11a2e0d84106926919462a946734b159622247c2b38d9e95af2fe41bc8b9490cf47e45b347f58fd643023a6d1011a2d0dee5f6837b13190d3e281834f0e9a1fd2413ccc317e232641a7874d2361191e0af81a48bbf487c570456b8b6a49120a4d255011a191c0a485df19d615ac6398d2519a22e8c28185bb0e6e3eca2b5c08d0c8e0524675901118e6349466889a5090216ec0ec856a8c470f1c56b45df811a05241e38b288293188c3238827029249542ef88669273084c49c45df8e6635fc435869b10ca177c5998e351629177e3998d7f0d3621942ef8bad1a761e3c1bc91f5182524e619582dc8bbf12049128f892146324c5c0878f06f2177c5f1486b878a24e2433cdad0e6635fc34c879f0d36219439c8b611a5a317c63f8b010426189c1bc8dd502be2f1c20f875316922d4a311c149104e191c3998d7f19fa33e458e8b8f18ca1e3c1e382130d321e7c1bc8e0d17e232642efc7532049052641386471afe21ac0a487512022219c2ef91251369177e31185df1b922cca2efc733078e190442a91250bbd320e24091fa90cf04846414149a02205222b5c56b1bfa3e220a4c7331a5a219c4d889290292261a43cc503235d219e39981d921ea16ec2b58e3b0bc20f1c43c8b3310ce38d287accdb162a12041e392251b0e324a696cc5f1602259c2dd8d2ca0ab03b4106836490d74044413886a9a5b0f1c82a486b99fa26443c791f507022fc2413c6471afe34b443592550e66209c5808b33162a43d457048278e660cbc1e386a10d361f1c4329279104e2eb466d82130c4e2ef47d34827865e1ccc1e3869b10ca12047c48827244a2e0420f8c9316920de44c381d924b949e65b08c5f0426189c5de87f6a4a311848c4486b9a5a2e3c1bc925110d543d628185bb078a3eca696c73324aa34b26e4d279161d34b680886471afe372487a8b0116662c5449484eb090215ac69650f58dbe35fc1e3913f21e937266618b1d132231941e381d90ad613ac6e452798ae2367a876c9a507162e8a2efd0110c4626d42ef8cba85b70cc493c42d38bee1bac16982db21da48f293cc6710dd549a623e832f078e1ccc35087c705c601dc34c879f1baa107c25d5213a4262dca323d2550c8d39ae03b90a090d71ccc6bf8b1d13220764435886f87162e3a435c3c70d3a1a8440e87c70565191e323815f0eee16d49228d7f011a39ac6948b2919a233ac1e3862710d621bc3e0836d0f9a1a7c39b8ba320220acc0ec89a4a45f0f149175263883e0932735ce6b20221ccc323815f1afe498c58a8b1d15c246643135263a0220f1c3998d7f0d3621949318b8f0c4e2e02931c37924a2189c9258be2a4a32fc4925c7532447166c80b505583b215ac71d4e6b8c8e1ccc0af87770b6a49146bf92512496488c1e28d7f0d3621941bc9055065e39ac92ed15f07a20e2c6ff8954a4a32c5458e89290ad6189c2dd81d91bf9492e39987770b6a49141e390f58d321a7434d836d103a219482a82b31cd707644c88627130d0ace19783fb056639aa82accfd0c4e337a735cf490fed191e82a8e6b011a40443bb85b5248a35fc39c8ba31a522ca439b832f06f2301c3a98dff16a60f44083864722bd41563998e6b20221ddc2da924520aa43d41e883b6a1eb1ddc2da92450e72492c3a990f516a5492e1e28d7f06f21ccc60b8ae9065e084c34c915f06da073c1718077034d41566bf8939175a2ec45708b81065e2a7c34e87bd103a492c0d481a500ee073c850905507f5492e07681071b462dca911c941170215ac3998ad31272338c4a04e6b8b6a488c40683611cd549163568d80a47b17dc34452238b6a48448568021003a14442929222a46b454c7134e038eee380c85652238e4e405a903c76f1fd639a28a9c7c7111542861e390a09cd739ac8a94e158d3217dc70a51ed8f822a7a8e9c43322e945fe49783811679454e91e90ac96330f1c58c511b89be3af424f4e759cea186286dc4ff21b912ae24084aaa13747b43204f49841a0d826cfc48108423aec6cf885702be1e9491183ba9c731e6c72a4e19884248d20a4c503029136b61e2920c96a71ddc85683bb003a2d4a5c9cb9308e935de37f802908e92e4e469846696a700842888e04966f1ccc8e44aaf834a069c01f811c953f1dbc86d4a8d81da38e252cc50d1f6d24961e3869b10ca44fc92443bf872e24921c7c15f1c310dbe80f89ae85670f446d64149878e46ba046c08d0eba05248a9838f06de0acc046875d02921cc46518b231a2635fc1e3869b10ca44fc93442b3811a1d740a4915305660e3e1df808d0eba1e52159c08d0eba05241b782b322a635fc65b8b3318fe34ec2b784eb0e62481c80f89b0856702343ae814922a6) (ReplayFast.packedGroup 6 0x46dc6428d9f1c322cc2660cf9f198138fe347808c85a7259c1c08bc6823b0b4c08e4da182ea27a26a9ce3f0d352e2603588698b2e11ea08ecd3d011a1ddc59c8ce1197a13f441387930d5a3fdc5d982130322021c04687930d5a1ddc7fb81930b5e04740ba81991fc2452a0c8c6ad1fb6064426e8a3e823b2ecc65e8ad5011a20348568e010032165c4db811d01e63682413cb39078e46dc399808d0b5e34fc1978cff153e1a743de87c1103a146c07689c902be16a4934820d04260d945d942d3904e0b4c0468869196d0b4e046882705a621a65c4875309fe1e442d791490b2a16e40e08d8d0ba6057c0cc84dd0b4e12ec6a9886885a71ddc04685af248a32ec3b88b890e9e2c3c1698cb08b2b1e442ca85f097132e240464d6b815e174a2ccc7910b322232413c08d104e2fae3a98b898f2235aa413c82717d6432c1c08b89203e262a413c5f71afe32643999101078a209c3205101a20213f46615101963a1ccc54f87bd0a3603b480e8b8ea1eb1e7c8604e19996a31f41e3888e9983330470c8c62a1bf078c02d49c9876e27240d2501389fe140c64842d38cc61aec1694cc5932615b466241498ad205222ecc201202505262ba897c811b05242ec808d21be43ae1c68ba2a1bf407c86dc397134942de1c18c06a14f47cc851c569191105262ec8149011a34aa717c1071c5d428637390488f731dbc85b45d98f72176284dc38b133541963aa872f20ab181c83250258d5a10cc25c45d98292176468c4ed78c12096432e47b9871a1ee2715c5651995339e76b802296b7095c84e4b238ae6241a492c56d13391ee62ec8b23124a1ee42ec8ca3173215cc9364925924a1764591cd871731265e21684f4924b24943b885d90e66328c5cc8b2309fe265a492c5d919cd1ee62ec8149172e361c492468d8e6642822ecd09b1c56409485185690aea15bc34685d917591a365688acf2012244a2ecc5f71c56428c2ba856120aa1dc48128733029217642d98b5b2012141c27c8a9f078e225c20f87b90f821904346892c96b717dc2b487710e6648b48c191ff23a6107c54f864116b61ee43e0868d8fd61a3412650a3a04a2eb485185d9201238ac81291469257402449550a3a0aa40942ec8ad30ee21ccc5c0886b1c76464c0ec91d3128142863af90eaa13b01ac1515055a0aa426e1c68e2aa0ab40945c74e2b924a38ac8048149204a228e4518bb2969b472c5a64e2b829241548128bb30ee22494715815f02922ecc1e287710e661a6c432862719c138ae1e285b30e660eec59c82a90d421f1c1c590a7136e01dc7155055829233fa821cc27171940966c385d89f3f0f1c58d4f8f843e08bc0114e6b8eae097c303845b0cb939164068197203925ae1cb896a9c6b0e5c48c4961870625826fdc38314e13726432841f1c4917664928731029235fc672856f1b9221ac88e869d0d36230443291e31bfa37fc27f838d16ae367c5708ba9083e2d843ab85b51c4a2ec46fd85d89c4b1ab491484b90b7211f42d24dff871a2e3a6fec38d219937266728dc9203e15bc6bf87310c82215486d8397132137ee1e8912e9b93407c1e38dbb872e24a26dac383182536b61f28323063e196a672d1fd1907407c1cb8978924b02340a48d2b0292249468c4c6d8d5a1bd2492c149124a2ce256bcbb306f23062492c1491a7a05246368ad7124924e62308470924b1ccc8db83c70c82215434c879f0d36219435087c7176633fc1099265124a37544db8c85083e16d449c815f249e2a942dc92691a7e1ab4914493984260eec40682a91ffa24e416e8ac7064e36ea56bc149190634445908c6d0e6646dc1e38ce515ae2a7c34c85b50f821e7c1b0820d101a37540af841f154a11f49348d150d5a12e26c0c42123b23832641cc6d02922ce40a48733190534b62868dc0990734f467f8a9f0f7a407407681051c4a26da636c149197931ae1c68b9097f70e0c5f2c38d168908561c68b6880ff0f1c86f85f70e661a6c3cd868909a61a74457866f065e2f9485092070dde0854060807f084245142784bf9878e19bc5f6c7331e9247225f2c66f246a1fda5cacbfb172d2d0633782d28bb31ccc3b883c70d3a207419785d907f51bb61c68b408bb316d41978733078e1a7c3e0869906da190442a869d115e13fc0e785d90a362e5407686ed1f1d2e0e2108e0d1e023aea376c1a50bb62e0a2ecc1cf153e1f0427f85d90bba493c2d286ed02be1a1473581a6972b146c28c80ed0c26482c8214b8382be493a5a9c4ff22b10dbe2108b1520aa147a169c73305a61a7434d91c9115e1e6c37582d124790b5e1c0836e85a70b4c4578883113a389c16b923c96930bf46fd4b33819a1b941819048962f0e345b34b158e661dbc84d4b11871a2b3a57ec7611f52389a56bcd1119ca2c8456b8c6892f715cc2b2897a95af0f1c49241938d5a064a4b0c3971289177e10985de869f3c046ea4149869e05240468d06869f0d3c0a48d12924b1dbc641434fa4aa0d3a3a6c67106623914713434f869e052449288670ede1ccc6738ccb18d6140c34d848110ca25821a7c149124a1d348a7834e95ab00748e849618b522ef46da4867878a48da1a7cb230bee1dbc39983c715fa19045fe8ccb069e2e623a6c74d02922c8a3a6cad5029224942da924b0e661ddc92283c70ede219c56b8a9f0d361f043cd8afd0e9a)) (q (ReplayFast.packedGroup 6 0x45242dc895d02be2c3c570876f0e662c7427f91990b4d064608e8561032225ac0464191811a160c16b8733032208241e5c385011a1e442d791490b7225740af8d7f175a432c1bdc4ff1aa508260c8808d0f2216bc2ca914903c607742dc895d02be06642e980b509ba0f9425d83b5083e0aa448e83cb04263754440888b10ca1f1c16e832f06f608242d3491d8e6624ac5c74191832202343c885af0b2a45240f181dd12ba06642e980b509ba0f9425d83b5083e0aa48bf82131baa222c3e387f7197522ee1db8dc707750b5e6c3811d0ac2023445d891d198217ac65e85b91b4236344c682d7182126360af8b390e6633fc495c4ff23da169a48ec08d1ada407246ec45908f122ee04685af11ba17c42f587831b4236342e980b509ba22ec91f8fda91bb02342d781dd1ada36341b28199117602d42e985e90f0628fc25f48bb87ca16165da83b486df2c345898567124d064e45d855e823b16141c6811d0e7a02344c78793032616141b78733131a24ac48e808d0f2616bc2f485b910d62eb45c08b8f0a06237248ec73d011a16bc2bc8507123924ae495873d011a1e4c0c98cbf1265263e4c7838d0b092a96804810703c636cc0d2498f954a16141b7811d169a2eb404685af0bee263c6a6852d1762107c3378e732299263e2fb8ad50e7a02342d7877702223894283875909f2107c833898f0cca19bc5d24e259dca1ccc5d8866f229a23046cfc86b0d39263e30a8fa9234525ae2d78433205214b4284896b0f06130c25c819f131d2d362c2836f2199263e7f385ea92d716bc2f885e9033e3f9c25d49338eba0e5c1be47b9855225aa2c2c11d0e7a02342c28aa50b5e1ee42bc8507126624763ac891d1c0524ce1b7811d0b0a1ee48928b4c8f7302342c28ad5154a1ee40ee81e3026123765c78fb316c11ee604687930b5e17c22c2caa506de047439e808d0b5e1ddc4c7893315aa1ee42bc85070eb239bc08884f91c063f5c4af860f032e066c46e86d51c0a460c24e8d3d0b0a364e84b8bb28f73263c69e811d131e46dc1b79123154a1ccc04685af1766425c3dc8f190a591ee61b7898f236e364c499811d0e66448c5d99097154a02342d781070222367c712815f0f7213e478cc41f1fd63752712c5af076e069c1ee80971ad617aa6cfcad51d11364e08e91d3023a2a9404685af1b26361404685af023a24cc5528f190336367c71290289e332b541db83dd0261389629384c29b3f16bc3c185f09b0b023456a81dd026135b60ee81971b1924ce08e836f131e24ca65fcdb3237d24ce4998b4da0122d32499c08d0b5e32fc6d98933034932fe04681e31699263e0468791154a406c4c74c27811a1e4480d4b1b905a11ca4c7c08d023a1e442d78aa512ba17c40cb8d8521110e161e283848f7334f427d838b131e1ee44b24acd9cfe24fa552c11d131b162c046496b88fa1a2a4b4c0ad01560f924aec08d1b1a27a40ee8e669267041c5a6491d832e355a2d4c1e30be1161678c8f210d0a3c921dfc5f70c310dbe6c3811c841313fc27e8cbe823b047410482ad23ba0dbc1cb901f12450dbe39983c71afe263458d42ad954a439a104c3bf023a1614104836f055a367c2d4838d159916a60468209055a1dbc2d784ff0e6621ac61342ad8eba0ab21b7c11d077e16141048733078e0dbc27f8d9f153e2d5c3e0841f071a2d8404685af1c490dbe08e83bf0b0a0824046838d0f2616bc1cb90df1265082604687930e7e064c80f891d0ede1ccc1e3898d078e08243b787331ada0dba2c2c3bf023a16148fe811c8b0b023480f85851c6a407c1e387930e7e064c2fb87330b5e2a7c3e0895d0902354415483bb02be16a42818397203a25a40cb8dc892bb0e5c4ae4585a03e25aa1dfc11d077e16146414e198b0224e22c2cd7f023a0efc04691fd23ba1614700c38d15c116161c683c70cde1ccc54f8c090f7a0e5c1ca870b0e8a146c4a08a6d170203b42c281e31aa92b761c68adc95b70e3456d4dbb8eae1962641c38d17612db63b78cb6877f0efc08e491d923a367c58043bf877e320a5a9cf8f06c12c6e80f90f2931b13fc8b243bf9636263480f83be931b2c6c6bf8733078e190480f8b53072e263258dcb1b203e46e258dcbf9203e36ea48ec39712392a9680f839712e5299e1c18bd69393165c6ab419194ce2db208ec11d032233044e48aa5166233dc27f8b1a9b9316046ab4b1ba36e3862552c11d032233047f089c9823a330465e4191823a33048db8733011a16bc65e8191166233dc1e384ff0c821a7434d8b5710aa2074432841f0a3603b42c08827101a27241b28e252375209e27f85af02be169c55285b908fa17ac0cc84ba832332f4413808d0d5a1e4c0c987771fee064458d9123236e16bc6e4434f869e3aea6e4c4ff0e66309e34d8dc916ad2c6e58d8b8d042602342d785811aae38040cc880c904f2ce465e910117de13fc4134befa2462e3467d837917de1d641978b8d042602342c08c2700ee0b8c3fe87eb21823754678841f1271309e5c6808d0b5e1ddc8c181e3184d460e2f585f10b8e1e0c3c08d051fb544fe20f8470a2032ce48db8733011a16bc1e38cff09fe2a7c70887bd0f82107c28d80ed06ca20340af8aa508fa12e425d87830332232271fc38b16e133062c1808c823b047471f8cc09fc333fc6cf8c84998346dc65e8cc12026) (ReplayFast.packedGroup 6 0x430a866c6a90bfe45e2865c5ff0b8142a606280589043135c0fb88208c4f05943134e2f8b6638ba84bc4391fdd384e70987609acb35944605087883e11d283dc4391cbd418e24d86ad147d41763298974831f0f240c74a83836a2a0a6a6c6a31a990ab604882aca04b16c481247a1878a1e826a4c6b32241285e3588d48817b02f450b42258d660892744c0e11d1116663a985989bbb00846ee4fe38e6638ea714c2891fc512f603a8e28897712f43c584baa0a70dac83748218c8620847e1502b8076405280dc7330d39404e230858908f1401619e8229054d3f9e0e98f209fc315248a18e509f970e5c4a74fb38b1a4222792c22906c13c8627f80f10a3640148104d13862e378a5eed1690de92f465e8856517b933e605880b30db1336e66d8d130b7633e2232c4650d9e444278cc3390da21be2221c6ab0886490277dc3390d9a1be2067c0cf012d10c630084310a9123be4778f4507f23bea672c0ab03c23392779d0a922813b4e40e83fa9cff41ec0044e4587c60dda71ac25704153896328872e82b305641524da1839a0f8a6c2c7570cb92a962d98aa5004535b636486d1059906ee0dd81829ad7126c0044d69804605dc1db4c278a1a10723e6c75924a5077684381dc866f0bdc17c833705991e463e6838d0f212b2e3668c270df50b7615582dc880f0ef456543ed8846101c1f64d598eee248a629c7730ede314a61dc7710ee630ea6a6c6c90b8130ce3aa8c329a0b3ee437c4ce58306069a660c10503e132fe18882c8991b458c24c4bab816a2eaa613c311062e1702608c31105892fe60e18130931b17fc2e2898d009215225f7c0b122a12ed67428315068522ae7dc88aa975702bc1a14407a0a6443c16a8406971708041654b5d8386039c09747a3803a1e8a5a6c40d00452d067e58008963b106424b4b1386ee2c460e4813094b31cec736873b12ba2962585c0ab1ad52c0e28880e520392b76392901f203a157c0e580fd025d2b6e18f826695ab0c8c36e4a5f94be2ce2568cc5907a63062566c395072e2442557c39507062a02556d01316ba325a552c95b01fe05dc0d281512421296e52d8fb6953f1e6c3444a8995020f4c5444a5d871a2972546c0e90e5d297e69e82ab18b1296e07e901c93cf167c36682c4931f03f4011498d8bfe167c8ad85c4931715442a3872e93031b7437c49758642099a4b5d02b001125861c68a5e857f0afc1c691b492bb1d64619495b8b663e5401180ff0a5d248e2d78d58923b0244718491b820a0d92451c8a312170e348a3490183c617aa47fd2150ec123be1f783f11de523261e9895a91770e2c5364827932216ec4c347cd959a39fc82e47919cfe0e5447f468d872e0e0c1ca890087970e5c4aa438581ca1cba1bdc0af016607c215fcaad17650ab62da88ee84133b4c53640df83fa037a0eec74319ad06660cb918113cd065e1c68a5a832339141b0407f823a158404685af15aa01fc3c986ad0be217a40ee879103320eec85682bf20c501fe08e8561011a25ac08e819106f61d6403f8197161608242b98923203e2b6a104c561011a35a45984197823a01fc0cb91dd011a158415685731afe2b54399901f13160f1c34f83950f820d84485880d1f1e109c4134197823a15840c8807f06f61d6404681971ad234e20cbc08d023a15840c88d7f06f61d6403f8197070a1ccc2d78777065e08245d582130d320db43fb82e3055201dc1da83d122be073c8c142098796047203fc19106f60474104807f0d1a15cc3e68add011a15842b987590eee19bc39985af10d624a40f188c90bd6481c3c1878112351f3680f89288d1b2c4480f8e3480ff15843ac8d7f0e6602342d7877719ca15cc346807f078e0e3449e8b8b03c617ac4ae918280ff0e342b087330baa061448e81e3171e13fc2f58a9f168201fc2dc87c10d0a1692346c573203e2fe44da420983220dec08e808d0d1a2ce43ac82088d1b1a3408e8191032e0dec3ac8561011a08248918bef1a7e35fc39986a10f9a1d6404685af0eee0cbc89783d107ba0fec0e785eb230616e42e3808711751a3608e819106f61d642b0808d1ad232f21bdc11d032e0dec4b0911c86f704740cb837b0d1a2c442b2838d15a11a368fe85650d1a2e024b9c4e108f10dee08e896106f50df61be85650ae626021c7c56d12e90dee2b0808d032e448c8db87330b5e33fc8098cbd0c821a7c42a87c1071e078c02d85eb0f0616e46d085d306f613740af84b9151a06921c7d01315aa158404685af1b0a2abc1c785ea92c304742b08c270321257604385b91b42171c45dc37b02be22ea0cbc561011a16bc1b0901d101a065c0cd85f10bd61e0c16bc2d71fb524ae65c89b30ace337248dc5c7083e341425c4191823a158404685af03221e4c35685f10bd207746c681990f2312fc16bca3f091a3f9a0c8c19105ae361c04685af154a24ca16bc791032204748ea808d05ae078c2f785b91b42462c48d815f1b19246e3b7873310d60dec6ff42d785ae246a48ec5730d1a250248dc91b128a0de4497491b870e2f5a3c8c11d0322407c4b08573070625522cac5950aca15cc48d4595960615b448c437d991a15b44b942d78eba15cc1be419185ae2b5c08e8561011a1e440c883cb0b5e1c9c2978d6d0be10f2e04682098ac235a20c8c19105ae082458587330795082604687910b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ccc75a84d9036e1412599c4e1039a371c75880d5099a2ccc0d78e9e90ef21dc6d7c4cd1d6121b61b383e485931b8c319827b05fe1414039807100163a9474e886d049e0ecc18d82cf0fe20b243cc86810d81141617f804f103244ac82481f503fa1dac1678ea50d8236bc282868121594a8631980012541233e0528eb103a23ab420984db0dc631dc24f84a10d0213cc43b876b10990006000800b119d3a0603a84c72319193e324864f1aea35c40e085530e5d23a674088d6914f3adc0e8c28f03a1211e1f98ea883a318c418186e509920744952844e83a31b94181863109920744952845283a31b94181863109920744401c8a70d8907461ff8eab0026001c00686e5060603344018333078e0b3c31884c900a235bc6b990e321ca1f9402c824f0cf219f47488ea30c2200f49628ea105a23a947fe868111d21e643ee91d7108e13dc0e885bd0ad238ea962c297027d200e31883030dca132440187dd0d89281675383030dca132413780cd1d6e4b14963880906660b3c50252c790621ed46db800700b128167748ea303fe18c43b386790cfa18441cb8a051d5640748bf52c580a60a9a961c3f91d3d4b0636f907ca57f09fc75b52bd8dc23ac295dc4cd018e0a3437288bd1c354ae6031847aa56f0d8480e92b5808a04624efc3c70792277a4cfc397133d4ace1e28b5e9b4f0ef46d344a7894e0e2c1cb8b5ea24f449c5d1528b8ae615d464d51478d5e0cf49455145989a0f4c606454d980e0f4c62245458a9a151439748c995d20f4c57d46d791922552135c26b0dae0a9a48cc919228d3b862ae872e925b16d425c44a792ca0e3449644a389463b842538eb0894712a42518eae90370c0487340c1818e206c8c0407d81821294263914500f94ac61ff8db6a0bb138c82e52af8e761cfc0ff8242a0bb4174329802108cd4ab68178d1ea0e7132483952ab8092111a954c4a323021a14953c849092a121a952c8310ed61b12951c047023d46062519180a5430c34140918ca28b4514279510b8792442a88ec6c922394a7e1dd81c5076926fe94f81d903a626fa94fc90703ae23c28e2cbd707a630aa617cc2f07a62f8a565c6a3159512be25791c4a53b075c810529b8a0e3c1290fc435243d4a6627e85650a35347621c925e830f061c68e52898b16355a6c7c4391b1e352a3cbc4390f2d3ed62d5858b1abd39d63ae879090830ef442045a5890239d42d24e798e6639e2769c6b51f692a7e0eb92891da51fee16e82ab153e1fea94bc25f05494a5675086131d554a4e37c90590de94a4685a844ea4c713ec389926324214a3e114891aa06316c421f9031142d48c69188e68a51b0bdc0698094a51708a4179526d86c24074022926ca5130f3c34e52878bd2454e3c586f493f31084734478785c6454c126471f872e0e3449b471b8e3e1c6c23089f88f031e043c386fe84e707dc1398250a50b0cf48634e178bea385a941c38d16e94a0664e857512e149fe2b78573132903ce51080f313e149f6097801d04d9485e3c08787242d356e19c825b05491e263c487810f0e356a93dcd130de9356e8648d5b1aad25f62b9897ca4f3034c0d54827904e2672939c6a90c0a1702936c2bd058609028a0c6bb22823952935c385004549a639e837703922a34737813085bb0f0416e52659ace43a292ec38d1269494e01f809aa49f1acc11b8ffaa48b08b435985c4a47f16c421f84f8a46f25740114d1389ca344a91ac6ab0de927a60e389e8a45b162c22340cf8f16069a01bc037019d2d065a0840d001148a627291c8a44b1cd439b892e9a9b18146a6521f8d6214d2908c5b309e9482e3648a14a40b0dac8fd51ff99aa26a42b38caea3f70c2c12951f98e4e0dda8f6c3f11ec147463aa8ed722be008a85cc29703fe0dc418f82649dd3135c85c40bb8176016276cc25f053d3b462d8852c9a6719bc9034d1d9d663b440c48ed895672ac4559418d831a062c7744ab39a662ad4561866315752ac668e91d1156619a455851d18cca19bc55c4d1d8cda19cc33a8d1c9a6734cc693866b1a3d34ce33386711a6546fe01591bea3970a4470d51c986461b628e2c4dd1f5d46fe1418054a113162c84451bb81d204da1d7c353075d3d4e0e581349e5318748bf4f1d8076090c11e86b30a913c5e78b86371e3a184c7a94f179e2e184c79451b9a1620b9c1054319840a0c6413251b581c244cc09751b1a07e00ec056806ca35f47140de81a497f3039c5fc51a389b6104c23347798c663f1c3f887790cf138a631b8e29089d467e550844f233b003400988189467467451981d3133946760ec81d711f90c9618b83251f79432e35290caa3331364363519381c204ca8c5c32104d52cee1c1838d1675460e08683648bc316ec2f041eb809207ac1225181898e13ca8bfc049048945e6011916981f240728b2c5ab0f26306a8b1c46b0541404e0359012a2bf181c231865ca2a319bc8a4c7331c1e1c2438391c6960b04342c88500923f1aac11891430b9a17141b28411008e03e40114919960a247c2b78918a28f2c345908571124d2c162ba857316090dbe2ca836e9b831cfc6e0514189461ba2892c5b1098544763028658a21f467c3658482a2033e2c14f50f380922d3270ac7331c290826104838906fe2d3a873c04d233940fe14b903e884b128c21250df899e101422650c381ce) (q (ReplayFast.packedGroup 6 0xe840a88e9f07ee0d2445b82cf03f608621d0cd6f1ae604c493e8bf901ba0dc474e81731d520e841d388b6884b0dc430942898dc23ada0adc299114e3a9a0a7c00d25850356202844e801b00346ba8d71037a053c06a8ea705320c4c82b40d5801a0a2430940cd8b863ac2006c00d1d6603342368eac819b003475988cd1d6a11bc755842502b609bc7518eb701aa18dc1ff84d5089e20c485a905f1096402c752831d0496137c7588eaf0aee3a9c06686e72301003675884251d6e03540068ead09c6092c2128323062e4b6c7544425884a11bc7598eb708d64b32212ceb71d463ae4319830d02b609bc13a84251d6619fc14d8ea70ebe19f444990750fba481412792d71d52201c3408876884b3adc2368eb1095e3ab213ad2bd1d6d056e7518eb701aa109475c815b1d4e053c014806d1d4200f413a9295257a1de20adc14f02b63ab475b86e304f6376c235867f9d424a543bc44259d4619fc753815b1d5a138c06a92dd016e0c8c309415b9d6e09ec0ad88db1d65056e75b815b1bb63ac42368ea1084a3ab233fceb7062e035475885771d5a138c12542899d6e0a2406a87e500da056c759867f259b3ab446dc00d1d611f9613782971d423adc33f8ead1d621096212800d25990a2675b803d1d5600ec750867f05123ab42128eb08cff03540df831f016e3ac42718eb90dc2138475a84c525be3a9c14780cd25b21d7c2eb84f710961f9433f88db0c5619dc2359294a5bf06fc18f8d751ae20a640a79056a5bb06fc30952db87de3a9a96cc46d1d6520f631b86331d5a20f475c52d7819a3ac296ac3f31d3d216e372885aa5a706c4967c3711d5123a63738eb0904b11a4759428781ae3a440158eb1017202ac6ba8d71014e131c26484cb099a3abc7568eb51d7215648d188e90ca60d9c14388251d454b2e3188eb6903714dc09b4363836e06cc74e8e9f06c6206c74852218c56114a861ceb70dce0c9c0e780db00ce01a42368eb30bba051414790c2a2cf156475a5129899644a20e6c1cd0ba5430e48689070f261bfc3c58d56a0a71a0416650519a2628627efc3f11d513d4e50390c29dd33ac406c8e9f017202bc0558eab1ba6461c3db876d09e217542ed864f8b963ad2183c073060e33ba04fc1271dd2027c0ae8eb10992131c26584cd1d5a3abc75a8eb90c9e468a04fcee91d22027c053812702720d9c75884c9098e13347568eaf1d7211a48d18eab0c56194c8c38ea30f5e09f483a82529dd33ac409384c9098e13347568eaf1d72468c77487570ca60dda774c4cb099a3ad475c806710e9370e7eb8dc2919b035423781c11d5611b47568eb107fe132475b8577095e3a9c27280b705f60c741908ea51d4607f431b827b119906b60d681af1d3a054c2a580e7026138a6759815322cd37e62278d138c6e3ada40dc0511d4e0334141802b00b21ebc4ab907510363a8c17f81f71dd2020475c836709ca137c75a8eaf1bf2437c0db85371b663a7240dcea7019a0a0c01580590f6a20243d78957098a344c3158e291d72139426f8eb51d5e01d486f85370a723acc0a8927d17f20dc474e8ea9036a206a714cea7050603341818a050dca382c19982d11d49344e8558eaf09be229c75c4a5180562892178c20503fe0bc406b831320b20bda103c207040a3a9410680d71d4e0bc4168846b1d6e14cc94a828514a11c7606a80d70e333a7c1fc8ea68cef07fc14b82668c270fbc754442587fe132425785770c263a9c06686e70cee18dc75183210e3a137c75791810e32109238ec0d5049519ee06380588cef48842274577895e0034759846f1d560ffc0ad80d5099200a47509295006a0a247148ea3053201b41b2801912ea18ac92f844f14c6242441883910cf512be0068eb308de3aac1ff815b1d7207443708ea7005215dc750400d801a12ba2bbc289259512be224856108e1003606a803d0cee003400984051d5e12bc2bb84df0e3a18dc751832104951c7606a84c908a614dc29c8eb5037a053c8868bf9016e344c43a826f1d3a0c847538ea9036a3a8c0668fd8895f00f433b84051d5e158426484491d7207443188ea70ebe1c7422985370a723ad40de814f1ea6443409884af20320a64074852f0cb647fa38ec6e10c6220c43b388db04de443233bc71d1d7218c46db86e110621d9c46d875f04de09fc14486771d463a84308887383fe226a38ec0d5099215dc227844d0c6e14e47518eb5064206f47ef457781aa132441890b520be212c2bb871d1d4e4b3c968471d81aa0c5c1254577a16a212c418905f105e1c7406a84c9016a139475a85390bae4b44753875f0aee04e4014806d1d4209bc14c8ea30c6e414c0fb88731d520d9c82852d1819a1b9c27b52cf8bae3ad40e080b705f60c741908ea51d4607f431b827b049d4b36759846f1d554b2e31892951b6e48869108678a593013c8eb88190106004c24552c789b6196a807c073201d2a8e5518e9ca58b09ec75b480384ee1b94186864309ae200c32184d7216a439422780131f853ba6066830d04f23ba2064c0c903660b22952c4c91d612cce5998ea520161fc43cc86c10d021a146378eae966707341d9904a813b0274319827b20161fc43cc88770d0a233c75748078dc618cc13d82ff009e07d40058013000a07f4752831b058e0b3416783b306663a7440390b521c636dc02c8ead1d22) (ReplayFast.packedGroup 6 0x190c06a4255898a122c20284011d5a3aac23584691d223adc3cc82811c35037e26280dd003a138c27284df1d5a3ad475785a102e6101433e40cd82b63a8c02780e71d3a01c405380dd003a0f440da80cd0e320c3c3e980df098a138c27284df23ae3ab475a8eaf010616840b984050752095424540df819a1c640738e9d036a0f440ad8ea300e203a4053801d07e635d46b880df0c56235c7568eb71126229c7528fd110fe1a0434a8eb51d5e13542d092c8914f06d4053801f03fa0ea4807900b099e1fa475790d3093e1a0415a489387e609ec1408ea702d23a4243fcfd10d26224c39740df803e033443f871901ce3a740ad8ea301d21f9436e804f07e635d46b8868111261cbc34980de9127156c2e9487f819a1c640738e9d00e2029c0da815b1d46013c00f80e90fca475c041830f0fa60f4406e801d1aea35c475a887f1d5e16840b983a91d4a3f4434986810e5e122c2028ead0aba0fda43fce9d093e013c340869501bf037c75247e59aea35c43f28eb509aa13447568eaf0fbb0fdc3ee8ee08fcb1b1c9528eac8d8f15641fb430f819a1c640738e9d036a056c751804f00e203a40538d751ae205c41578eb51d6213242638ead1d5e156446b91a2855f132c75840cd8e32033212ac6811fa23a92066ceb901ce3a740da815b1d46013c03880a70d8e1f94895817119de417c3b190b504aa14dc0668ead0c86115400982ae819b14dc0738e9d036a15642a78eb5019a3aca12ac0e71d3a01c405381b502b63a8c02787e522561dac12a8eb5061e201e3198eb6861f029c8cc8681061d09560ad8ea3009e039c74e8071014e06d43f28cef216a44ac82f801f11963ab4321836b10fe09523f2c4d909ae134c75a8ead1d5e15648d146c79d72056c751804f01ce18ac1878daf0d0218ac75c8e9d036a01c4053912b0ed61b1a187c0e71d3a0f440ad8ea3003a3f44752836b0dfa1fb48b98a8282b70fcc6ba8d7102b6048c1b88ea9061e097c1f783f11d4e415c74f430f8e320074133826f061e3ab40738e9d02b60dc475481b500e2029c75884c907de3a9c70382991d423a4401590e6861f039c74e815b01d235d46b883750e5e048c095801f0c9a0fdc8d184671d723abc2708eb11d6a0a242d08cfd132236641cb8cfe82b703a400e8d751ae209b40ad8ead0603193432a872e82b735c46ba80e9003a09b42448eb904ca039c74e80a70892056c1808e910e320c3c0db8eb509ba3abc75887e514091c660638eb08cfb122c1ce9052861f35c46ba848906023a4475c84d704de18ac03890ba86031124006867d0e31056e6b88d7501d2007413684891d7209941808e9102b63ac2180c3f3016e02e46b88d7501d2007413684891d72135c132826f0c56039c74e8071014e42ec1f980b7036e06bc75a8e9f1b9e378c50240a7803a35d46b882fb014e0c3c75c8301100e09b2180c30f1d72029c6ba8d710602201e074848886030c3c75c80a705f6007413388071d4e0c049674877829e3a42403ce0705323a8474887b11d611f96756826d04ca4244315826f0cfa3a845288e90861f0c3c75482fb07e60f941878ea906e2029a3eac3b31d391f460738371076d12263258e24839b174c75a40a785f600741f98ea3061a0bfc1828eb91d4e3a943f280a7058e30dc36c40a79d460c14752830b1d52007c00b87e5061a3ae400e8d751ae21a4c0538eb5039a156c6dc40a79d460c14752830d1d721a54757868106163aa440383b31d3a0e7417f8ea707e60bec3f281691d22379474f8eb1014e03742d081730fa21f5487180830916122400384051ba63ab423480c31d65201e75183f306163aa418290711d491f96751830b1d520bec1f983e3061a3ae426f8eaf09c63ab420284e51d6a0c14752830b1d52029c06e839d07663a740b987d1216a37e23eec4df0d22127a3ccc1471d6513c62668eaf094613c43428401254d12b6319830d0502093c3f8879909591ec613783f31d6e1ec473180d91d3e3f7c1b889688f6b0fc406c8e9e8f63138c0088eac8ef313341878cee8ecf09e485443ff9d5a4b2c75683ff0992113c85a884b0512203a183ceab1d5a0ffc2648051018e0fcc26e87671d721de474f847501ae05a47318df3062a3a8c7528ea90c8606c494883068ef33ab426480c707e6003406c8e911cc63a8c321830d0c691d9e26e83f3062e05a423a46c5a5a23ada278c0c71d5e128c26384f08d87138c1f986bf862e05a233fc0c71d463ab40fb8fc30fe21db40068e9f051241ca061c0c30286465a33ec2990cb519e603982d1209115de1f982fb060605a475340c7818e032c2bb463584fa205a317c281061a4a822e1ce05059915de74f800d1d2113ce0068718895f0a3c7534347868e3a9a1f9c1c9037a3f7c74f40c587e63a9a04ec0b71b8e0c7c18a8ea51d463a9c03981fd107a031404e8fd8895b0c3426286c487ef138c23343a7850218dc50c43a189ba3ad2125ce9f04330dc47ef41fb81b2092a008c4c9005619ec3db876d0f6a1d9c3d787dd12ae031c0088eb90dc218c46db84f30cf242ac1ff84ad107e1e6c35f86c506122cba008c0b3005619ec3db876d0f5e00444ab831309be13947578eb52156437c29c853b0c5618d431785371d6607ec4078e9f02a20e820fdc62b016602bc015867b0f621b0c3d78011062635bc6b986df0cc6))) (q (ReplayFast.packedGroup 6 0x3a9431981b11b5e403a141c323108d09de18e865a84eb0bfc264863725a2212c85a90e51109095626f86be84973a7c1f981b3035e3ad474e84dd1ea6172a124c00d1d3e01c42ed85dd1c523ad20bfc4c9108905467568ea305fe031c26288031d72137c2728eaf1d6a0544689919e82a301c41f981b31d3e00340a88e9121be20c48b0905f0f6e05fc70d4205864e3ae426f8eaf09ca3ad4202807503ea014406384c500e20fcc6b78d73049207fc1028ea11d4a0bf4168824b0cf244ac6778b490dce1fe485a82b1089a113c343881b0a7a14ec31d83a5259d092e05a83f304960d8a0e6cea70dce4b5c27184db1d723abc0e681ff040a3a84752828511b1073626d8eaf09c23ad42718eb925ae01c4136826704de092c0e68876849706e496741cd809a01d418184c510b6439c6e980250816008a0dac1b51d6a132c0638e071d4200ac02a84e309b63ae47578eb705161b8402c80c10f6e3aac3b684f70bae20920dac4e100aa138475381b50ab2119a0dac0c700420ff420584131d563abc26381b504de382c4ba8ea51d721b9495441b588163aac01684131d5e03043738eb680ab0fcc731805381b23a7c0a08e071d4200ac06c8e9f1d62014c05c807102e6426413787b100aa3ae43db82890eda203c0378eb482e7036412540c3805602e406180591d3e0a0c06c8ea682e309e417f92d700e20fcc87190e51c3647a404141678bfe14c20adc1471c35054603883f30a6e14e409881511d65039e03883f3026204bc2ac83671d6a3dec0b080cd873a033206ec2931d6d03360c18e9c814f1a548f3409d9542467422a408384f21d9c002808080e3029c06e801f1aea35c407380e91d3a01c4041809d019a3ae418b8323063a0c847538ea91d4a3a8c96b83a9009e056c0b38ead0d8e3ad43ee8eaf02e6134441d41678106033475c83171d4e0c84751827706463aa418e8ea51152020c0668eb906423a8c02780e71d3a0c8c754831d1d4a0ea40fe83171d4e4b5c04e80b500e2029c00f87e921ca434c67782b5099e1a041d1415b8106033475c83211d460c7475283171d4e4b5c1918ea9016a039c74e80e91aea35c431588d71d5a3adc13d88a6819b020c0668ea7062a0c441898ea91d4a3a8c0ad87e902ce18ac1b586fc82cf020c0668ea706263a8c0738e9d062a3aa41888ea507520ee475b86331899056e0738e9d0106033475383151d520c4475283a906263a8c0fe80b5014e007c86982b50d021a141d140cd8106033475180df863e184a066d2c5013a020c0738e9d00e2029c0668eb509b2201c96b900f1d4a0c6c8308ea8819b36bc96b809d019a3aa406f8e91001a4b5206fc09d01ce3a7403880a7010602d400f80df1d5a190c83040df8ab2119c315918c819b4b5c1648eb6813b020c05a80ad01ce3a7405281b7035e06d475a8e9f1d5221d40068de5063e3ae47488ea71d4609e41f9809d1d6d020e1f9815b1d46020c05b80b901be3ae40b38eaf02e23a7c0fd8ea7019a233c75b40cd87e6020c05b81711d3e373c06f8eb903f63a9c37284cd04aa02e40668ea902b63a8c0738e9d00e20734282417181be3ae46d78170839b037c75c815b100e3a8a0b8c0e71d3a06bc0ad8ea301be3ae4403815b1d46013c0738e9d00e2029c1f98083016e02e4895876b02ce3abc06f8eb9003e127c34082750d81059e06f8eb909a60fcc04180b701720334754815b1d46013c0738e9d00e2029c06e81671d5a05c4095855907ce3ad41ce81b7107605ca0b8c1671d5a037c75c84d304aa0fcc04180b701720334754815b1d46039c74e80a701ba007c233862b02e207320b3c0df1d72056c751864306e5037e12a83f3010602dc05c80cd1d52056c751804f01ce3a7403880e9014e007c6ba8d7107561a042458eaf0b46037c3f2872f0d260f947528367025607f420487e921ca434c24a8cef056a059c18740df87e6033406f8ea88b4735c46ba83f301d2033475483ab09163abc31588d706e63ab2245c69101be1cba1d5c083019a3aa4074801f1aea35c456a862b11ae3ab41b983a3893e3aba1b9c25507e6020c05b80b902b63a8c0738e9d014e133c8cf81af1d3e003440b8e9082e3013c03881b70b4605c41b387d307ce0e740b9430f8d02181424583f7080a3ab212ac08302b63a8c4498eb681bf0dcc1f2408382b63a8c95f815b1d461c6406f8ea5098a013c0738e9d00e2029c1878ead09c2136c2718eb51d5e3ae40db85a1150a1a148eb87af01060952187c15b1d461c6406f8ea503fa131402780e71d3a01c405380dd1ade35cc1878eb909ca137c75a8eaf036e05c467788190fa642d431e864502e6437c1d183ab23810c3e0fe84c501ce3a740538fc30c861fc48079161036e19f475a840509ba3aba06fc4c502b63a8c0738e9d014e037c0db81af1d6a3a7c27284e1001a3ae47568e910c8618d206fc4c5015e056c751804f01ce3a7403880a702e244ac67791d70fa6417c3b590b50106037c75c830f09b6137475686430cfa004c7e1826f258a3a9c3cc868122fa1b023ccc01d059a0b1c172836506a20d2a33ec4c5089d0c3e0738e9d00e2029c262815b1d46013c0b887d323ae020c06f8eb919de42d406e801d1d5e19f4166839d02e60c3a33eceaf1d72131403880a7009e475c0418cef21c642d434082550b420c3e75a84e11d5a) (q (ReplayFast.packedGroup 6 0x34748854f0ab23acc75a85d702e2212c362400180e63a9405280591d5a004402a8ea305fe0034748827925ae01341f980c119de01d475784db016e0c7475c80c50c560002062c0551d46201c4764073814a004402a8ea305fe003474892d7009a01cc67780c1801a3a44008805502e23a8a052c0591d5a01c41f980c1014a04c2060c0591d5a01c41f9809f026e02962ac82af1d690276689809c80b33ac400880551d460bfc0068e9104f24b5c2648d13102d015602a80df002101567588011064e003474883f31d6e0a4405b8055039a3ab40e88205084a09b202aceb700aa117c75640558c5613140068e9100221b9c96b83f303a23ae427284df1d6a3abc85590b522c2212c3db92d1101e472c2ea8e9f027207c2008cea700223ada016c02d0181013e25180c1080219ec35d87af0f9e121a00ac5d7117a19ea008c00d1d22004431580a500aa00441f986330c6e3ae47568317002900460068e910526013c75c800d1d220fcc06380111d46196c02c8df3016e3a9438c831520163aa43f6907522e61ebc0624011818e0fcc731845f1d5a3ac40068e9100e235d46b880111d4242440ff87571b863aac0bf802d22c21edc33d40c7801a3a4406380559d4601547038ea100223ab40da8eb08023003474880111d61031e0278eb9001a3a441f9830d00b237cc05b8ea50e320c548058ea90fda41d48b987af018e3ab426b8816818f003474880c59c3604e40734059861a003474884c50e32205c75684e109b63ac475a8eaf0dc23a0425681b7037207f474e8ea91d4a0ecc6f081f71d41013e0068e9107e60c5c75880b7018e131427184df09ca3ab47578eb5215601d441890b520be01640528a2500563a84703804f1d4502960068e9105020a2c7518e071d410166758800d1d22137c75784e31d5a42ac8b087b71062417c85a807509ca3ad426280c7062e013c7518651014a037402c40a5801a3a440388d751ae200b401580a39d563a84028c1ff1b85013e0068e9107e637dc1d3886d1d5100361f980a31d72003438e814f1d4e0c5c02786cf016d00360528ead1d6e0144751800d015a02bc06b88931d4e3ac41248274801b02947568eb700a23a8c31b80a31d72003474f83f3018a0324753831704aa3ac405b8eaf099213942028eb5089e3f1440740c99d46029475b83f304f6032405b81511d6103260518eb9001a0a0c74f40c59d6e1b7c02788e91d4d013e0518eb9009e0c5c1a5405181463ae40278eb7001a3a7c1f983212316382c4ba867725a63a9475080c5016e3ac417880510dbe1b9c1a34051801a3a7c0518eb91d62139475a80c700e602947568051009e44a417e8bab1d4d031603980a51d5a014475b80b901ae3a9c75882fd05a20a1426490a0814b028c75c86c31d4e0294758800d21863a7a052c0a31d72138c1f980b7001a3a7c0518eb906463aa436180c48147013c75b8071014618ac31986311d463ab47058ea51d62031c26686e1014a3a8401d81ff00460ff420584131d564aa475740a59d6e028c3188ead0c663a8c315804f014a02b41038266814b3adc02780a30c5618c47568eb10dc2133406386331d46382c7528309001a3a7c1f9846b08da3aac75985dd09ee13c442684db1012398c753828505a20cca051ceb101923acc0518ead1d6e074475386e1018e003474f846f1d5605fc1ff90b51d6a212c18380a48193032447680a31d5a3adc37080c709ae01440068e9f20e6212c3b690b5089e114c20285370a723abc75a824b09ba15dc8eb40c981463ab475b81d11d4e035c37080c709ae1ae40068e9f07e6196c73180c91d5611bc7599073109642d42278453080a14e41d08eae8193028c75686b90cb63adc1f981d11d4e035c73186e1018e003474f817f07fe42d475a884b09ba02968c08eae8147028c22f80a31d6e3ac4370800d1d3e138475a85db014a342c23685ea814b1ae40518eb71d621b8405280cd001a3a7c2708eb50bb6136c06481610f161abc35586ad0d4606ac58f8d0118ce342451783cf041e17dc251878682c31ae437a878f072a3432066c00d1d3e138475a8eb10bb6013c22f8ab9155203268a5879322a502960518eb11d6e1b8435c804f064e1be4052845f157102961938eb1016a3adc13d8ea308be0732051ceb7014612bc05183f301ae398c95f8ea281470fcc0518ea3029e3a9c06b8e628147003474f80a31d6a029475480c501463ad40068e9f036613642bb83f301ae37cc7528719201d029626c8eb7001a3a7c1f980c91d4e0c540b440a39d6e15dc0068e9f014602940d881af1d523a7495e8b32814713cc2bb83f301ae37cc0b48ea5062a3aa41b5900b0fda45cc03883f302c203341ec404f8e32053c753829b1d420a6475181f701ae09bc75b800d1d3e01c41f9828902d2131402780a3061a0c2c1828eb11d723aa475286c304aa139441e8ead1d5e3ad420285db089e20bc418876320be09441b3881b0b7e1684551404f9d6e0fcc0a78ea7051205a426282991d4609bc0068e9f009e3ae436184e51d5a3ad431b81b3233d013e75b83f3029e3a9c1448169098a0a64751804f05363a84137800d1d3e18cc7e390e5056233bc0d98eb5035a1384758867f1d650ac675b8ea30c661ae403a88ed258e3aba144c14f1d4e0a64751826f1d6e003474f82fb062e0c541888eb91d52) (ReplayFast.packedGroup 6 0x16c427c419381c2064a148c2c304150a360e283e4851740846ca85e0851317d40a14287820a05720b3c6a502cd0a1680e8361021204fa141c0130cb10a062b18c4884fb0e7c438427b8de61bc43c642799cba04ac6ec4275878e0ef44e642738e6a36c2005c4d30015095600c801d0231094e08780fd20a90346068809884a3127c25d424f85ca00ec14d901d22b5092e14c82668493011402081a884330aac89e42078c821c3430a420581ca46520fbc5ab021a14bc0fac5090a1607c67c7836483a3370467341cd81c605f204ac03f012906e61c68b98836f1e4c0a841b59de62e520d9c0b5062e0c446e841b180420b14165831d20b506be2b78c08835b007400b824082ff1aa415e82f682e713ac3744171883612720b4c6ad0f263e820b0c6af045645aa0adc6a32416353463b869682a31dd46c5414f9fc2450c6238e512481051e36688908287108430a40e78d4e1b2463687850985037e1b0823501bb04ac01140db8e161c1c67640cd8c0e118c32b40c988c23f92063c1e70bdd03160788cec81872cd459084eb15fd02e682680b90ae615d464340c1a4fe4a0205cd04d199241342b88c90814b16ec66f409f813e266c4bb85631309028e0e38182813f027c4bd896c813f15bc86a409d8162099a041cd791af63182040c507247d01d607e8d6280e70f3c17040718e7e1e32037c4331da10166359853080a70f1c80d404f846a04541b2404d8d4e1ad4046402b8f0a00963c184b8802b1ad448e40138e4a0dda008c6bb0bf21fea006c6b3045a3fea005c4011b95001e63784ba800b1b5436d84df0b3d0006000800d1d22001c06c8e9f0282013c00990750002001c00280b9001a3a446ba8d71002a0d9c3ac80251d460044137833b08123a94005830d1d721e9c39790510aae3ab2005c0251d46004c83a801506ce004413784091d4a0004003802b000a1d6402780d91d3e02e40068e91009a020400587df06ee06bc3ea4011804a3a8c0068e9104fa0042027ceb1000a132426591671d5900460128ea3000a00540938367002641d4000800701b23a7c75880b9001a3a44026801111be10248718ea50056013c75481b123f60c2c3bc862b0fbe3ae47dc84c70d2a3aba027c005024e000400380d91d3e0ecc80e81a30f22160c4df402b804a3a8c0099075002a0d9c2048ea50002001c6f08ea120de3a147544025802a00040b98006802b001c0028001001a3a4400a8ea300a61d54012401587e601c40978001000e0364002800d002a004c4ab8eb1000a14dc2648d1308a500961f98071025e004c4ab8001000e001429b80ad001a3a446ba8d7100a642443158ea1005600947cb91390aae07d4756828708a50096000800d1d22001c029862b1d620364002853704de18fc00ac15d0a9e3ab2009c001000e001405c800d1d2201c41f98d751ae21ebc0098ea300a61d5400a8eb30a8e409c012913923360162012c001000e036474f801304323a8a00ac00500020034748800700263a8c02987550f5e036474f80b900e235d46b881430186461c05140138f5e0034748827d0023000400380d91d3e02e40068e910282386a003c005000e3ab42ac8eb50a9e3acc0068e911d4e0044751817110963ac426585d70d89001e75380111d460bfc0068e9104f2001429b80070f5e255c83a8d13049e004c2284007801a3a4475380111d4609e400080b900e20fcc0038823025d001e0068e911d4e00447518279000a14dc00080b906ce001c75a854b00e9001e17f800d1d2209e400084d5002a06cc74f8dcf0cf6020c00388d10fe1005600080b90139004675383f300e20044212812e80233a9c0028001017202b40068e9100e235d46b88127009e3ab42a785570aba156475990271f2e3ad41368dcd04de118c75c80231d6e136401286e3002a0042027c005024e04e47538001017202b40068e91009e1ebc8df8ea103fe099402cc26f1c35013e4ab8005024e14dc0278eb5001a000405680550c5609aa02ac4d512ae114a027c0050a6e0004056800d00e235d46b885550ab601bc8138dcf04da1324910400580e20fcc09b804f1d4e00142128ea2800b00147568d13009e3a9c17f800d1d2209e40028ead00e20fcc09b8131013e000405c8816809f0014756807107e604dc098809f02720d9c00080b9001a3a440278ea906e23a8c13e8e1b0f5e41d4828404f8f6a0002002c07107e600143df8e9f1fbe01c41f98131000a00347488137013e04e400084690f7e036c7748eaf1d6e0a4c8d1862b04963aac05c91870f5e41d41b383711d461024139862f1d4a3a8475c8de10d2a0ecc83c400580e20fcc0988001001a0014008cdcf02b9001603883f302620004006800500223a9a002c00d1d223acc03883f3026e04c404f8139000202e4057832701b6079c1468e1b0f6e1db400286c4802303640ae40058bae193a000c00d1d2201c41f9801100b23ab47588001000a13842718eb51d7206cc74f804f00e61efc75985d72575013e02c8ead001a3a4403883f30272051c098854f1d6500160398eb1014a0164756801100aa3a8c17f800d1d2209e403883f3026e04c41b3813901821ebc83a84090102094c75280050c56468c42780b71d5e3aac18e804f1d7103060068e9100220154751827925ae386a03ac15b1d6501ce75880a500b23ab402a8ea30022)))) (q (q (ReplayFast.packedGroup 6 0x163c44687830f0a3642327c5b30a59191e39287270b1e33d2322cf771ece1a1479d46438e7a0e1431fc527077118ee30181ff0b8918d600f8633a03a21841b0462fa2760bca30ecad3173117562d585108b971ac47fd44f783860732268cd3f099319c456344b38cde19cc56244b188b611c2198c32b06622cd224fc7330e6a32a2134c7452365090e35790c8831b162c2d5852c81731f3491b409f8172027a0a5c14b07060dfc54d414b94e60e545f0402f805e0a5c0ff818d0296090c0a5829703fe00ec13481231136311c80e8f1c8487407412144638946140220cc31905c10fc61f88c05072a29da1f8c38306fe2ad2178c2f106fe0e5450042f1937a0e0c4e3418d85e200ec14b806d015a19dc3ab8029005e4abc0ff8243203a038431e802308c2063469642438076090c2fe8f1c863310646e0424f8d6a07ca017c29700764abc235802f00520bc403680ad0cee1d5c0c6805101c200bc01d829700da02b433b846f0bce40743c8418d80da02b439490f70cad035656d8e0b0769032e92582be817b15942b78a98805f00bc237846b052e07fc01d910d2172052c05e80cb2122099413480b1016a0c8437c88730c3a10e488888ef01aa17442e584d10ebe0fc477c8d1881ab174c2f740bd8bce492c134407d95860cbc52b402f805e0a5c01d910d1e1642e41f88f6c805f18d431980bd064240fc0ff829712ea192c017807d00764abc72890b901d200246df40bd8c6a0a5c01d81ff017a18bc13380ad00da032e44d81231ca102f631a829704d211bc2f3901d033101f631a829703fe00ec206807d01960c641328269016a02f409f9273093212cc25882f4817b103405e40cb881a18d414b81ff007618bc7058267016a226c05ec4352196126203ec463086a18ca017c635052e07fc01d8e072122226c317842b086a125c01d8297017a424431a81ff1136035c70482cf1c0e18bc32582ed06264abc960910d1bde3b7475f8f090c7600bc0c6807c817b424414b8635007607fc014889b086a10ac06b8e09059e381c317862b05da093c235846f0c7e132406586430dbe1b3c6a68499017a127c27b880f1efe175409381250ba102f64258849216a436406a8ee3017a3b2a321c31320f918fe14b803b221a42e48f68f068c7739440758dbe8c5f1d5c31a846f08d60a5c01d907f0c5e195c09f878b0d6a1cb4303852f088d18d631d863507e20a5c01d92af06e203841ba8e5b00a118f60a580e1226604c231dc297017518d60a58297105a37bc01d92af03fe0bc403680ad0cee1d5c0708dc28c5f18bc319c29703fe00ec44d462fa0fe17f423585488c270fe47a841c18be207042f445df8a4e3f722eec7711c2d176e1c684c68bb326cc1c58bae8baf1dcc62c45cb993e345466e8563197116fe12b829c85771aa430682bb0b8116a61148364848f3eac1238376871f15941c7446389be3eba019c463144e00ca1e9c3d31425168e305860d0945168639e88a4807300e4935435586aa0846536820f04222b8201ec03d088d167e5c0856516e515de2bb859f12a615944a3459f8ace15cc5f04577928a2f242b68bd48ae334dc69f86631a55157e65e85711a3115766c683de81cb1cbc80e80e51b85156e53a8a7f0ade29c22acc78b0f0616a22abc7930b5a1bfc25f80d30aa908e639b87c5032908963598239044a39420a1c42123b2050a2aac4bf234a12e22a3c2bb0c1a38d229ec2bb0415023e285808e8a77095c15145398b2201ba298c733240d141642a8e2289e713ac37744f1886a113224bc4df092d08e62a48c47047214d21d7c225223d05960b284ff1cee0eba26ed21913c1136610e822b004503ce1cb892e81e3136407980f101de2dc226cc97711f603d449f44d79a7e13ac64244d5a1362e5a269cd3f06622b1a1e9c3d3140513462688ef10dc63c32268c6e70dc23bda267c4cf121a0e2c53444cf87120e4c49e44cd83b2074c504408f811e045a265ce1d06bd131e1cb893c898b1314531838b121113161c98389126d12be38f89a307162e82256c38317b5128e07d810b0045127e065907289171cf494d44878d46443a03fc61100fd0476308811c88c7132444a424b8626092a066c7550199115617485d888a716c44cb43eda05a0fb2228c2031e5102ee0a591b4804f009c05d444f8eaa457a0eec75d03b9113635288ac884b1a8c90544098386412a202c7750e461ca436a865d09c631bc8e4800885670f1c15944018d46279a19bc6af066d0d561aa85de87ff005c41a43f38e7e39b202dc5ad00b50f9e35991e087b3120c2cf84e3215d0ee6022901487671aac367845f23ed0eae2d686b115bd0e9e3c99226874b238484543a3884215bc93243a1a48e06ba194c3290d7a1baa1cec5f50502198c780814286e71ac421f84311fde1cb43019211127646f21b5cc090ec21c34739436388f6213c23c434b8f1e427a1a3c5fd1fca195c190830c86771cd46764333885213e218fc10702b90c6e2cb815c861f05946a9430d89ca1b62185c4ff1c46169c0768646860f08b490f40c58e6a0312182c4610eaa141c2af4303884213f40788e4e85ff435c1bc838d18290bf66fe8ad685f734dc69f86bb1a790bc614b91b085c345e4084901c85a30f3c03d8fa305c50b2621a8fee856b324c2b989868563167c241831d0db50abe93d86fe8533) (q (ReplayFast.packedGroup 6 0x38495b488d806206143c48845110b216c1ee880891031b8c07480ab0a22006c207806d08e921fe01888bf030a1e2437c86af17de2024422487799a219cc54e478988c2160423c84710f1229ac369803d001e01b428680cd015a035c87b906490eb1cb4303884d0a5d21ce6c288718c1221b630382e0909b045442648618b62110429784f9085a128a220c5b10a123e5425184410a5921763c980af2525216e5fc83b684eb0f2413a484787ba30dc0464845830a39d2420c79318d91f6e377901c8da71e4c35683a7055e1b4a37bc78b0f0a1bda0c2c031030a097c4018461025604b48e8920300c60a84024847489b7136c497856d16c5136e2b285731261061601884db030a1f6c4854243867a090a15ac2b50aca15b44bc48038d9e117c32d47db9e32165c8ed806b16ca4a5c22f834111891e1e90480b689b7097c3ab880309b60dda10dc3c913c906161c681850e3606141cb890b0f0e250410d88fc830b39ac018875704be4474398812323b601ac1e88d5b252e0a8c193833d06823e3c0c2886b1dca2b845cc8a9f13e51c6e38d8ccb0aea261a38dc5691249136e0e48f1907c506163ab8185024a023405b82b38d46136a0c2c12507c500c638d80310ce619bc15987db024e0612159c2b303090c7e0f1831e830b061438dc0310cde1b9e3328d34896703b419d4185830a12ca2edcd85089221720c2c397030a0e3412f8757006219bc422893c830b210401886650cde061469a44c78e62216a186d1a308e9061601886730cde0c343ed85db006219bc18686e7030a0e34263821b9006086a186c30d096712cc018463f82ba18fc6a045db806219cc33785db138a00c4339866f0e361f6e1cb890c8bb70c3401885db0cde0e5c47c45db8f0e00c433785da8dcf1b9c663856d13311b9e2ba856913050c36018866f04be048c735806b05463e3c6414031908e00c409387da806319a4018899f024e211a018c031108e049c33a85810dce11843ac825f1cd620949288ed70c0a04ac7c88023061a018c18b847700920a82423c8471a51216e3b68640909b0404011484ba0aa3612423c669108e3482062c4fd018921262b6856512dd0746091873f101e0742423c8470cea2ada423c031108220ec38f4845905e0dda420ce6b04be01ac091929705461364141883d8692031e58580c685071d5c141483ba3b620be0e4880982620c56070901c85070c5418b82828e371d7480f88088bcb2c2c2f540318bca1c6c018901f0fb70e5c4d047878eae407c80e863506c2097c4308377089e2c4238dc82f0bcb00c487585e50cea407c373c3971211179601890eb203e19a480e836110c239ac4cf42b384be113c3ab871b104a118439486090256008c03182a31b8611d20c7c38d16ed00c6018818f1a0619d455386691a02200c635418f9a5200c433a8669031e270451a8803071a27aa0c7c03105662ac441d8361203a0114076873f0ebe19d43bb83c9072e075c484900701f22a4c0e884fb22b21f6c40f887b031e17940af86e70f0e0eda41dc75d10130e346d442b3a1d63c941b0822f043e200c3348b25079e407407683610e7e1ddc4cf81d7200e03e46528809073e02e4666876d0ffa207c15948098e62346c883880c90070d841178f250e7e1ddc3ab825f07fe2d4c82a88d31b091d963b78d248bf704ac7c740319a5219d455b80311cd617ec1c6839713d620d447a45fb80621d7c875821b9cd6097c3ab8f2506ee3a140bd81c903de0f8c83b8323252e0a7c8c490fb08da3e3c0c3c0e1030d00c669486690cea1d7c40487311a36340447588ed146a31043b783c30d361a643cd836d10060e340eb910b1e4a1b9c37084e909da2c9442082ab05ba0f541eb82df0d1244ac01885fb0eca086a41ac06b101e2054418c123004520be1c68b9e901334a433a8ab71a5219a43ba88090e3e1cfc4cf87570c0a097c412881b951a2c4a404c06b21d6202440d482584be495a411c4e1016d206e3348d2090330d8440bc05108e9132e27e80f50996146a40ac257043e0a8a407c22f1be9202639f87750eae181412f8e6b151a3e3c1514807a03a20541b04803871a2e6a3fdc2051e091fe63c584f88fe3143483247ed845e203480e87e981c604623f2c491005507de2c681f68fbf03e41b247dd879e406a369c7930b5a17c226dc6d31f76136c50a41c7838e0eda041c07b01051f56440879b24791f4e27a83650a16142411a8fbe8f9f02b47e647cd837a04d23e2c0af016607a20ddc5b30a5e142c0d4c1bb0351076e0ae81db026d1efe5fc91ae8f6f095c01147b584aa0d923d8c17d039a1e660d683648133034c04c478f8e7e05a2225c5af089606dc08e478d83ae0aca3c3c3d107f51db627e856522b11dae33784210eda1daa3bcc1051b550e8e21083a30edb1c243858e370c291dae8f290e885ef1ad404882f68ecf083415587f68ec713f485f471d873e1cba38cc0f916a51bf607686cc837706ec0d546f38ee23ec2378c42d05311bbe087898e8dd309846dd46e581c204c2371ca8d02611b36383870f1c251b1e27e833a8d8b3ea432f46c38b6e1e32360c6bb24dd068e04b81a28d7f08c484a46bd8ee2190234bc6a10e1a0932349c0910d6a0be2348c5ab18351a1e2b28fe88cff17d433186148cfb16ac944467b8e6645b233cc6b1087e16c481a46778872) (ReplayFast.packedGroup 6 0x12d42ab476d805e11da390d1a314851c5e1e680f50675192e2ba856912fd17863d6895c8a4b3f5c4c444558a4a436c29285e1066e115487545e18a4a341c29290db0a4a192c8538cab0bc2407c87545e18a4a334451c81d7071a2e8c3b6887b0bc233aa374c08d0c1602e2341c9930ade25ba325c525024e436a2edc12b256d149601c86650a4a149a2e7cf010499152e1cb89948a4f0e5c4d545258cca00e40938cd71a1e1494658900708c914962b48665007213f41c68ba9203e456451e887b03ae17846794523a3460f62290c38d16f111961c68ba888ab16441c8c10d106a10a47e043378072039a173c6af186e1bfa0e5c021003609020b8cba9072226aa073c0e702e106162c88b6482e32adc3368d2081cf19943398abc81bf28e4594807b18e50256367865680bb1a8c36486f4807300e40e59007039600e40c2803100ba152c08a810120aa039c04a80df08c215ec23840e7812a11842bd848b08ca2d0423840958b9219f40b680b50d9e217202ec1cb007200c42a581150202415402e87750d921ba4033405d8062061401c81cb00ba152c06f8757022a040482a811301ce01b423a8c6f204a0252073c7570072072c2a581150202415402e873d01563a143bb87170dc5025639e809500da11ec29283710e5d037e3ab81150202415439e84330a4e056c409872f12be1df43bd8e850dfe01b4054405d80721cf40c287570062017407381710a4a14ac294872f0eea1df4846800918de037c24d41718072072c0c2803102e21ab42d890250866130c314847518de353422a836482e31d5c01c81cb01ce01742bd818500621cf40ad81710936002439785210a461f4c17386f906ca2d54017905d08e90b9e3ab80390062056c39e849b001206145f786e281cf072c01c86090c0e150a02ec1cb007206143ab8031060a0cdc2e787751a9a1b24212911d02b61be4374831904c610cc07382e700b9173e01c8305066e06143ab80310b9e176c29386498c7a11ea2edc73d20521cbc0b88d6a8b9f1d5c01c81cb060a0cdc018873d00de05c424d80090e5e176c2e78f948bb710ec23d803b06c90cde0e58039030a00c43028609066e21d4401885b0f161e1432586fe8b9f0984934454ba03a072a2a1c84d20390dc605483ec81bf11d431484c280cf1cf47ca8dbe807300c401c87570396037c131854b0b9e1b3c1b88125016e019c23a8b410a85037e01c81cb030a049c3418873203a192407688770bb6037a2a0c02f08e9112622485408d071d5c43886588b9f09843ab886d0cad152e130845b05c1150e091873f08ea11e4028814d06c905c6367845f0a8605c432b45438d9e1a0a288c45b0a220c021f9c7850971072e0c281c78eba0afa06fca970ce632aa01fd0a3193500f65478569152100e60c2875700621d743c48039007a1b3c22f88030cae0cdc2a5859c807b1e2401e85c9007100f623080df04c200e43c481850eae00c401e86570d9239d439f8ee70b9e02ac0e381cb17de00fc05c806d168211d20e5c4610eae195c13087bb0f0202e42a18a6a807b00f401c40df80721e2406f81cb0ba1037e2308d85007b1184095854b14d6415201cc789030a1d5c018875d01be167401c86cf08be200c19b865680731e243ae80df0b3a00c40c28757108a1cfc01e826304c20cdc1f9803920ba11e42388a6b005e01b474280d716821e04326cfd71fba0d9201cc73f0eae00c481986570df2116c3268d4d1bc20d941c280390046011c23d464d80621d5c0c290330df2195c22d805d0e7e00fc01184e7870a407202ec73f068601740118241070a0d921f9c33704c21cfc3ab877707e6417423c8471005e3f5c01c836487e70cdc3ab86570df2116c1f9926d1a990fce39f87770e5e0fcc423889a87e70edc0758510807b00c427386d116aa00f474288c4807f006401f403d80621e243ae80df108a139c0c2859d0e7e00f43ab87771035017639f8019002e01741f9847a807b1d5c88e87290c0e192423c847114d618a401e806d0d5a035c37f8785223612fa273c0310eae4474422818501be1e2432c86f909ce192e304864b17de04a401f90548c9704c461b80e10f31139e3ab86590e5a1be488e873f10b60f744238c370f62380a1f9cdc311010cde326864b08f229ac37c80d700d900fe11a8365007e0cda159c3db07ba02da06fc031030a1d5c230812b01be02d405784650d9e0acc27386f90c0e41545d590590dea1e147bc849c81bf21fc01888451032192c130873f030a037c13186c907e61cac05c812b0e410fce095812d07e60f8c05b877d1682002495b85170935206639f875708c20984131812b20660334011812d016e017440c47818f761e04244487f8062061406f84610eae196c368812d1c89037e230875710fe119436782b309ce1be4304860706a2037c5d5487f8eee04ac73a873f1a5a2234130802310fe1224390c721256d2236230812b0cb636143689055025a02dc02e847500930124440c04706c921fe23087572222181409683710df230dc897478980621d5c0c2878910fe2114449888d0c961b3c368905d0d92229c6d088a50e7e2202453c6cf13d2174a446c893006221fc3688757111a36841bb488191021222452cb41001211d43149062913740741c292b6912b006c6ee4893806221fc42287930d9e1b4473d8891a03a))) (q (q (ReplayFast.packedGroup 6 0x1e018800700720e34164403b806200e435285ff089a1dd439d875704be3f942058a8d00750d1e01c800700621d5c12f91711fca138c8e491db00710b266188bb084671dbc69d41538eb21cec3ba86a5212a113429191431b8502a61198221004500ee7fd91430466008a01cc031007600e40548fb50872162c32440e59f2a1712054c5ab0f2e00c201cc00700720e542354039838e001c0188757068e00e43be86a5248602a41b980e50c3e054c22d8b0282a717f402e40e58e76193492f4039800e00c40e38ffb0476089c33c80a9068e0e6433a82c90bfa1524215875702a61c0c9278039093a3fec113873b0bfa15243ba80e4893b296c726849d0ada002473f83ec8adb089c2fe87570e7603921ccc007068e2b141cc89b4868f00c43ab81c70076001c1b08227047615b43be87830f161a94921901d22f210541a385ed0cdb055c2f4456d838e00c41b0823b044e048c33c454f98de11c21b9c5fd0eae1cec1b942c985922a3c2b68902859315942b982c8807300c43ab803b000e153c3ba877b0efe00e422e454f8a9e00c22eacffb0f161e0c92f90950be200e601c85ec807700ec00385d50cea19b469a47f98cda2caa3d6c5330a6a1cb43fc47998c02180c426426781c204c405881c904cd175601d800708d711ac56244e79ca214d2235c669157911a63b78ac0847b16741b1406786c2071a01dc031000e00ec11e907b0efa17f421c844d01521d5c39d806706e70dcc32c4067807600c421c85fd0a6641ec3be826100ce08ec003823d1ce90b264c18675120908f621c823d030f164423d403b8eae001c018803b087a061c164806d08d6054c05680af20fe425436c42c98eba00c400380a9030e167405e85fd0eae1cec22e82c910350ebe1978fa686e71d5c67c86e2859300c400380a90eba061c2ce85fd0e7600ec21e842b04c202f422e8dbf01d2008a05ecc9f0cea00f605e803c830f00c401d842b000e061c16481c702463eda164c7571fca17f432c845f212a47245aa4187806200ec21e842b04c220c201dc031000e02a42fe87570eba113429981870b3a11ec01d806d005e36f432c4187800e00c40c3823d8bfa14cc2268757005e3f9432c845f23920dda0c3c0310bfa14cc23a845b06e502a62fe875708c23f94130805d00eb04ac728405d8a8214ca01cc469068d001e01886ab000e363c01c8225002e007c02e8075100e08dc44c8d6280bb001c01c8243038d00e6018805d186200c400386ab00ba43243c99157015200e448540f3871a03ca054c3410d56053c1d98129016d017601886ab0152001c45f90c90f26455c1a18fb9212a0174226842b044e0b8456640a980621aac00390c90f26455c1a180d71ffe017439d8e5f0eae49642fe842b1f6e02a458585ed0efe139a054c58124b5017601886ab000e22fc3c9915721921d741a18fff17562fbc06b805d1f7217fc84a82c9075e061c2cb879080bb1e4c35587031cbe1d5c92c805d087a10ac3d1823d191a18ec0548fe52486118423485d50be117162518fb28a471cec3ba85ff12b9110e095814e81a708b406982f8800f00c40038c31121600c400386ab062b048c0a740078062001c84b8439038e1f6411d8314830f0d8c23c80af0a45001e01881c70d56171411d82270cf2007c52d8006818302bc1b14007838e00c42e2823704761d74003809b08861e640f687ad0b3a1aac11386790182200c5fc818690070e5c478866d11ed1eb601886ab038e171411d8227025619e22e2c031038e1aac29a843d062a17123ccc6ab0f3208ec11385271fde10ac8bc47998b8a37d429346799ca2311c2a443af8eb21cec3ba85ff089a25741d7872f087a26348ad8b1d09be1702060c0c10cda1e6433c857512051e662b78b22886310e42c8843084cf180c133801281a744140698d048cf332743368a908a4f048c62344438eae1d7401886ab1cbe4964293842b1f6e110c0a98d4f0256167404f845d0a9f03a492145279cea110e01886ab1cbe10ac92c8373838e45a47db40a98ef602a46be42518eae1b44131865882a711ac0178fe4822f328c2b48c92800f1aac21a87030592487c2268601000e4484221814f02a6045c496825108e204ac8d14251886a1aac381921f089a001c2219121059218040a9811706e6053c091852682a71aac25d82510986137c3c29234800f0b243008435089a487c38186ab02a6001c11d82370a9e18a408b912d18de24b22a7c4bb04a22eac8ae4117812642c4682400782a610d4226921f022e149c23d84710c52001a293c5270b39045e355867906e6045a293c2c90c021c94394872d0e7604ac2a7902b2259054e16486010e4a1ca43968435243e1cec0a9847b024640aa0a9d21f0b120b2430186010e0610d40918153004644b40208445a34612ea08bc0e1022e01142224463a3d60bd2218c4310a921cb43018462888b14d42e28445188d0c5618a8c46810315fc0404455815e02cc0f743378f5a0e1201cc12709c100c6293803108aa0cdc01c879909c2436a3e9c84912fa32223ddc3c7079227523ccc3970a4e049c4d2478991ea258c03d89208aaf1e24645856d12e1149e0188455066e00e42ab84e10a4d1e3e3bb878e8a4f199429347898ae615944bf44e18f26165c5b28d41109e138427192868aaf00e433281270a4d12d63c988410d5a) (ReplayFast.packedGroup 6 0x1c0488372809f02140278d87000e02143c0804f80f20cf404286af01ce08a48a3804f1cb20be415c8023135a116c214847481cf01e419e86af0dfe1e140428007239e0246115821d1f2a24cc044c5910a5e164419984a2810b01e40448085235a02440738015067a394c02bc6f922ba015a048c085011201e47fa8427000e0244235817986c2088c3ed4091802a02442da833d0d261be48ae821d09b205e4112433f8cca4512173ce232532330a121c33d0452451c89d829e810b0214044868900f23c940424179803e005c6b4896902f205dc2ae83bb037e0ba40d3408588d601e404486af000e0cf40b08297048602b405580af010a485c034920905ce0be417a877b07ca087416682a51f7235a43288653003e205a14bc33d0d5e0034116833e848721dc03c833d0d5e02240b082430eba18bc1b983510ac20ec40358297013e113c22389388c5f01e419e86f90d9e3c6405b808902ea12fe0e483b6867f0a7c7c582f2832f15945ec4117822e15bc715416181160582044c0790d5e065c05580af05ce1e1419f80891bae130a19fc079067e12fc235833f80f23c9419f43b188f211ec22d8446867f01e42318197067e1abc3178373041a0ec445e462f832e01e4055833f015a1be423180070d720f941da82a90c5e08343ef462f832e01e419f86af239d0ade6a380e6832f01e40cb82b7097f351c42742b788d6065e003819700f20cf437c86cf056e0cf48a3822922010ade03c833d0df21b3c2318876832f01e40cb8463056d0d3e19e86af069e451a231c00d060e034a15bc079032e3c9415b43738c5e0a7a15bc2b710250d3e7c5822906e50ade03c86af032e0cf415b8463055201ac8028007069e083425f86b90fbf1d745fd8a29167647546c1923c897f01e40cb833d0df10d4610680070eba2fec5148b3b23aa2e0c376434f80f20d3c0cb42b780f20adc0cb833d0df20d4456a805707690d460cb8079250a1e1415b806b200a1abc78c80b70fbe4a7c4f482e906a212fa45ec0070eba2fec5148b3b162a47523efc079069f0cf472042b780f2065c035900510ee065c3af806b00f21abc19e82a1041a001c80286f90eba2fec51491d50dda0a941a78653210d0a8631782a0844b0cf435782f905ea08746b641978d0e001c03c884f044a065a0bcc3b5076e0adc0bc80b6844b089411b87de84d709ac15248ad878e0ef457948a98ee61dbc543403fa3e600fa453c9490ae62f2a452ce511fdd226e2c488dc91331ab4213892d18de11d2449ccab0ae62692447ccb10ae626aa446c00707060e5c4a648819f72482243bc00710ed1c8635688970b6210cc390902490ff0f241e389b890f708c485680e306c921de5fd866510eb0e0c1c68b46903b0f241e389d680f320743ae8079000e0bf41e588750cca247c85b487587063032436c38317e920760038aae8d074a2c341464f8c9e43140dd4781926601ac0edd009020e1644717850b03b5079636781e48d13407c343c0070d190a1e03582868c57246c1b2810f040a064a25ec75508c23b5c25e4553a03e0f2e1c183ca897b03343ed440787060fea1ebc6f92122196a03cc07910ba407c1c183d687f70f1c1de8ae287af001c1e542df878a0f1c2034079800e217403c9259046240e4215843d044e45e4346407980f2001c1c18a0280f3213c42e800705be01e442783d590ba001c3988397070621b434f87bd12aa07dc80985971a822f5c5f1841f0d0d0b7e16f827486731d542308ed716ba42b203cc84f10ba001c16f827500f10b7e1b0901d051a203407186d104ba48ac7c7407985be213c42e86df000e21d41ef8397070601e41f783f907ae0ce41ea43d783da250c4a7891505563bba1eac06b1c820a94106821f045e154c37c8653145645e219cc06b1c8207bc152821f045e1be40578f950f010b7e427885d000e0ce41468275000e21744278339051a0c9c36f807883df01ac086859102ba06f40f740798e620e0c03c8c530d3a20741fd81d717f901e6629862b0a9a232434d86990f360db460988e7177e17dc15583d707aa1a246a882df00f212f2146c36110ee0a3440648778b0a0d8243acb8b06c121ce1b0901d035a4ad2427c0070706213a438c01b0125154e0038bd7000e21b439886990f3e1d7c5e385531802108444787130499154e58a8c06812b1e4c33e91650b560704844857902da154c393872d012921b63b78c1290bb0e0c003838d169d03263aa80c88a9f10cc2a79024909f2a043398c0690930e0c5e14847870629e2069c6af067a034c890446388c60bca422c50b1f6d210636786f890630e0c4a8481999d616ec6684813800e24ca401c3830a691fee3ae83f08f5b0ef41e38af68f2f011c08c464d95ce0f3c4ff45cb8462172a324c7730ede313a30fc70f0a3107161da880d038a36b22f6c38d167d132e1e684ca8b8b1e4c863456d877a0f1c5784535872e252a291c73f0eee0d8480e821f045e03e482a87fa893b001c5fd446b800e065a018c439006110be3b9876f15e906ae01b81aa873302bc1a44373a39a0a821a3c31705490b262179190830f0f1c1de8a4f0cea2bda01dc4390b16352c90e87ac807310e40358186806314cc29a872d0c02180c3c584a309e9001e164803b000e19a401882c9007242541188464859300c401c838d068e001c3348c311751)) (q (ReplayFast.packedGroup 6 0xe0c5dc41978706065a0c2c38307c901766c3805c81b312347c9405d80ba39ac80e836102023e3a02ec05d06c2407410f884d017b116c14681c504ba09da02ec04f00ba01ac1f481f700f304342c8806b1aaa06f439f81ef01b24a5c1529013030a46ec180405d80ba02f46a5818d0e4e1cb42858509022a008c7c78078817b052c304821f04b202f4105414b887610a44268f95211101a63b9876f085e365c506807b1839017602e875704be01a41bb857b105d0176027823300ba052c60487450e8e0e5c4a3423383da1dcc3b78ded099a256202ec56100d2017203cc25904163eb432c40698eae097c1bb81c910124944914830480bb0174304821f00d101762b0805d083e01e42808365045e3e5203cc4b11099017602e814b0291017639883831a662fdc2ba894e80af1424426404f893a015c003875d0c56127403c804f00ba48bc33a8187878a292a02ec04f00f212742dc800700ae061c3d68361203a20344f78a5b01fa311c02e83c704650176164842b00b9061e003804f00f212742dc80570cd219d40c38361203a20344f78a5b01fa311c21582c9108e0176224845b00ba1072315cd47033116e63ff867510fd127624e885c80d3096414f82a304160c4403483488b2b0f141e38ace897b023416f449d9862015a1c7c3c70b2902f67d68cbf22c6196a02bc007009e12747c3804f00ae12742564057809e02f402b42a1878a24f205ec0bd0542199400382a1017a361c0278079093a12f41c791090b723c9408e45b9809e12740038079077a0e0c5dd44bd8b7208a421887ac817b013c24e8079017a217224ec4bd0939188e1e28622897b19bc00387fb1e4a12f22dcc58108c21d5476b862a897b19bc03c800707060f1c57244318b0211843aa84bd1dae18ac5db81c4854301e40278007070610c415083c516950a861c18007009e10c403c82a10c9a16e44a8464d80f2013c003885d1e4a1932218c38300f2001c33784310ce70f145a24431800e19bc1c1867514ee10c429a45b9a51e0c6a218c66f00f210c49478286886319bc03c8f250f750f561ea8a0b079e2bc21eac3c1078627521b6ccf9025d0c6e04687ac850f02342b641938326283c1e089da83270f0c1e78af6817b3c943ff4079800e064c334867507060a1c03c8a79186221d203cc00706da16e418d82870eba01e405e819907aa0db207bc59701ed0db642e831b0b72064c3348675050e0e0c0038731186229e453d924f00f21dbc34c808d149a0db4537876706c10c6e2dc828708620c6c42e45b99026001c3468c31050d01762fe849b00ba137c32d42878706064c33a86690cde001c5ff8a770d0e16e42cb867300f2078c1438bfa8ce716e43438383032619d4003866f14ee07dc42e45b98706064c003866f0d0e19a45ff8bf30b7201e480f8bfa8b7319cc3438193000e0e0c3378c010ede19a45ff87310b722f6c5f2810d0a722f9c43c8bc08ce71a1c1c181930cde001c2b7867317991a1e00381930cde200a2dcc507112e15ec9008bc10b7220a2339d00710b905260a48cc48ccb165c0f182868abb089c3da431b8b2204343c58d5e81ef0c6c07b84c78ab2053a199ccb718563e3458740bd8b5e078c08281a5017a36ca0c9c04f000e1d7417f804f070615740c98333200e131a2aec04f000e1d742ae82fe8a9f45e400e8b528a5f01ac6a0889b088d11ae2cb846a863701ac0f1831a895b1b9c6944469981e023457382ab17750d36213863285db0bb41a6444981d63edc01084151f3108ce3fc8a548327013c00388308297141c2bd875508c2064c80e40c98af60c1203cc85d000e1cc403c8c31017a032433a84690c821d7c0a540c9800e013c42e807918623e1a05ecc31019101e600380790eba02f433783f0817b013c2a78079817a404c11985970cde1d9402790130e62190442a87ef00f219bc03580070ebe11242564233809e02f42cb82330a5d194e38c901c8a5f1cc432088550fde14ba317c1c9211514be035875f009e001c132807908933fa420f844908ed09961c18bde817b2174003852f186202f4064d26704ca032205ec04f10ba14bc61880bd0c5e19d4927873102961ff440f86410ede22a455589c30f1a294a0a5cc31000e37ec61880070eba052c27e915884cb0c841328651844e0d82317c85d0a5e1576618804f0a9f001c7c3452f800e1d74263866f07e2404c263804f0cde001c8d480790cde217400387310ede190442a838317e62f6c3b48da2898f013c26383830541131e027807910ba404c0278007098e1dbc8d344c78706013c00384c717bd01e61c18078893b19bc24e438f871e323c2b9898288d710d46a043e5914e15bc2ba8944832f0f940cb8bca87cb15bc2b48bc886e71dbc1394351865e0b421a7cb430ade2cf2199c0071806199460542b78ade15945ba42a1800e300c3398a7c844b2f342b28bda81231d143a38bde810b03840ae4079800e2f4c3378bcc80af001c3ae82ff0cde2fea027c0850122361c0038079010a013c04882b7067a451c1a78057204902462358079009e001c14b8876809f01e4042804f01220d8411182350d0e3e548bc84291609039e21d80450a590246235804f80f23c940278085000e153c2c88932809f01e419e80850d5e1be40278225012208a41508d871359024603c833d009e1abc37f8785010a) (ReplayFast.packedGroup 6 0x66460483390e86107c43a85fd232106663ae8199006a0c1c21741a581020e0c3b783cb009e1d745fd81b5033228a40d28531035e107c3a1874510ea38b42f641a58eba0204514823703322fec01a83830796013c0d288c10ec239c4385874510ea42fc2f6841f1c59020601a83830ede0f2c027875d052e020410b81b50bda0b363a285691811085e21f82171fea10ba14bc03507061d740da82970ad20b3214bcbfb006a0e0c3b783cb009e0bfc2988c09083e1d1414b85ec85ff00d41c1804f034a23043b08745059b225c2f641a5913a220c339842f0bee39a4713841f041a0b342a94035806a0e0c17f81a5046e0d3e3ae83951862156a0d2c2ff034a37f43b7804f18121c2c1ca83090ed20cea184c38314e201745e741a5806a0e0c1e581a500c301846a3844880c301840fc41a585fe00d41c1804f0eba10bc184834f03322cec00681a510ea22c44618e70869f0f141a74309878a2d0a17fc3cb200e37f20d2c75d0332069400682ff099a21d210bc4490b72154a01ac0350e621dbc1c1804f0796085c184864111860efc26e857f8706013c3ae83f1032a01747388bfe89bb00d402783830796085c1848bec877f0f2c80380348613401c1e489fb13ea27f41d189f6842f0f2c80f803483f302341fd41959bd62f3201ac04f0b0a1dbc1c187310afe154c34f87b30796013c3ae803509ba0e340da819916762fec0eb8ac90a6201ec20f81950b2201ac076815d1ac214040de91ba806b1dbc1c187310afe154c34c87a50d3e1f043d983cb009e1d7416784dd071a0e540da8b3b17f6075c59b8531006a107c2c886ed09022cbc1df8f89061207e459f82171ac21f8407690f12042423a2bfc04f0afe16163ae81b516762fec1d18a288aff1d743c08198874f04341d3440987960a660868538840f23044618883040d0a5e2bf85070531069614b8198820b078c2d78105140e069420483650082025c05689690b0908de3ae81b50ade28a2030c2371235012e030804a8b9b078c3bc45cb87920f1c24f856513a516e60868d628aef32ac2b28cd087571ac42cb8703086a0eac0f991a321f611ca069c00d01a50ade15b8b630ad22d9a2aed1a308e50e9e21f8431074e2114820455787764a7c0e64111a4ee002207fc11101fe311a2a9c3c9078a278219bc337023114d63c988810b0237240e081e889ef0ef41e38aea899b1aec0b944bd8462487a136c31304d9127e1e483c713a1127635585cc834704d46d99193015606f40d144538e7e248a224c3c9078e272a15ccf9505723f52218ca170f3240c2217c4bd0f410a0e1898282863f163418f43a38ade0e8a203c40f0bbd0b2630082c887831cc424f43a78a12114a187c773061d0e863b78c38867315bc1d042078e66081a06dc70101b50cd63968adc86031dbc70a42f78aae47fa166c2f70f720ab2112d1c311ea076451641138f262282048c091079e0f04506409195ea0f0c4ec405d9e4a024402e901f13bd024602e875d059a3c9411283010ac2024413a8113078e2462089c113206d024619a83390eba024219cc3350eaa1cfc2838b5d1c050c061128f2500ba013c19c808d060a361c1d342259e4a0b3402e830106722bbc11283e5871e15cc1e383bd122d089619a822486733c94166805d04ea0cd419c43019e4a0b3402e804f060209d41828aef074f0e3c1b0820d046215b47138afd11121c2c3de90dc871f0f1c1de8aec86030b3419a8300870f0f1c58343358eee09741b043019e4a0ce4166c05d1e4a0cd41668f25011a0c02166c05d1e4a0b3419ac275080e1d5c12f901d06ee03f45884305878e0ef457a42cd80ba3c94166838f0ac20d8480e821f045e3e5442684291b350b3602e88851e4a0b342e5833500fe0f1c18243359e4a0c0602e8885078e0f24479838713950b36792805d110a0b3418083c718620474182c921070e2b92180c05d009e099418087bb0bfa08c42ae927106ca21ec3cb43018c220f1c1e489d320d61d8c4e842cd9b0e017479283c707920e0c4e54277878e0f244e74265878e0f244ec41ef8a9e01ac2cb845b084e11da0e8c06b0761071621381f2832f1074393865c817b0bdc34983350599025619a829e80f33f5c023c047088d01767928c3100ba07440f7405d879602f41e5805d00f202543c9806b0b2e21a45b2845b101e111c356805b055e0e9a04ac10d0b1a025203cc1c5009e065c1e5804f00d60fa46c380788297052c6a541f78b561e4c2c5867d0bd21f140b640918672027a02ec27703a209dc05e805d04ee0c0418281f70122013c3248c091976159413243058122013c8038c9f18121dbc65986fd20390c06809827784ee07be3ab825f06ee07240f7880884ef017441841d186c2407410f875704be0ddc0e491190246203c80f81d11f1e415427b8415215a4454330425d8e7e04ac6968f8e83e321340f841ef9cd604ac5a9405d83de39ac41a805d107607ba12cc5610be2027a02ec1ef1cd6017441286090fb608ce09385da83df154c0f74225886202320f7c05d03de089405ec653017a0d82112c7ed06c107be0f7805d009e1cc462982331712404c20f826918120e0c1128d3317a108ce62981ef00ba013c3ae83831f9608cc1348577181108ce02787311c32107c903853483df01740278c53032f0f2c8098269032e30220e2c7730ede))))) (q (q (q (ReplayFast.packedGroup 6 0xf0417d8b39095a411c69f41ef83e20744013880f03dd074661880270d1e074485b8d2a83f3314c01a87330c821fac69e8cbd095a27e464241d1832a07c4407809b004e401c13a83df0d1e0d8410681f90e8e12b439986410fd63fb43438da50e121c548178c0903a2299a0fccad1228a0cfc2fa86870ee60e0c5df41d18a2610840e88e3d109240ba0e8cc7b205e1d2c5e241999baa34f20cac1f1032a401c40781d0832b07c42cb802783e20624013418b8e6a38840cc8ca681b3181c63780d8831301ac5ce859b24aa20cc366908b030311541b1416b854e09b415140278e0209d41ef81f106c2083410f8231045e0f040358027006a46dc1658ad100aa19043f58d3d01be37542c4841f08ee11642a74027804e07c40b2c36102af08bc10f829703f2182c8bc40278e020d84118822f043e07c40139179078200d45688055236e09d4320885500d6226c68c8ce1190a0a0465e40df8796172452f8f3880ab310c6028d2306a60eb2013c36123561c040f88231045e087c10683df004e2b4402a917900d6007c305850304ea01ac1d885d7078234ac32087eb1a7e10fc7f690c1205d01562c49179003e06041e585c903163bb476381570311009e0f88361045e087c8bc83d303e201ac1b0822f043e007c30585030e020d8411883d307be46ac0b5802700aa0e0c0ca405581be3b12013c70106c2087c118822f03e201ac1e983df235605ac3a3820d04ea009c0e883c10c821fac3af8da510da15bc65840278e8e0f0432088c304de3b1474c826922a2478c013853708b205943d780551eb90f4e1ef8361235605ac38081f100d608bc118821f04ea15842c4917904d309a43a3801f0c1630241e98401169a42ca1e9c5c90b72173433780df1d8d05ae38081f100d60d84118822f043e083413a816b22f2007c30583d30a0710045a6841308ed0f4e2a683d30ee6471462b8c21187e19bc1d143d38a9a0f0432087eb0762451419f8da482d7153446483d304ea15842c4915104d2383c19f854f08b630ec3ee885f02d635343648fab0cb505ae66f816b014a140c29f47478ee636245098c2100f62bea0fcc6a7117207e4241471994be3cf20c4cefd031229221d6cc43075a2c9a380d00703e1062e1e585c91dda3b7c763818b14911bfe5ab8cfe8dfb0834039c07316711bb63ff87bb04ee1dac24f46c39c1e1b0a373c29b08f51b3e6708cbd018a29222b8c3ff026512b625685708d9b02c433a826a83e307c444846c38d9a32aa0a5cf9502950cfe2a6833f15a11a362fa868683e340740f88101026507c61b0868d203a040410f81f108521ade22c84708d270a34058817c8d1b15ec8c9901c8d131dd441c46878e66471a216c775085a1f942d044018d4610042414675816202ac1a4417d82fa3632339cb5d10860eda334ce27218234ba32ad0010675193635b86c28c93119c239462b99c2346465e85630abd182685e8ffd054917b669c8b371a4d179659b8fed210636942108cac8bbf10842ee45db9b660eda1f8c7611182220c42983f0895b12b4334866f1a410fc630d83f080e733fc642807314911736052866f19a243f467543fb87f602922dcc0a502c9161616280048ab732e44d98a4519f63c8462a41938ab600220b2c19318ae291c67e8cbb02ca305a181cce1190a34ac65e8303149115fe05b845f08f1157e69e8c85197a3604695455b8eea1b543ce829b07d1154e24888b8890b182c24245318d76348226ed0c113450db622d8fd70eda1972184c30906da0332266c2a50caa11da259c083167101ce3b88072879f157c4db40839492050c64283cf0105122e2108cb888931dcc622443f8cc619bc69b43fb87f610243318818881333cc2dd8cd687f7343c3318d0687e3147c655437188b6468c20b875b06e21cba1eacf830797346467f85bb19c10efe8d1840d08e10e9e8d1847086e30dc40044091812230221a7c3e120390c263ba860506110c7635186fe861330cc3f8802285ff1dd4302848a82a305444c042678bfa099a178c5d3229502460488afd07a90aae2068542852f12442a742378e4e107210bd0690369001600285c083f30c7416241b5873e170208cc01f003604620d7c2e524c1069635d8cd6814b029468b419998460aac5834143936e34640ea8a48820b0aac58640a5814a33f2040c6630bea050a030c5e5218900d66da8dfd006a30c455740358706301c6fe804f17da00d41e58dfd0706018401a8383079606bc082844880c301840d7844880c3173403f83fa806b00d41c1808103320694030856f097a0e5453a4061834a0f2c01a808103320e0c030804f072a1dbc604870b0e860cec0768d5d0e0629e20d2c3cb006a02040cc838300c20e9c3b7804f069e0e541848c08833302041c1876f0796013c3ae8731034a06d40cc869d0c8223043f5857f1cd2107c1ca81f90ac235042ad41f98ede02040d281b507060664398869d118215fc02781f90102013c0d283830ede06d40cc87310d3a23042bf86410fd639a420f83cb072a0c2453887610ac235020dac081070606d41ca8f2514e906d61e583830102069402781af036a1d742b781f91e4a0fc20fcc76f166e3024106870b09660d920dac3951e4a29c20d7c75d0792407c79282f0834b02042048034833307e42244081806a1dbc027875d010206940da82371452) (q (ReplayFast.packedGroup 6 0xcc22c8287004d00b6137846d0d9a17441fd8f651ed63dd474d8f570dc200b20b5c567203e1b5a0b1c7ad060a1aec4564033804e0124019816302d607e492a8287803e09ce80f813283f3007c0108e511b0e00d41ef8ad105f63ddc7928d3f1a56198c45681f882d700cc00f802102c6394420880271b0e00d40248edb22220d8480f901d013e0e620b1c02702d6012411b801f203e00cc0b19255026508de30382370cad068e056826a82c700d417d8ad100420f7c792816283433ddc7b08f1f10423cb20b5c40d02d611d400f925500d604ca0b5c027081a106c019803500920f7c568927102ce0bec2568f7682cf10346c3841b0cb6444432b8361203e167401782950999058e16587188067006c00f80210092009c3058033090612143c586a9058a02b4058809701bf060c0d48cc1034d00ce305804900663b6c92a83bf0066495400f80a78b3604ca019c40d08e2009c20681630092029c6c387950eea0f7c2b080df059e16a494786a901da16740388537034205ac44683df11fe23040b3803281bf1584013840d02c601240538d8708ea01ac01b83df01be05ae5688c85095a3b247b684a91eb1037e61d888d01bd059e429854d238a47947118c6481bf485447f8c09118215b41c791e509ed029e2068d870c16444480f859d096101260138633004e012403984e30042105c6e680a702ce037c41981210e9e1b74236834681bf00848f39147006a0f7c568845901bd059e20082290e09029e02480211b9a009c0538167082e01cc271845b1f7a0ac4152878308da3f3a0b3c45b0da9058e1188166814f01241ef802700e6002439f845908b61d6c4694073882618ca024c027009201cc05386ad069a24b2097c69904e638443cf8514814f009c3198027009201cc053812f0daa400c3c184271259028635087cb014104be1a682ad01b318cc30580cf8362154a053c027009216d439f87950d1233e4013901f004e18cc00f812e80e701240138073014e15ac3918120814f009c0248633092200d42068d870042029c039914708fa12f41e0847100aa15843b486b9019e34f473c85f70c320e3c282889e819f33dc7cf8e7880e7009c3198491003e137c36c86d51b7a33e41908073019e1d3c06c40cf8f2a10147fb4073830616d425b80cf198206a2024c02702c630c402481210ea2407c792857106c101260b18c3107be01cc00480271b0e05ac0248447001e0084207841106c208a40d186d5050e11bc7e78783032d068e39f874f20cd05ae1b0901d043e08bc07e816b03461c9c23f87831e4a0cce2a0865d0daa065e15880b50b0905ae82a816a830b02b405786da82d70e7c36a4163804e407c792802702d6361c0398163030a018c01b819706c2087c118829b088e07c401a82cb15a20f3c1ef83331e8a3b1416a8f36832f0614013816b02c601cc6c38361043e00bc0cb809f066a309c3194197893a361c31983df032e07c401a8ad11eba3d547b78f2b0c6e4ab20f8c60b0801065e303819683471074319418582d611e20b1c02702d6361c039847900c600dc238841f06c20834118802f088e06141ef81a303e23d8c7b48f6f02c63b120f8c33f03e1068e013844f03450c5e18b834886670f7c4648f631ed23b142528b00830b06141e741f18a9a2b4430d8fa911fd05ae01386331e4a158403980270666361c2ce850d02d611bc20e849d0c160ebc1b0416b804e361c039833303e200842b0816b046211d42088401075f00d480e8399841a03b42af433380e6009c0f886d50c16361c2ce8c2708de0a1e1438321068d0a1e36d839904d507c600d801f07be01cc00480270e7e361c3f8859c80e7009c039863300d645ea039cf25004e18cc039801b0345062e143817d871e0c146c084f681430ccc5eb409b8e66062a039c73f09be009c3198073081a154423840739d7a1dd424d40339eda3d847ac80331d91009e0f880271e4a026c03986530142102c80e801f097643e40be43ad884e11c21b8ccbb22aa32da050c02703e2194c050801f02f9028601381f1013601cc3298f2501620a3430583710e4e02821c1c4091a1d0dc601381f10ca63c94039809b203a43e43bb873f1fae12ea0acccbb22a232aa04dc073004e07c4329801f1e4a203c14b869280e707c43298f25101e1cfc04d807300d61a3c0ac81f100e6165c5b243538ee23262179c6c3181106261e383c913b901ce0f88f25031207c4792880f0136194c39f806b00e6056622c841506e101ce0f8806b08f207c403580270ca61ddc39f858900e61d6c7eb847480e7009c03983611e4a05641eb42818ee22fc20dfc6131e29056636486d1051901ce0f88f250312009c0f8865300e61ddc39f806b11361d6c292407383e23c940c4802703e2194c22d806b0f2a30c480383c10a463c9480e8361041a007c3bb873f02fa193433a81bf02b2158423a841f081a103c244848505520a0403986ed16ae0e0c5f84281893e07465878cbb075e32620dfc5db037e18ba013cf25004d065620984570561059694682f2804f07c401386211862074401383df03e2203c39f819502d20594356854f001200d42468a3f15a243ec1f5419583e2203c013900703a20654136c5970a5e1382134c06b0b2e0ec202ac03515a201520f7c03514bd074661881f1004e07440b2900703de1a3c629803504ea) (ReplayFast.packedGroup 6 0x223c39886410fd60e5c4498967051225e2050c77500161cfc4078361043e407407c80a103070e7c05c40a1a03a03e41b0821f101e014c2b0811701421e0c3c58023038217a42e980b509ca124c6ef8484814315841cf80a10b0a02d41d382b080a7002c39f8053030607963ab825f00ba1dd4302872f24d204340fa41838016014c6c3800703de1ddc1b0901d041a087c117810103320e7c73781dd0ec2230444181e50ec2230c3988e0f030507be0058361000e08340f7822883f30e7c73740558b161a445858054805b16c401641efa00e014a0acc1f91811036e397926904ae3e52029c00b02b2407c1b080530eae097c02e8377039220243ba825c80a7002c0ac8361043e083480e810f01da03f439f81ef000e014c08e82371182214c06d40538eee001c1cf80b903ba1d84460885300a6036e01280da80a7220c30b8da50e1a1c4c429851b00a507be0058361041a4074076800703dd08de7388d2083df07bc2b680da845307bc2b6844918121d0c4cf41ef83de1c243838743115a1a1a0f7c7611c1e230444181ee83f31d0c3a2839712fd07be3d6856d218222b20f4c4e5056105660058361203a03b4106800713be036e17980db02b107963dd87ff218220720e6c51b143e3254612929d193906c62ae84b8805b10cc01641a7909a1a9c21641a39482037c8818d1083431dc467f4199a15a062c0e641978d5a10cc892418b81620b1c94f418399d62ca41e386bc80a7014c58441758d0600920b6cb5d097e36320b5c3c7208d059e67089b7197a159c4db8a4907921b3a0a2c43725710506197892a827b10a4426413b8e1e146c1a94113936e292459c81d3060504464d18ca919d2310c7f38a3681bf0f2452040a5878e0292066c26904d902f605e8e9302823b5205ec13d02763a52053cd7723460fdc2718021082e10045ee40a1a1e60e7c0cb4055838207a42f840339d7a008a016c1f509e9009e307854480171cfc013800b0b5e00b40db803306c2044c406828d032205d405a8dc905e100ce013800b0b5e1cfc01681b7006a1e4c1ef8361006605a4391812115a20fac14d90c6806740740168361045e00cc02a800b0d1e1d6c11880271b0e16bc39f81b7006a2b4410f820d07be03b407e80a1053643243be863301363f5c23880a38ac2157a050c3eb013611d47eb922d08f1026e46980228067407401380fd005a361c005805506c208bc118822907be1e4c2d7873f0066026c2f483b102da0a6c420409b804e1cfc005802d07be0d84114805501fa00cc78c85af036e00d43478ad1045e08c4050829b07d609ec04d83d7081648b2050c1e50df1026e013847508b618ca019c5af036e00cc8a5811112450156005802d0b021b4c005802d004e16bc2c0836104622bbc2c183c10e7e06dc01a8229041a407402a80ed197a028427f8633041a1164238841f01361472050ccf718c63e7c58a409b90ae1e7c0cc407380e606a2019c5af22962c2c0518e64805b00cc0168026812f11642c083ac8067009c319800b004e199400f8133012e00d4005868f15a20f7c01986d505f616047b889b7028a0d3c77f4097804e18cc0138361045e407c7928033001616bc024809716ba0d3c0d3409785da025c01b81a280e7025c05581828093109c3538491125900ce01380331e4a0d84618901f0ae100ce013873f06c2407c80e821f045e03f418486328017009c005802da03a407c3394025870e388c58c401b8dce0c72005c0270c660124013800b0036090c0058033004e012400d8d87005a00948f8883324aa15842cd8361203a03b4106818b07be0084165809b18a601cc16980a1084204ba050c6c719a101ce62980a0806710ac24e4025804e0f7c024800b00360084165802d0066314c01a8d872412026c6958073083e10342058427218a029c69b85f5004a1a643cf8615049a18c47ad8f351d861a1416c8b30814f0f7c38c40a5877a2be2039c0270092002c00d80351b0e34ac1ef802d00420b2c01983fd04de01cc35688990df224b414d824b0826068478b8d3680e70f7c04d8d2b18a6316465e80250d362044039842103de3cca039cbc515fe3e3463e4033803e0334139402d804e0124005801b18a600d46c38ad1238a30c48f8883324aa15846178361203a13f410680ed03160cea00dd2090036007c010905b0d4606d47928097058a304405886f701bd00961e38b38801700cc21380490066416c0138021017a0b240b380a702d6002c0fc8d2880170124019905b18a6009c01080bd05920f7c6c381b1014e026c0b3816b02c61a643cf869b10ca00d417d92550b6a002c039845706c20834052802d004a3f3a052c6451b4a34c2005c4a10b9202947af8f731eae3ce49588631105612546798cd71a1e002c7c440a5814a0e0c35d8cda82d70b241ef8f7702d60fec2e48f7482d7416c01a83df24aa08da053c0271b0e0124019905b004202f40b38c53006a2b448e29255185e05ac05381630ed21b1a053c0271b0e4714024803320b600d45688167004202f492a8c2f02d6361c8e2905b006a2b441649255185e13f48a287490a9a1ccc2fa81b1003e029c331831b18a60fec2e48f4108d20da445b40a7a4aa029c7c04237a0b60bec0d88718820b32d40828c2883f314c469240bd845202f20b3c0330092009c303842708b608dc76d81668067))) (q (q (ReplayFast.packedGroup 6 0x407440680e3045e008c076820d0fd2001c440806b1ab602dc22b8b652466158420f83f08033014c01f8175001601a43ac8053007e1cfc00c901f203a03f41b08b53004f1ab42138459125a35dc3bd8f02803301a401f801b0016001c066873f0292006421b8063028a11d41f4802682933f4c80e40cd80d2049c005406980a600fc0ba8053007e002c3ae80690122138415a40918ac2027c80f880f00d6350440a8363084e1154042802280d3014c01f86ad003601a43c988bf096a2f747fb84df12d501a601f805300d21ab400580070eba16747418091203a03f45a9842708e2468c496409184ea0562034c00b203e09d400d800718a6070201fc00b007e361c0348053003609d480380cd012240749298c53000e05240be41cd88522d4a0a4c7310d321e7c0a4417d83da089475f83970f1105260038361041a2cdc6d289a70aea3422066c5ab0a69002688c80088123401c6c3800703da15ec5198f1080d301a4029800b007e15841c88d8703ee002c01f80690ac20e4400d8c531b0e09d40038149049617d41b0820d0d0d01a6005801b012200fc6c38275000e0d848d5806902b10246803803f8036002c1b0820d039a407c80e80ed01220f9439f800b00360d84106821f045e00fc0e6901f203a03b4048856100a603342d78633040a1e4c3ac8dc908b209e415784710efa3f5a066c09118a6001c066409198a6001c048817d0ad90736005803f0eb2006c6298361045e083400380530e7e09d409381cd0a6a1dfc0f741cd812203361218682807f0d84106801b0016001c01f901f056a077462981c10ada01963b088c110a6220c57e8da519a631d46248cac807f00fc005800700360d84106827503ba01941be8b370fa500fe005800700360d841068c5304ea00fc11780cd00a500fe0ee873118121a6401f879f166e369466982cd1a1102460488c08804f116401340918e121d0c343899e80cb314c04840378e621a7c60487b30f7a1c2c3a181cc80370d8400580a700364074032800b10b60f74372401b8036014c01b81759b0e1c8201bc01b00ca0364448401b86c208bc10f8053001609a405380371b0e3e540ba901d21c2087c426860b0d461cfc09e801b054a079489884f883cb182c236841d0d2a1be200dc29b03ca1e14294801a83cb1a8c3ba827b08ea468c2414175801600dc6c3827506c2087c1178f95014e01941068007203a04f461d825d03c900de0058361014e00dc80e80ed03ba019410680530d46001c3ae80bf2192167404f87611d06230444188530b923dfc60483831b4a05d205fc21f0d461cfc14d80bf008e003c879860b0232120c6ac86cb047902fe14d86a30eea11ec2ce879308a622fc6bb811907ed029e117821f0eea1cfc05c860b0bf500de0298361043e08bc114826900ca002c003875d04e61a8c34086df04de43240fe80a7013e00dc05f8efb1bbd09ce14d86a308f6029e2ce8793014e22fa134c361045e087c3ba800b0e7e09a47ca85430c160dd4397426986c200bc14a800b00ca08bc10f80530d461dd4003875d0e7e09a480e827301720e7c07183bb0f4e1be2139d0c90b3a027c0608f4d07de0fe47b78f1106f60aca134c73f06c208bc0058775043e09a405c860b00ca18cc448426980a60d8410f822f045200bc14a80650eba07f635190c90b3a11ea032c06500160d8411780530d46194c14b905b0d9604940a3d203218e109c1f9413b828e1702032c00b024e401c1b0800b045e014c80e80f9027607f4329812504d21b2c0a3920300ca0a92134c39f024a1a8c0da84830582124c3c341fd86c208bc10f8053045207f4005901f203a03e41b0822f00a61a8c0da8ddf20da356a09dd01d06c2002c029802f04d21b2c1b1901f01da077400385610ec22304429813b03821eec24f91e504ed09b615983b684d30a5437c805283fb48cc1fb91a303e102fe7978ecd1e7e3d3405f81fd05aa2012114c00f088e43cc0f841e5987607060ee8c0883270e7c0678022812f19b48a540538e7e002c04b81e50016025c114805306c2407410f81010eb2001c39f884d03820aac0c98dc28383141c3ac85610e7e13e43bf81c083f3040408a877503f108a61b0821f012e407409e809706c208bc10f8f9500a615841148d9b0e3509762b08d9b02921a1c2fa824b8c96152a114c00b012e014c2b08390812f002c04b805d0eea1d5c39f8605151a02861b08e6b1f1d025e029856100161cfc0508229056a1d6404b87770bc22d4c7eb81c191a611c204bc00b00a608a415a80a10496070412e80970d050976005800700a602841148361041a097204bc0970c6509764478da5072e220c4d88929136a22bc36041c187ca001c62981c084970284005800700a608a41b0820d112609d46298243966e1a1c2fa8397134d08a6050901f04520d8480e821f033108a600581270016001c02980a1203e15dc08b82750ac20d841068229101e407c06386530126109c22284708453314c3988feb0bc907be19b901c83a3087c1b040a180a6002c39f877506c2087c11780a103de0ad2050c73f0016001c029877501420d8480e821f045e083480f86530c1602e487082a903a207d614b905b030a024c21384ba83a3172c398857703a2159466b8c5f0bbe330a050c73f0016014c05082b50eea0d8410f822f03df02e4095839e8383) (ReplayFast.packedGroup 6 0xb6008901d01da30c47928025003200b480f8d870c6601248db807f164e333c4d18ca9078e159c363402d80220d8410f901d1e4a0664008801918623c941b0822f043e083480e8025034e00b40fa8652805b0f040c480ed0fd20eec15481a11672026c0a08fa4804f0af42ab4011804a1cfc01680530016407c1b08759043e004401387da802302041b0820d00aa30c47928019078202942eb84ad0c8217b43f58669002102060168f2501b20092029c055004a00b400c800b1e4a407c80e8c3106c203b408780fd041a087c0c9808102ea1ab480e80fd06c2407c22980530e462c4a040cd3f0022297c69b90c111161f1c3fb8b388023310c68f8b271a460cbc00840559b0e00b6005805504660154016800b1e4a09d400c85d7004a033480e80ed06c208c41e084b50122190434d885510ca020405f86550145033602a802d00163c9401280190e7e1dd41b081690122055c031c1ed0b3a17241e581431e1d015679280cd0059014e14a85c4805b002c79282750032175c02986d505f600b43ac824700aa04141b0820d0462033a02ac063005b00640298f2504ea00b41b0820d04620442016c02d06c2087c1068025023a045408685b10032014c17d86d51e4a05143c1805505f61b5413a85c907963a2c06d41458032052c3ca85c907963a342d0411d846210c2016c0531e4a09d400c8365041a08c401681118782036e2eb80cf8c821fac69584ad0cd217b2029c00b00a6049c80e81f91121014e0128f250032014c06d811101f204241cf80cf0a9d04462eb816681b700947928101022a07440c94053805a00640058f2506ca08c4117820d04ea014c06d8123073d036e0058365004a3c9406781231f1d00b60168024819b1c8401240bf9442288c6d18a308147324464b8627194102066148c2d1b4630f2029c3c10bae033405180531fd602046d28c4b147632bc67882f71fcd00ce019802a8147291449589b303a6156a03cc7f50c81018e44b802480a703340298663189632bc67882f71fce26a2012c73f01b6018c3bb8361203a361c3198f25203e087c118822f01fa0094005875300f2234c03485830dd101a63a985411625009606d8063203a0d841178231043e3c943198d870eee1cfc00580250eb202e403c88d30c1602342c08470804b00640318f2506c208c406d901d01da083480f8d870eee1cfc0518191101a02340ce8069004a112c3c982588147036c0318d8706c208c400c8f25203a03b4106901f0eee009435184530b3a027c2e483cb017e3d2c1fa81a102b100960d083c1004a0dbc49582f7078e1a643cf90c11a55009604d83c7004a2cd204dc3c10caa1a646578ca921ea32e2031c00b00c61d4c80b873f01b6002c618901f203a361c1b0810f01fa087c03185870ea62c4c01791f50ef601e404d847480c7047479280db06c2083480e80ed1862361c00c8111014618cc22c913f00c5044606d8d871862047400c8361041a4074076862b0032047479280db1862361c80e83610b5e05140888e891aad05464b9836282230834088414581b6006408e8c311b0e40740768361041a028a088c0a50221018e0528062823b036c39f8775023a002c80e8361021e03f410f8182823b036c00c873f028a05440058f251862407c80e836101da043c07e821f073e18cc08e8d9902eb175c052809f02b3195465e411d841a03b43ba811d0ea647d403c8ebd01361e0c199848282a3051406d80190e7e16bc0db800b1e4a30c480e836101da08345f5811d814a30ec08e41459b0e036a089cc85197a34dc69f839d1a31036e089800b0ea6488c06d83610226407410f822f1e4a066444881011f2a0e7c90d800a8227006406d8361046205141e08f25203a155c15486fc82230f042eb811081b7002c089823301b5041639a81051c65044e06d857b203a040408986b716a5044e80e81010399036e005873f01b640740898c310ea605448fa92230ef60cdc00b92b682a3002c8a78113a03a03b406d8c3b1e4a09d400c814506c20834118811d0226138431541139e4a05141b082310032044a0a2c0191e4a407492980ed021a04540a84063987634ac399806282231a643cf81111a55036e00580db028a40642cd8890828b407407680db1e4a1afc61d827500320d84106821f045e0474114814505c207c463b9232828b036c448411d87821a643cf8d2b023a4ab4860814481b700640058f250e7e4074086811502020e7c06d875324a603b40a8c361043e052c0f684b282931ccc41b40db8eea036a0a2c48b1901047634f86990f7a1e7c12687130bea1474657411180ba4ab48608d391902383465c40e399aa32bc2b18d0c819b333c4d181110ace32a2040c9b309ba26a2034cca918e2333c4d18d231a3e33a42408e1f0bf2215c42887a510ca1a2c5de924880c73fac02ec24d1baa17d469740539476198c51b403f87920ef4508402595fe2cb45868081164d00667928c3100a6006402e800b00371d5c12f911c803300940058019203a0d8400d821f00a606643ac912f07b60d8410f818b203a203439f8191011a06743c98e670b8e480c0a840258032006c1b0821f203a00946c38198804b006c005801906c2407440680ed00a6001c3ae803f203e0644046819d0f2635fc12c811d038208dc3d58024807f002c029801903ba006c1b0821f0316)) (q (ReplayFast.packedGroup 6 0x19e033819f871a2d820bec3570d0d019e1b08067071a067c0be81b9837215a45c0417d8382001c033838d033e05f40c5859117322e0474182cc83170e340c5419f82fa049c0e0418b800e067a079c5bf0045019e0e08067039a049c1c69183000e1d7439882bf0352460c2c68ba909c22ec45c7877101e61a7434d841f115e1e6c0c591411759019e03381cd03820e340e841a796e6167c0d341d1801606a4003873116e62e3c2ef8ba8839b1d7408a88a28317138403585ab09f2063406387270e5a1424251825703160a7446a83768383070455740cf80f6033a0e0c75d00160bf20dfc5f50fd61fcc1388da4837b08448a441b784262d420d4c25f2139069e2108144833f2e645b983a316c106761038b7308422d820c1c06b0b2e15fa0b1ce831811055e3068290828f182c2a941058a121bc2081c6470ced03fe230851081e71ccc2ee40d791161a5a067c3cd047103162b380c480b30f0c187404f9cd2197c69840318062058c01a404b9616421201ac0311a3a00c401a83610eba012c02c8790809700d4018805906c21d7402587d70ede033c3ab804f24be035c20f842f034d035e92c81e30ba9033e018925f00620d843d08035009e107c02c8a5d024e05d40a24059a4b23b6412f91710546035c18b404b820a00c6025803100b203fc2994061871a48ea02cc43900970d843ae806100b2012c6a4879080b30d84067890a809701840188035019e01640258526819f01843ec8035009e1cec033806b024e0fa41518533054e096c39280cf0691018601a83610eba018435980f302061e440a7812b0305040e0798061006a0d84081814681e7107c1b0804f02ae03cc0b887430ec2051446088530a3e3aec1ad918482af018420f803506c2013c0818a5d024e03344b08d650ec1040e359831480c3107c018803506c2013c84a842b087a0184217808d033a067c0d3810302ae03ca0d3c75d14ba0ce44dd406186c20184215843d12160d8401a8103028f049c0ba410380d6048c3db82a280c30d8420f804f00c221ac0a34061806a00c41b0841f009e078c2cb8127019a018450380ed0205067e0278c09028a48e20a3c14501e5040e3b088c110a6051c28f85951811012e0458103009500c6018817c833b0e34868419b92c215a44dd4099a26e045a018c0310131062e12b853c81a7095c148409981320d84069804f212a03340c58191871a167a0c5d137038e30240c58b6c81a70e341b0913706c200d484a875d0132034c5d88ee5175a1cc434c87a517522d8493a8b8e8317051420f8d48828b1cc40a288c10ec21c1c92340d381a6049c3c8414590a605120c1c38d09b5026604c817d86c2242a0abc56f0ae6497208bcc090ede4772066c7450e86148204cc035019a026409381168133013c1b08035212a1e840e38e410132049c0ee876102fa302473e88c11b2e12a40ab417d8f421d84460885318121c3c28c8b6c819b42541b08597019a05f40c5817500d6060c0ae8085254611ea0c5c1270069060e0358e4105460c4c7e4417da12a0d843d0804f1afe30243a18464819b165c35580cd0f2622fc5ee88ab09c62d9201ec395007905d652e856512c103fe39680ff242105ce5d68ae104322d620b3d13b214a0dda0b1c6b31ff505661618aa48283231c3d488c10fce05020abc7310d3a1dbc63f41478e1e14641a9413782ba06f409b41458c3e1a720a0c80102e611f435c8d42823b0494838411980162a5c2b28a9c822b002c566404fa12a013a01ad095006904464819299120904163528ffa81b71dd438e40d9872a2422020c07f03520104039407d866201f2067c0af1725033635590c8805318a401482f4817f02fc3358c8100f62cd205fcc7900f62cb205cc9c7151601ec52b40a7801649b2050c0f90212008a043d1a3010d026e3ea8e26812311e441685ee810f0fdc277408180160eec94f87b080ff092492640698e6222ca031c20f0d0d00ce019890480ab0d84111854280a71a9433c404999b234442b18cb4805b089c01640338aca240a016cc47114900ae7ca8fb2804b06b410b40118cd628ea005c0110016407407080a080330c8c32c4011802200643a890170022161c00cc0110e7e00643bb8361203a002c3a98025202218cc07e8fd711a601a2012c01906c2087c792901d0332004400c800b0ea636641b0822f1e4a1ddc012873f0d4e00b4329829720b63f5c0c2802b1f0a12ea016c891001600b480e4019802230c4012873f003216d40058f251b0e36643a9901f203a0d8407680fd17d62c4c06c82950c6647d480b86d50f061dec2b080511d7a13040cf803318a6058c1b886c7067613fc66140338b9206fc1fd8f4f07f23c4a016c0110ea6009439f8101022a0434589825723ea405c3bd852b00650066008800b0ea6006491188908033002c8a78011804a006439f80110eee002c7928c3106c2087c117802d0172012431a839f00fe34aa024c01100160d84117821f0e7e1ddc01680b9203a30c401280490c1e049c44b81188093002c1b080a7005b0044005901d1e4a0094016878f0d5a0124319808d20b612443658e310336021c136404980223c941b0821f203a0664016802500220124329905b0d96002c1b0822f052e1ab402983dd028d014e8bb83b68093002c016802500221e3c1b0821f203a069c048801900c5) (ReplayFast.packedGroup 6 0x562053c5011be211ca037ca4917662ce40db8c8480bf06ec8e991350082002c89181070e662ce402f820d03421a6434d879f24c62194020913520120f2c08385b300fe057c2d38cfe80bf44d40208e2f0e5a1cac27d8107201216cc39e800b0e66448c1e581a1014e02340698f9500be0a9c037832704f61a8c24185c108fa0aa437981e51719029e71780991f2a10ec8ba409984ae3f5408e91f881272c8457f80c3166a178c1fc84f280cb1ccc0f8404180820454032408f872e0e54088406781c22c4a032c0411215016e00582848083049c02d80410232019402d800b203e0e5443f80071e924522020c05b0532010202dc06700b60e54003806502ea0e340c381bc80cf0e34033806b00b60104047859f0b2e16b41c680cd000e0844460888310a647f40498bad1cd2107c0d885590131024e2cb85ad0d4e06c420f865f1d762e1a047c05b000e01943998207042223040fc8d9e80cf01940d4820d00b60104003806700e701ac94b82830b2e1b4c41e40678e66081c10888c11106185c3868d9e80b70104032806700b616440cb8433241d016e03280670f420104003875d00e625843a285910a7210cc23d90fb02aa058c2b489bb00b61e0c0f9407380ca019c3d080410b62001c30885910a7210cc0358861020a40a4085825723f201cc05388d501260a74106808f0d4e130a053c0af0c9101ce0c581a880cf474c020c065000e0104039901f00ce08340a381190c222bf48a48275014e0992039c007008201940c8821111820e345b9819d23ca4832020d007008216ac2c680650c220304033823f01ce02241018073139213840ef81e704a2060a039c0410c22019406080670f42001c0c5807301da019c10687a10e6607e40cf86410d0e202c38a85f506be2b644f68351174903062d581e3020e06ac18f407380ce08340fe818c8083401c03280070c2201042c88073041a08fc0358157018204ec3d08b3723ba1a8c0ac804503ea468c5b241598302057209dc591020e16cc8ba807f0c9e039c2288429038602340ac86a30275055e032820d000e1d5c0ad842f011d01ce03280070eba019c0d391751376258420f87450ad221ac1b5404180821d7403280070c22062c03381a9020e16cc8ba8e2f1376258420f843b0c72142c7ca87450ad248c4039826102ae1f5a0c5c5910eae1cf411f806b1cd64a5c1f4812305063f2431f406f85460a9c12d83491f9249e2020c75d00ca001c020820d00ce069c8ba89bb12c2062c20f8569039901062c88065000e1d740208f23034e066a020c59100ca184411f806b00de05741ff81810b6645d40f080e7008245fc214808d03a6095c0dcc8d5054901be003806501da041c3d0806f2291069e03381070b6645d4717862d085210ec396850b1f2a01cc12b820b02b20232037c4650bea3694343888b0e221f241af81b880cb01bc08a820f00de0d8480e80450e7e001c07c8807024e021c0324147801608a2043c5ad0b2e109c0d3808681231ad40a382e903890196048800700de40741b08127100e03e410f820f041a011439f859700ca069e3ab905508b60db40d38d84812301bc80e80f906c201141cf8775024e201c107873f0b2e059c04880b7818e02da048c6a900de407407c8361008a0e7c4038195041e165c111800b012243cc23840918b2e07a4048421f841e01bc1b08223203a01140a541678eae0db2014c3e902ce00a2107c06f022a01bc80e810d01da002c0038127043d069e01783e880df242c0e3806f02a3048c73584d90351023e59b91dc80df049c0e3808f00de165c03581511201062e1c6839514c901be03781c6810f0e9c0b7406f811e062c35a80cd000e01bc2cb8b8916ca109c8d18fdb034e39048278086834f062c35a808f0b2e2d948d18fdb1712109c03780cd000e0ba4043c087032202620c5c0670456087404781a7011316ac044409584b60252047c127038e08c40478207019a001c3b088c10316083c8c78d66841f2304441838d041d08c60478207019a001c3998761118244dc118408f811e06ee8e981ba846307e434e408f840a019c115821d1f2a164489b808e845f1dd418c842480cb04640ee8064816f1e4c3578361203a03e4084839f1596049409d80b705ca121a08cc395023104f62bd850706c201142a1813d04f211647f9806d08e5087e10f82298e8a0e5454e421f807a08663b088c110a60b9c1ca8a96819311842bd80c902023fcc03684730852008a10bc75706ee1984092911484230e348a6420f96d6463c32f41d1871a07420d3c00b000e44dc0cf838d034d081e1c682b6803b007412b8b12837701ac8ba85911c5e10ec214872d0a16256c26c825704160a7415c8de7037502267ca8088840b1ad42d8843300d6164429c84f9020a03ec396844109b2095c14e91b90985023e0fc8067041a001c59b8fed23ba107c003850101da009c3998c3b0d0e190438a85f510160d7c5d4406f8b16002c219902900de093c5c4808e83fb107c7f681f98ee237fa0ddc591020e06ea0fbc30d125907d6122820110b107a60f4848283e319044f18686832b116c0ca41ef8e4630d20e9c1d31ad105f60be8e3c83cb1ccc1098fa483a70b0c1da41d196de15945be40a7a03a029c2ab406786c2019a06cc39701b1019e033803121d5019e1b0913706c2019a0e6c6c51ce1)))) (q (q (ReplayFast.packedGroup 6 0x2261c983891225013e0278393071224d2027c90707162982026c20d000a0d841aa404984aa004e0098adb00cd004e1bb809d0dc90016020800b019e00146cc804c800b012434780cf0026002c00280a70541001606780fb000a004c0058105009e47d48ed87850392022c89b404f80162eb400991371282022433186bb07ea1bac4578883113a013c72a841f08fa0ab45b0848110dd022e92a86e50f7d001607d80cf0026002c354810717d2351415e83db00e60014045913680e71dd439c825f0bce01cc30285451b09022e3058177073e1364045817e820f002c6d380ce820b0f1406740fb819e002c43540f3a08a12ea073c6a7015e123c2aa40e58b920f2c7bf40cf80924954024868f019e0124009800b0e66453c80c91f50ac21e140728827133a35fc34f87bd0d36219410d8e3b039e25e447e830b132103966bf873307161874671809881c3261c4d5894112f21d2407940cf80924954024868f019e01246cc8013001601cc80c856101c202242b080a70132198c1c581d90b9218747438fe281c302242fa87331282261c3a480f30ee22642067c0490026002c80c858f2425030e1c58b72814f0e2c5d8409987162e62044c9ab07162ea2039c7750ea61ce412f8605103501be5bf838b130901964d4838b174d01768d08bac8093004c00588a2804338fc4bb40138082002c00980210b320132009c01300421844024812709c216640208b89083e34dc0448d3e8093002c093815103522e2403981ea8043004c0058041004236640249123014e0cf40a88e41024e030c10685f500ba107c2108065256501762e780e48093049c0108d99002601040248151197a346402e841f08423214032d2850f0a05bc8d1923280bb0cf4720820d0e66039c0704049804236640208d190082004c010800b1b320194024806f00ba2eca037c06b1b32107c210806f0d5a07dc91991a3097212ec3c290c70dea0d0443883f680df0104642405d8e66338459c856304260382024c041002600846cc806500d61ccc94b81a9003608348db86990f3e012420f923308be049490140498e66375402480e080430104010800b249601361e28bb28043492c04c841f004216246a040218026008404c804d0016010406780fb00ca01745cb8d0d1992198c27e8749034217d40be405d819e04e4020806f0342198c20f800b04de010439983670d321ea47fa810511ca0e6c471805d16fe27c43f183292216086c27484ed0b7a33ba082c7330d3e1ef42fa86630d0e01041ae8da319c103ee020800b009a033c0d087330c821fac69b8d93218103ce27e83590d8d01369258099083e38b40918099083e0084009806b02a24a5c0d4828321020d241068d410ac201940268041001633845d980d70e22132c52440d789fa1c5c524404d8b6a145c0268ce48133492c009800b0082035c891809902a2030c33f88890f7a049c072c0a7078a01747f48b7e81af010468c8013019e010406b80e5024e010469b867f0cf6222438787bd0a32039e2b18ce081cb32bc33d8771192d035e0358151252e06a41418fc9041a049c65e800b0e66035c3e480e10ac201740ae80ed23be0d7c3de87110d3d0386097870d0e1e38dc12640d38bea1ccc30a8e1711121c3c8b740cf808234fa010c01324960084020802a80cb010465e40218082492c01081510016019404c80c30cc619fc44188af078a0fd45cb84f316bd030e1e28ba6814f0f145b84099878a2eba032d24b00420544032804100de02260d0867a80df010469b40658082492c69f405d972e433c5b8402180260084020924b024e017202fc563197901760898ce080431844020800b173a06a47359123041a4aac6a08561004200ae6428421197900860108e6109ae3462010c733025e32f2009c05f0026163403591650cfa04940f38d5b10462d92009c05f002601ac010810b01ce0222010c58d0b563ecc296850b0a1210ec26c809901c9004e02f802b021601ac0448257054a017c020802b0216022412b8021024e01942cc800b2246163439981a100961a6446a83490f3e47e400981b30622352c105841f041a0172032c12700d6031c94b88d523b500ae2c685ab0a5a15e47d9806b018e10ec0158257037247e202fc065014e03ec2c8805f067a390406784d880bf017c03282050b22406402080a7024e002c287815101da034c17d806f21c20aa41808d3c80df1ccc8db869b10ca0bec0618e7901c201ba073c21d0a75034e2c8806b0d52168c0698429032a11da070c48119fd034e07d84a309b2151a061c5d718a2068a053c06500be05442c8806b02ba048c3e7845503f6029c214843b09b203ca04cc25705720262060c5c907a90196032859100d610cc23d406f98ba31a460f8a1b0c4e318a032d1350082017c032800b0f42184406080ed0186494c03787330d321e7c07d810b00d61644069820d048a080423d8093083e09f402e40d38b222d6c25180cf88523502032c04100be184406080c3095a0192049cc7716c90196020805f00161e8406080ed0186494c03787330d3e1f0c34c87a900ca049c1e580cf0125019639986990f3e36940328ba6819f084c5d9406f80de292468c8bb31672321410681d7019d030e07d810b00d616443ab8127035239ac82a85c90796000c321847a818301ac2c8812702ba1f3c22a81fb252e) (q (ReplayFast.packedGroup 6 0xf8c81185f0803318440d681cb203e1d5c39f807d068a407402d82e10c7a108c1dc814d024a3a24101875706ee009c00c83e2804f3fe47cd85ea804b041c02a8003009a00140208121004a40744038027007e1abc2cb879317ba115c31e8478807f01340208107000a000c02a8121004a009c8db901d021a03e411a8807041a407c39f861115660bec043804b00e2037c1e4874d1489009e80e810d100e083480f8091004e175c01f80b70097184455980a2804b04840838055203e000c026873f000a010430881cb0272042408680a10406009402c804b015a02c405a904508ce025c2d684470ba6026a04bc611012e111c06040978f26025c35682d68097184402c879300961b741fb84e5012e16b4223809b8b2e2c6c2f7404b8c22016402585ad02d2026c849404b8f261844223859701821e2c37d804b068503062cb87930182232c2f440c18b2e11c2012c61120d206b40e5820d0eea0304351816904fa125c01240c183121844559807d068a391c05185ad01ce37142ab88630d0e04742fa8c4a81473fb434385f5205d026e7ff89c88053243c01489c680b32acc02c4077872625da038c0db00e1016603e8345022500a654d80c51529000e001812700a9000e083807706c2083480e80ed0052013439f8005008203043ab8003203e201c086822f0c0e2b1c8db8d3d0b920f2c02c8293051e026c3bb855711a606bc6c2802f1d2d026e2fb8aad0e6600fc34d86410292219442a841f0146146c2b084b080b3181c02c87770aae234c15491ef0135000e060810700ee0d84111901d009a1cfc0208067005e000c2ce809f08ba2244377825302cd000e6c380028183013400280410216041c03b8361041a4074076804d0082030480f810d01c6009c69e8b3707922922071c20d01c50306026804101820392071c5d7007e038a060c005020e0d8402680411b0e068406080db07260f2447d40db8792271a060cac7041a0302040c39312c901de03b8127020e01dc80f808100521cfc0028611020a1d5c090820d035a072c08880db0eee054480e40db809a01040c480050e66175c06d8b390d4231643e382dd051e2b1a088c077200e041a082c04d00820204002810a80ef02040148107009a001402086110242072c082875900ee40743778203040207fc1bb812d021609446a6808d07c501de014808102420104002804d020e18440858873009a01040c48105041a001401582ff236e1ccc563828f072601da082c0050c2206b4020804d020e042c3ab8b13027e011480e402b8056295a040c611000a04840e5820d009a01040838055203e06240148733166e020406d901d05c203b41008ff91a9a057c0a340db809a01040828d3c810301340838055203e010400281210c22072c10680db05c2080404040db8312175c09740c18d0e17d41c989a880e31a3455d4055809a00140208ac7072626da015c393124d00a6083804d0e7e0014020879500aa049c0388d8706c2407402280c90182132439f901d01fa0d84022875902f2143406d82231b0e00ac6968b850efa00a2015c6d505f63a3c7698fd700563df2060c611027e090410180c124ae2aca060c34500fa0302064cac3072626ca060ce4913160f3c7a6407180aa013408380050c2201c455980c1203a0d84022822301922242060c005009a18440388ab300aa1184083901d024206b4022813f109501c602a8107000a01c480e8361044604f44484071809a0014020834500fa050a001c36100ce00bc39f884d0b920f2c001889480ab015402680050082134202ac107009a010402a901f0221015602681070f2a1cfc0208131203a0d8411180c10eae015407c810d00b21ddc2ab84191b860bac1748071097616da02ccaad07961ccc02c8a4880ab03040838131203a019c1b0802f203a1cfc1f4889500aa2242060c10702620d8411a820d203a01340028041027603e408684d302aa0c9417282ef036a0bec060415581da391c071803f004e044e36a8112827701340838361203a010409d815502860b942ab413b800a041c1b08223203a004c3928041009a083401f8b3702761aa40aa8143064a0b942e0414383da050c77a4155800a013402084d2827726bc1c98abe82630134083873f000a0104308807d068a04840e581ad02621d5c09d8139021a18f421181519fba0ee20a3d1b7034504ee3ab80050c2206b4589813f008a04e680e810682630014090820d068a0104026807d0312391c097c6870bea34da090c361020d019e3ab8066823b3d1c79883a902f63baa089c2fb1ea1028e51080a31851038e39986870c821c4c2fa8855195e038c28d41119b0e039604f859d01c9043e929815c82172b1c3338d36820f013400282be80b3316402c8cfe820b1d5c6a68fab223901de47d86a105a21f1c4b282e300ee065a067c0cf203a004c11183608117053480b404da496022c3a9804d229e001480e836104464954082801281f71d4c23f877b24aa0d8480e873901f504163a9847f0ef649541b0901d0e72224407dc25302f21cbc40d840f08b61502045c0050113022c1c48393128101369258753000a1844026914f0242022492a809d10e5033e04e804906ca06b4053cb13207602c4098409d86c2407408780fd027e2c4a044c0050c2208fc1a284cf0112022e45d891081130224338832d1e35) (ReplayFast.packedGroup 6 0x2b1a012c02900ee02041c98735004900d600581a1002f005c32a8076804f002c076810d029600ac0f68082802f068432a8a94802700740008021003208ec11380ed1a8e002c21a8013002e001c01a80f907560284016803d004e0664248905b030a03ca00bc019003a0004010823b044e08340118d470016068401a80f9075600b41a2818900fa2ce401b85c9079643847218016806f064c36a82fb0b920f2c7a74035886a1ac4018c00b04ce1522009c0190d62007400080210476089c011800b021a052c08085b1002600b43ca81ee804f09d40c98c53006d009647d832b05a1008e00c8001003a002c3a9810324960122010c3610001007680e80008033000400c800b0037000c55b83950039006600080090ea6022c80e40098016000c004800d81b22ad41c989a28013002c3a980cf203a040405383608003000406580010111001630080dc800300040048005001a058400d92450256311a006c0010012006c116909508c5002600080090d66110c0024009800a00242c18003024e12ba004c0010012006400281270012000c38f4009800a049c000800500360034010925502a635242ec84d50012129c02e841f09d6410c25584811c7220fa010c001060e006e001912724aa001200cc22d0031001600d8005000249143018d490d5e0cf411682f9008618040119095053e0f9c3e8913a803700146cc801a8033487c01840058002006435983150009006e001912680330014001924b224d0016002868f114500260b88064800b0004020822d001a002400280311a92433421c92450be62ab4253806f0bb21354032805d20861aec2dd85a48013000402086b3001247d4026814e801300040028041045a1acc0188d49219a053c20f84390012143c02e809f004203c41b94009a48a1c94394872d045a02546a4843d219a1acc39d901908de059487f87d10b8500160008307008100060048001038e009400280190b2e01ac2709297024a356c1a0857e8033009400285970072006409184c6803300040128005007200640138125000e00ec2cb80cd0f42058c0e8801b006a088403581f9018e47f42b2803f0daa18248ee81a500d23d0c76782d51c0100fe2cb85ff0d4a024c1ec8b648073000c8758000804f00940028001000e000c235818f0c462e2420f8433042a15940a24001800200140138599057d009e5f58790803f2cd452282d1190100060008009800a2fac09388a2800300040028beb17650006002800917d6009400f80f719c211ac0358597003632f427e8b391492321407a807b000211ec20f92a31c9e073c0424025800a2fac451401f801200ec0024009800600143478d2a800b001400482be803743ec068810e802f0aa47d24009802e002400f80170012000c635806100722c5c103928310ce001c10888c110a61d1400d8fe8803f049c0304009804a009c3558443004a009c3558017000e001401f814f001207745c0886b114615a401c821123fa230427e88530a32006e20f844d022d002600f873b0eae0ecc381801b0bfa126454681290011009e0128017000e009c1c68e0110d62ec400c8153065e11947728bad0d7601a2013c025002e001c3988019007e11945c08bb10ad2009c108403f871a005a013c8c1113a009c77281730d3a02343d040279182214c226841f086a10e47f4814118b5006639d87571cd61c0c12f85fd22e2006401a4025802e000c8754017800a346400b8005004a1aac0a781231145005e00b8127007d005e0028017176500661bb80a9080a03a443e4017804a00fc013800519c2009439b803f00720014891804b236e0064046805f002d012e012803f00720014226841f224632f42b186fe807f00144514027835239ac09180a880330bec69e8a5f003234da012c005003b000c69540198bf20e8200bc0d71979001692587530e72000c00b84c524aa11fc3c1877b000a17f472f801d1ff500160018017098a49543a9847f0ef61e0c012842f0f0a405c2b086771b32013c002873900322c4c053863b09cd005e92a8d99000a01048a78753202e15848fa87850f0600fc81e8739029e005c0258019004d01363c287bf02521b9200cc08d18a600640e78f9d0e5e17cc02681d91281013639b838b01c1012e39c85ff212a13c4397838501d601fa00bc0170e720b7c21781770bfe13c41c2924c8083000c876403f8ea611fc3c18e5f1ff61dec2fe873904be3f94546840b01510016002802781322672002c005011100963a98739212a17fc226801d8f46014440d4005a4aa00943a98005207a1ce442d83dd003a17fc3714025a4aa1e8480c8561229e30ec519801980321cd40619224803338ec413838b0c3900163d08753000613140128019000a01cc92a801d803a2fe48564005a4aa000c22485e70ac2009411281ed0b9200146f48e3a804b2e441c5899280331e8492a8003044a07b48a7811b143a36740018a1d0236006480c85611dba0fec71d40198e6a1cdc5b440058c3a209c51c80ef147231146838ceb134a33440ea828a800701540938005020e000c02a80250032407440387570e7e009c3bb8fd711a6165c31e8472804f201c1b086070b2e116c063821704c600bc092857e803300943ab80550006041c02680050082184409081cb035a00643c9901d00b60b841bb820304023a24092814d04a2))) (q (q (ReplayFast.packedGroup 5 0x17d43358735004a0004140806300f22ba410682bb01420d92003c00d000200940039007173a009c015802d01da4032016c00117ae3034603842101a500ae012800100530f248088a02804f19c43358bfe800f0094081800d0b360d847e7901704761e0c392901d203e152407c842b000d00961c48001169d008e1c0801280430de4006401f8b362a041c08910803b0004104401b96f60e9200cc00105f9005e0008c18801b0034009c00107160e4c5a7800b150100462be8b7a801b00044aa4009982e303435d8c12800f3edc08f4005826a04cc05588b480070704000c007024e00040038003203a351c3ac800b000a1ca41b08045044e003400480751fdd00261a28008801b01b40178ff106ed002621183ef07f20fac201911307d900160008003000e0d8480e8045044e001452c4003800e049c00380010016000c92a800c800f00040058009000e00446a3903900261ddc3bd908d16822ed46be40138012004400080072072490c203901c800f0074000800b0022351c1a280090eae004c80f80170ef611fc1b08019005e108c03e800707d100663bb875700160ddc31e8e85208a0fb200bc013003a0044004875700021cfc32880a11fae234c92f8fe5005e005a009c01d0002002c0088d47068a00243ab806706c200bc00b877b07d2108c23f8012802f1d5c2fe873f04c2490c1c28057080e03fc23a4013800e01f2008c0010016006c0088b9d00110046000801100121d5c005809d000603ec00640118002007444880090002019c13080030016003439f884d112a1dec3124009801200040058011203e361c0098395072e00ca009c361203e002c80e80fd014e001c3a080ed1b0e1d844608853011d00260008011203e0d8480e80fd008a002401680010016004480f8361203a03f405387530012351c11380451b0e032400982f700a600a417d807d068a1b5472591b7005605ac06440138002002c008901f06c2407407e80a70ea600246a3822700fa0d140768d870026394422686d505f6005c005901f06c2407407e80a70ea60354563827f1e4d005e8db80a5002d004e03e834500261a9408940139ca2445a008c001003a004400981dd000e03b408c800b0431004e0008011003a043408a40118026000400c80210476083400e80231a8e002c0c48011005a040407c802b03420092008c0010032351c010801323560834011800b068a01f401386a50daa0bec8db81131c963b0400f80b9017e0042013c0010032351c01180130042007401380310476089c07c8678804f089c11d91ab004e002c03e834503120834076842b014200ac064803505ee009472380298cd6) (ReplayFast.packedGroup 3 0x407405d888701660d8a00bc003173a00160038017001624448c98004802f00040058017203a006400183d1076e2dec6d94005800a1f3405e4019829a05b2006d01d001602ec1f08db30019004600880028027008c0094009a032006a001c0190006002c0044017800e2a22009c0211281003631783b680132b1c003c37f000e0e5400b4007801a001c000859b1066305a003c0070002004c5e389550b3600940048c06804b10d48c88725202d00260048001004a004c4aa8b9d181a19ac8038bd70e6a00a416d88af116243bc0df40098002009436f801312aa2e74606900717ae00a40038bc70d72002482d84f1180e)) (q (ReplayFast.packedGroup 2 0x1400380031cae164c008800a8013000c1a592550006166c5ce922300d62d94392847b06c6468c20580b5015e02cc13580090692491400a800f008e04da005c06b03b60d8c05780b3001100160028012800f0074002c001000649540028003000e002c00f4005800a00341ef4005800600142cd80170016) (ReplayFast.packedGroup 0 0xe001400080090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46136 : (runProg 6 (evenMask 217) (s46136,get4 s46136 0) p46136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h75 h89 h94 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s46136 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4964,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5495,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6386,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,Z3775,Z270,Z270⟩,⟨Z980,(R (R Z5101 u63 63) u127 127),Z980,Z980⟩,⟨Z1879,Z5750,Z1879,Z1879⟩,⟨Z2719,(R Z6688 u104 104),Z2719,Z2719⟩⟩,⟨⟨Z476,Z4753,Z476,Z476⟩,⟨(R u7 Z1137 7),(R (R Z5267 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),Z5838,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2933 57),(R Z7463 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4872,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5389 u63 63) u127 127),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u100 Z2273 100),Z6048,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3200 126),(R Z7851 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z5019,Z894,Z894⟩,⟨Z1729,(R (R Z5541 u63 63) u127 127),Z1729,Z1729⟩,⟨(R Z2607 u116 116),Z6457,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3806,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1019 u116 116),(R Z5168 u109 109),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨Z2771,Z6887,Z2771,Z2771⟩⟩,⟨⟨Z492,Z4778,Z492,Z492⟩,⟨(R u71 Z1174 71),Z5296,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2163,(R (R Z5856 u63 63) u127 127),Z2163,Z2163⟩,⟨(R u121 Z2952 121),Z7553,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z696,Z4891,Z696,Z696⟩,⟨Z1450,Z5406,Z1450,Z1450⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z913,Z5052,Z913,Z913⟩,⟨Z1756,Z5572,Z1756,Z1756⟩,⟨Z2631,Z6520,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z338 7),Z3859,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1064,(R (R Z5189 u63 63) u127 127),Z1064,Z1064⟩,⟨Z1975,(R Z5794 u109 109),Z1975,Z1975⟩,⟨Z2848,Z6991,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4798 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1227,(R Z5319 u109 109),Z1227,Z1227⟩,⟨(R Z2213 u11 11),Z5890,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3018,Z7686,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z740 71),Z4915,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1509 62),Z5458,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2425 u63 63),Z6248,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3382⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3719,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z958,Z5081,Z958,Z958⟩,⟨(R u100 Z1799 100),(R Z5725 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2665,(R Z6611 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4171,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1101 u54 54),(R (R Z5207 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z5816 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2884,(R Z7158 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z602,Z4852,Z602,Z602⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R Z5372 u63 63) u127 127),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2242,Z6004,Z2242,Z2242⟩,⟨(R Z3092 u64 64),(R Z7780 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z795,Z4937,Z795,Z795⟩,⟨(R (R Z1602 u96 96) u127 127),Z5479,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6320,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),Z4972,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1675 1),Z5499,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z6404,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3782,Z289,Z289⟩,⟨(R u28 Z985 28),(R (R Z5114 u63 63) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1895,Z5755,Z1895,Z1895⟩,⟨(R Z2740 u54 54),(R Z6704 u116 116),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z480,Z4762,Z480,Z480⟩,⟨(R u7 Z1145 7),Z5272,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z5843,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),(R Z7477 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z654,(R Z4876 u109 109),Z654,Z654⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5393 u109 109),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u100 Z2277 100),Z6067,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,(R Z5034 u109 109),Z901,Z901⟩,⟨(R u100 Z1740 100),Z5549,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2612 u116 116),Z6472,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3823,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1023,Z5173,Z1023,Z1023⟩,⟨Z1937,Z5777,Z1937,Z1937⟩,⟨(R u126 Z2807 126),Z6892,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z4783 u63 63) u127 127),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u32 Z1191 32),(R (R Z5302 u63 63) u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2175,(R (R Z5861 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u121 Z2958 121),Z7597,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4896,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1461,(R (R Z5411 u63 63) u127 127),Z1461,Z1461⟩,⟨(R Z2320 u46 46),Z6128,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R (R Z5056 u63 63) u127 127),Z917,Z917⟩,⟨Z1765,Z5578,Z1765,Z1765⟩,⟨Z2651,(R Z6528 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z342 7),Z3863,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1073 u69 69),Z5193,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1984 7),Z5800,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2852,(R Z7007 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u75 Z573 75),Z4806,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R Z1232 u96 96),Z5323,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2220,Z5926,Z2220,Z2220⟩,⟨(R u57 Z3032 57),Z7719,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4921,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5464,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6268,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3388⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3737,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z967 u67 67),Z5085,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u100 Z1846 100),Z5736,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2671,Z6632,Z2671,Z2671⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4393,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1108,(R (R Z5221 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2038,(R Z5826 u109 109),Z2038,Z2038⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7305 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z618,Z4859,Z618,Z618⟩,⟨(R u28 Z1342 28),Z5376,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2248,Z6020,Z2248,Z2248⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7787 u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z805 u96 96),Z4945,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5483 u109 109),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2501 u104 104),Z6337,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,Z4977,Z879,Z879⟩,⟨(R u65 Z1695 65),Z5504,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6424,Z2560,Z2560⟩⟩,⟨⟨Z293,Z3789,Z293,Z293⟩,⟨Z989,Z5150,Z989,Z989⟩,⟨Z1903,Z5759,Z1903,Z1903⟩,⟨Z2757,Z6713,Z2757,Z2757⟩⟩,⟨⟨Z484,(R (R Z4767 u63 63) u127 127),Z484,Z484⟩,⟨(R u71 Z1158 71),Z5278,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u109 109),Z5848,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2944 57),(R Z7484 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4882 u63 63) u109 109) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1410 28),Z5397,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2283 100),Z6080,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,Z5040,Z905,Z905⟩,⟨Z1746,(R Z5559 u109 109),Z1746,Z1746⟩,⟨Z2619,(R Z6488 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z330 71),Z3828,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,Z5178,Z1046,Z1046⟩,⟨Z1956,(R (R Z5782 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u126 Z2815 126),(R Z6896 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4790,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u32 Z1200 32),Z5308,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2186,(R (R Z5865 u63 63) u127 127),Z2186,Z2186⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7641 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4900 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1472,(R (R Z5416 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u126 Z2391 126),(R Z6151 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,Z5067,Z941,Z941⟩,⟨(R Z1789 u36 36),Z5582,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2657,Z6576,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),Z3874,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,Z5199,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R (R Z5806 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2858,Z7064,Z2858,Z2858⟩⟩,⟨⟨(R u75 Z579 75),Z4810,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u57 Z1242 57),Z5330,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u75 Z2225 75),Z5960,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u121 Z3047 121),(R Z7732 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u32 Z768 32),Z4927,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1553,Z5469,Z1553,Z1553⟩,⟨(R Z2452 u127 127),Z6284,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3750,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),Z5092,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5741,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2679,Z6652,Z2679,Z2679⟩⟩,⟨⟨Z453,Z4733,Z453,Z453⟩,⟨(R Z1123 u94 94),Z5229,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2052 u36 36),(R Z5830 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2908,(R Z7439 u104 104),Z2908,Z2908⟩⟩,⟨⟨Z624,Z4863,Z624,Z624⟩,⟨(R u75 Z1384 75),Z5380,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2255,Z6030,Z2255,Z2255⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7793,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z809 u96 96),Z4950,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2506 u104 104),Z6348,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,Z5007,Z887,Z887⟩,⟨(R u65 Z1703 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u54 54),Z6440,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R Z297 u69 69),Z3800,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1002,Z5158,Z1002,Z1002⟩,⟨(R Z1920 u69 69),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2766,Z6852,Z2766,Z2766⟩⟩,⟨⟨Z488,Z4774,Z488,Z488⟩,⟨(R u71 Z1167 71),(R Z5286 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u46 46),(R (R Z5852 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2948 57),Z7508,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z680,Z4886,Z680,Z680⟩,⟨(R u28 Z1414 28),(R (R Z5402 u63 63) u127 127),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2287,Z6100,Z2287,Z2287⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,(R (R Z5046 u63 63) u127 127),Z909,Z909⟩,⟨(R u100 Z1752 100),(R Z5564 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2625,Z6504,Z2625,Z2625⟩⟩,⟨⟨Z334,Z3837,Z334,Z334⟩,⟨Z1054,Z5184,Z1054,Z1054⟩,⟨(R Z1971 u104 104),Z5786,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2825,Z6900,Z2825,Z2825⟩⟩,⟨⟨Z546,Z4794,Z546,Z546⟩,⟨Z1215,(R (R Z5312 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2194,Z5869,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7657,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4904,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1497 u94 94),Z5427,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,Z3372⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3713,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z947,(R (R Z5072 u63 63) u127 127),Z947,Z947⟩,⟨(R u100 Z1793 100),(R (R Z5586 u63 63) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2661 u116 116),Z6592,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3878,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1082,Z5203,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5812,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2875 u127 127),Z7078,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z587,Z4822,Z587,Z587⟩,⟨(R u28 Z1291 28),(R (R Z5339 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u75 Z2233 75),Z5980,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u121 Z3060 121),(R Z7774 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4933,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1579 u63 63),Z5474,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2461,Z6300,Z2461,Z2461⟩,Z3452⟩⟩,⟨⟨⟨Z261,Z3759,Z261,Z261⟩,⟨Z976,Z5097,Z976,Z976⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5745,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R Z2689 u36 36),Z6672,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z469,Z4748,Z469,Z469⟩,⟨(R Z1128 u94 94),Z5233,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2056 u36 36),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7456 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z637,(R (R Z4867 u63 63) u127 127),Z637,Z637⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5385,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2269,Z6041,Z2269,Z2269⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z7809 u104 104),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4958 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5491,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2518 57),Z6368,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z4965 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1668 1),Z5496,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),Z6392,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z271,Z3776,Z271,Z271⟩,⟨Z982,(R Z5107 u109 109),Z982,Z982⟩,⟨Z1888,(R (R Z5751 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2732,(R Z6695 u116 116),Z2732,Z2732⟩⟩,⟨⟨Z477,Z4758,Z477,Z477⟩,⟨(R u7 Z1139 7),Z5268,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z5840,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2935 57),Z7464,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z4873,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5390 u109 109),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2274,Z6052,Z2274,Z2274⟩,⟨(R u126 Z3201 126),(R Z7852 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3620,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z895,Z5027,Z895,Z895⟩,⟨(R Z1734 u36 36),Z5545,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2608 u116 116),Z6460,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3808,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5169 u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1925,(R (R Z5773 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u126 Z2800 126),Z6888,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u75 Z522 75),Z4780,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u71 Z1175 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z5858,Z2164,Z2164⟩,⟨(R u121 Z2954 121),(R Z7562 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4892,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1455,(R (R Z5407 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2313,Z6116,Z2313,Z2313⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z914,(R (R Z5053 u63 63) u127 127),Z914,Z914⟩,⟨Z1757,Z5575,Z1757,Z1757⟩,⟨Z2632,Z6521,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z339 7),Z3860,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1067,Z5190,Z1067,Z1067⟩,⟨(R Z1976 u104 104),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2849 u63 63),Z7002,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z564,Z4799,Z564,Z564⟩,⟨(R Z1229 u96 96),Z5320,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2216,Z5906,Z2216,Z2216⟩,⟨(R u57 Z3020 57),(R Z7687 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4917,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u62 Z1510 62),Z5459,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2426 u63 63),Z6252,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3384⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3729,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z961,Z5082,Z961,Z961⟩,⟨Z1805,(R Z5730 u109 109),Z1805,Z1805⟩,⟨Z2667,(R Z6612 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z418 65),Z4305,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1102 u54 54),Z5208,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2022 71),(R Z5819 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2885,(R Z7161 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z606,Z4853,Z606,Z606⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5373,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2243,Z6008,Z2243,Z2243⟩,⟨(R Z3118 u116 116),Z7783,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z797,Z4938,Z797,Z797⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5480 u63 63) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6324,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z859 u89 89),Z4973,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u65 Z1689 65),Z5500,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z6408,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z290,Z3783,Z290,Z290⟩,⟨Z986,Z5146,Z986,Z986⟩,⟨Z1897,Z5756,Z1897,Z1897⟩,⟨(R Z2741 u54 54),Z6705,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z481,Z4764,Z481,Z481⟩,⟨(R u7 Z1146 7),Z5273,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z5844,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),(R (R Z7481 u104 104) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z657,(R Z4879 u109 109),Z657,Z657⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5394 u109 109),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u100 Z2279 100),Z6068,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z902,(R (R (R Z5035 u63 63) u109 109) u127 127),Z902,Z902⟩,⟨(R u100 Z1741 100),(R (R Z5550 u63 63) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2613,(R Z6476 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3824,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,Z5174,Z1032,Z1032⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5778 u63 63) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z6893,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u75 Z535 75),Z4784,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u32 Z1193 32),Z5304,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2177,(R (R Z5862 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u121 Z2959 121),Z7601,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4897 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1464,Z5413,Z1464,Z1464⟩,⟨(R u126 Z2386 126),Z6136,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3337⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,⟨Z926,Z5057,Z926,Z926⟩,⟨Z1779,Z5579,Z1779,Z1779⟩,⟨Z2652,Z6529,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z343 7),Z3866,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1074 u69 69),Z5194,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1986 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2854,(R Z7025 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u75 Z574 75),Z4807,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1233 u96 96),Z5324,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u75 Z2222 75),Z5930,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u57 Z3033 57),Z7727,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4922,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u62 Z1518 62),Z5466,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2449 u109 109),Z6272,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3738,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z968 u67 67),Z5086,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u100 Z1848 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2673,(R Z6636 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z431 65),Z4673,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1109,Z5224,Z1109,Z1109⟩,⟨Z2044,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2044,Z2044⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7351 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z620,(R Z4860 u109 109),Z620,Z620⟩,⟨(R u28 Z1346 28),Z5377,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2249,(R Z6024 u116 116),Z2249,Z2249⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7788 u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z806,Z4946,Z806,Z806⟩,⟨(R u32 Z1608 32),(R Z5484 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2502 u104 104),Z6340,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R Z4978 u63 63) u127 127),Z882,Z882⟩,⟨(R u65 Z1698 65),(R (R Z5505 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6428,Z2576,Z2576⟩⟩,⟨⟨(R Z294 u69 69),Z3793,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z990 28),Z5151,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1909,(R (R Z5760 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2758,Z6739,Z2758,Z2758⟩⟩,⟨⟨Z485,Z4768,Z485,Z485⟩,⟨(R u71 Z1161 71),Z5283,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2138,(R (R Z5849 u63 63) u127 127),Z2138,Z2138⟩,⟨(R u57 Z2945 57),Z7487,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4883,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5399,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2284,(R Z6084 u104 104),Z2284,Z2284⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z906,(R (R Z5041 u63 63) u127 127),Z906,Z906⟩,⟨(R u100 Z1749 100),(R Z5560 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2620,Z6489,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z3829,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1047,Z5180,Z1047,Z1047⟩,⟨Z1957,Z5783,Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z6897,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4791 u109 109),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1205,(R (R Z5309 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2187,Z5866,Z2187,Z2187⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7652,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4901,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,(R (R Z5417 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u126 Z2393 126),(R Z6152 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z942,Z5069,Z942,Z942⟩,⟨(R Z1790 u36 36),(R (R Z5583 u63 63) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2658,Z6580,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),Z3875,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1078,(R Z5200 u109 109),Z1078,Z1078⟩,⟨(R u7 Z1993 7),Z5807,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,Z7068,Z2863,Z2863⟩⟩,⟨⟨(R u75 Z581 75),Z4811,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u57 Z1248 57),(R Z5332 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z5968,Z2226,Z2226⟩,⟨(R u121 Z3048 121),Z7769,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u32 Z770 32),Z4928,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1554 32),Z5470,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6288 u116 116),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3752,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,Z5093,Z973,Z973⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5742 u63 63) u127 127),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2681,(R Z6656 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z456,Z4734,Z456,Z456⟩,⟨(R Z1124 u94 94),Z5230,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2053 u36 36),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2913,Z7440,Z2913,Z2913⟩⟩,⟨⟨Z625,Z4864,Z625,Z625⟩,⟨(R u75 Z1386 75),(R (R Z5381 u63 63) u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2258,Z6031,Z2258,Z2258⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7794 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z810 u96 96),(R (R Z4951 u63 63) u127 127),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u32 Z1614 32),Z5488,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2507,Z6352,Z2507,Z2507⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z888,Z5010,Z888,Z888⟩,⟨(R u65 Z1704 65),(R Z5534 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u54 54),(R Z6444 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R Z298 u69 69),Z3801,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1008,Z5163,Z1008,Z1008⟩,⟨(R (R Z1921 u69 69) u109 109),Z5768,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2767,Z6853,Z2767,Z2767⟩⟩,⟨⟨Z489,Z4775,Z489,Z489⟩,⟨(R u71 Z1169 71),(R Z5290 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u46 46),Z5853,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2949 121),(R Z7520 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z683,Z4887,Z683,Z683⟩,⟨(R u28 Z1418 28),Z5403,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u100 Z2288 100),Z6108,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,Z5049,Z910,Z910⟩,⟨(R u100 Z1753 100),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2626,Z6508,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z335 7),Z3839,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1056,Z5185,Z1056,Z1056⟩,⟨(R Z1972 u104 104),(R (R Z5787 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2826,Z6928,Z2826,Z2826⟩⟩,⟨⟨(R u28 Z558 28),Z4795,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1220,Z5316,Z1220,Z1220⟩,⟨Z2200,(R (R Z5870 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7658 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4905,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5428,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2402,Z6236,Z2402,Z2402⟩,Z3373⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3715,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z948,Z5073,Z948,Z948⟩,⟨(R u100 Z1794 100),(R (R Z5716 u63 63) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2662 u116 116),(R Z6596 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z386 u104 104),Z3879,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1087,Z5204,Z1087,Z1087⟩,⟨(R u71 Z2016 71),(R (R Z5813 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2876 u127 127),Z7079,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z590,(R (R Z4825 u63 63) u127 127),Z590,Z590⟩,⟨(R u28 Z1300 28),Z5364,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u75 Z2234 75),Z5984,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3069 u127 127),Z7776,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z785,Z4934,Z785,Z785⟩,⟨Z1590,Z5475,Z1590,Z1590⟩,⟨Z2463,Z6304,Z2463,Z2463⟩,Z3454⟩⟩,⟨⟨⟨Z267,Z3760,Z267,Z267⟩,⟨Z977,Z5098,Z977,Z977⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z5746 u63 63) u127 127),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R Z2690 u36 36),(R Z6680 u104 104),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z470,Z4749,Z470,Z470⟩,⟨Z1129,(R (R Z5234 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2083,(R Z5835 u109 109),Z2083,Z2083⟩,⟨(R Z2928 u104 104),Z7457,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z646 u69 69),Z4869,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1397 28),Z5386,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2270 100),Z6043,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3195 126),Z7812,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z819 1),Z4959,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5492,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 Z2525 57),Z6376,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4968,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5497,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z6396 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z287,Z3778,Z287,Z287⟩,⟨Z983,Z5110,Z983,Z983⟩,⟨Z1893,(R (R Z5752 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2735,Z6700,Z2735,Z2735⟩⟩,⟨⟨Z478,Z4759,Z478,Z478⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),Z5841,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2936 57),Z7465,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z652,Z4874,Z652,Z652⟩,⟨(R u28 Z1403 28),(R Z5391 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2275,Z6056,Z2275,Z2275⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z897,(R Z5031 u109 109),Z897,Z897⟩,⟨(R Z1735 u36 36),Z5546,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2610 u116 116),Z6464,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3818,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z5171 u63 63) u109 109) u127 127),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1928,Z5774,Z1928,Z1928⟩,⟨(R u126 Z2803 126),Z6889,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u75 Z525 75),Z4781,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1177,Z5298,Z1177,Z1177⟩,⟨Z2166,(R (R Z5859 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u121 Z2955 121),Z7563,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4893 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1458,Z5409,Z1458,Z1458⟩,⟨(R Z2316 u46 46),Z6120,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z5054,Z915,Z915⟩,⟨Z1758,(R (R Z5576 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2633,Z6524,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z340 7),Z3861,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1070 u69 69),(R (R Z5191 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1977,Z5796,Z1977,Z1977⟩,⟨(R Z2850 u63 63),Z7005,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u28 Z565 28),Z4803,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1230 u96 96),Z5321,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2217,Z5910,Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z7701,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4918,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5462,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R Z2427 u63 63),Z6260,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3385⟩⟩,⟨⟨⟨Z184,Z3733,Z184,Z184⟩,⟨(R Z964 u67 67),Z5083,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1808,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1808,Z1808⟩,⟨Z2668,Z6620,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z4307,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1103,Z5216,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z5821 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,(R Z7164 u104 104),Z2888,Z2888⟩⟩,⟨⟨Z609,Z4857,Z609,Z609⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5374 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2245,(R Z6012 u104 104),Z2245,Z2245⟩,⟨(R (R Z3119 u92 92) u116 116),Z7784,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z799,Z4942,Z799,Z799⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5481 u109 109),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6328,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z4975,Z864,Z864⟩,⟨(R u65 Z1692 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6416,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z291,Z3784,Z291,Z291⟩,⟨(R u28 Z987 28),(R (R Z5147 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1898,Z5757,Z1898,Z1898⟩,⟨(R Z2743 u54 54),Z6708,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z482,Z4765,Z482,Z482⟩,⟨(R u7 Z1148 7),Z5275,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5845,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2942 57),(R Z7482 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z663,(R Z4880 u109 109),Z663,Z663⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5395 u109 109),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2281,Z6072,Z2281,Z2281⟩,(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z903,Z5036,Z903,Z903⟩,⟨Z1743,Z5557,Z1743,Z1743⟩,⟨Z2614,Z6480,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z321 71),Z3825,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1038,Z5176,Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),Z5779,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6894,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u75 Z538 75),Z4788,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1195,Z5305,Z1195,Z1195⟩,⟨Z2183,Z5863,Z2183,Z2183⟩,⟨(R u121 Z2961 121),(R Z7603 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z705,Z4898,Z705,Z705⟩,⟨Z1469,(R (R Z5414 u63 63) u127 127),Z1469,Z1469⟩,⟨(R u126 Z2388 126),Z6140,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3694,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,Z5058,Z938,Z938⟩,⟨(R Z1787 u36 36),(R (R Z5580 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2655,Z6532,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z3868,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1075 u69 69),Z5197,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1987 7),Z5802,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2855,(R Z7032 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u75 Z576 75),Z4808,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R Z1234 u96 96),Z5325,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2223,Z5942,Z2223,Z2223⟩,⟨(R u57 Z3034 57),(R Z7728 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4923,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u62 Z1519 62),Z5467,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6276 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3441⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3739,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z969 u67 67),(R (R Z5087 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u100 Z1853 100),Z5738,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2675,Z6644,Z2675,Z2675⟩⟩,⟨⟨Z440,(R (R Z4707 u63 63) u127 127),Z440,Z440⟩,⟨Z1114,Z5225,Z1114,Z1114⟩,⟨Z2050,(R Z5828 u109 109),Z2050,Z2050⟩,⟨(R (R Z2902 u54 54) u64 64),Z7367,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z621,Z4861,Z621,Z621⟩,⟨Z1352,Z5378,Z1352,Z1352⟩,⟨Z2252,Z6028,Z2252,Z2252⟩,⟨Z3124,(R (R Z7789 u104 104) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R Z807 u96 96),Z4947,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u32 Z1609 32),(R Z5485 u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2504 u104 104),(R Z6343 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z5005,Z883,Z883⟩,⟨(R u65 Z1700 65),Z5506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u54 54),(R Z6432 u104 104),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R Z295 u69 69),Z3795,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z997,Z5155,Z997,Z997⟩,⟨(R Z1918 u109 109),(R Z5763 u109 109),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2761,Z6784,Z2761,Z2761⟩⟩,⟨⟨Z486,Z4769,Z486,Z486⟩,⟨(R u71 Z1163 71),(R (R Z5284 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2145,Z5850,Z2145,Z2145⟩,⟨(R u57 Z2946 57),(R Z7488 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4884,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5400,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u100 Z2285 100),Z6092,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z5042,Z907,Z907⟩,⟨(R u100 Z1750 100),(R Z5562 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2621,Z6492,Z2621,Z2621⟩⟩,⟨⟨(R u71 Z332 71),Z3830,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1049,Z5181,Z1049,Z1049⟩,⟨Z1959,Z5784,Z1959,Z1959⟩,⟨(R u126 Z2818 126),Z6898,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z4792,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1209,Z5310,Z1209,Z1209⟩,⟨Z2188,(R (R Z5867 u63 63) u127 127),Z2188,Z2188⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7653,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4902 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5420,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u126 Z2394 126),Z6159,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3357⟩⟩,⟨⟨⟨Z162,Z3710,Z162,Z162⟩,⟨Z943,Z5070,Z943,Z943⟩,⟨Z1791,Z5584,Z1791,Z1791⟩,⟨Z2659,(R Z6584 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z365 71),Z3876,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,Z5201,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5809,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2872 u127 127),Z7073,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z583,(R (R Z4812 u63 63) u127 127),Z583,Z583⟩,⟨Z1288,Z5334,Z1288,Z1288⟩,⟨(R u75 Z2228 75),Z5972,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u121 Z3058 121),Z7772,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z771,Z4931,Z771,Z771⟩,⟨(R u32 Z1555 32),Z5471,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2454,Z6292,Z2454,Z2454⟩,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,Z5095,Z974,Z974⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5743,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2684,Z6664,Z2684,Z2684⟩⟩,⟨⟨Z459,Z4745,Z459,Z459⟩,⟨(R Z1126 u94 94),Z5231,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2054,(R Z5832 u109 109),Z2054,Z2054⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7442 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z628,Z4865,Z628,Z628⟩,⟨(R u75 Z1387 75),Z5383,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2261,Z6032,Z2261,Z2261⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7795,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z811,Z4955,Z811,Z811⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5489,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u57 Z2509 57),Z6356,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z891,Z5015,Z891,Z891⟩,⟨Z1706,Z5538,Z1706,Z1706⟩,⟨Z2596,Z6448,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),Z3803,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1017 u92 92),(R (R Z5164 u63 63) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5769,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2769,Z6885,Z2769,Z2769⟩⟩,⟨⟨Z490,(R Z4776 u109 109),Z490,Z490⟩,⟨(R u71 Z1171 71),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u46 46),Z5854,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2950 121),Z7532,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z685,(R (R Z4888 u63 63) u127 127),Z685,Z685⟩,⟨Z1447,Z5404,Z1447,Z1447⟩,⟨Z2291,Z6111,Z2291,Z2291⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z911,(R (R Z5050 u63 63) u127 127),Z911,Z911⟩,⟨(R u100 Z1754 100),Z5570,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2629,Z6512,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z336 7),Z3854,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1058,(R (R Z5186 u63 63) u127 127),Z1058,Z1058⟩,⟨(R Z1973 u104 104),(R (R Z5788 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2832,Z6942,Z2832,Z2832⟩⟩,⟨⟨(R u28 Z560 28),Z4796,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1221,Z5317,Z1221,Z1221⟩,⟨Z2206,(R (R Z5871 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7659,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4906,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5429,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2408,Z6240,Z2408,Z2408⟩,Z3375⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3716,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z950,Z5078,Z950,Z950⟩,⟨(R u100 Z1796 100),Z5723,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2663 u116 116),Z6600,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨(R Z1098 u54 54),Z5205,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2018 71),Z5814,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2877 u127 127),(R Z7080 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z598 u92 92),Z4849,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1302 28),Z5369,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u75 Z2235 75),Z5988,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3071,Z7778,Z3071,Z3071⟩⟩,⟨⟨Z788,Z4935,Z788,Z788⟩,⟨Z1591,Z5477,Z1591,Z1591⟩,⟨Z2472,Z6308,Z2472,Z2472⟩,Z3456⟩⟩,⟨⟨⟨Z268,Z3762,Z268,Z268⟩,⟨(R u28 Z978 28),Z5099,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R Z2691 u36 36),(R (R Z6683 u104 104) u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z472,(R (R Z4750 u63 63) u127 127),Z472,Z472⟩,⟨(R u7 Z1132 7),Z5261,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7458,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4870,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u28 Z1398 28),Z5387,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2271,Z6044,Z2271,Z2271⟩,⟨(R u126 Z3197 126),(R Z7817 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4960,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R (R Z5493 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6380,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4971 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),(R (R Z5498 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6400,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z3780,Z288,Z288⟩,⟨(R u28 Z984 28),Z5111,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1894,Z5754,Z1894,Z1894⟩,⟨Z2738,(R Z6703 u116 116),Z2738,Z2738⟩⟩,⟨⟨Z479,Z4761,Z479,Z479⟩,⟨(R u7 Z1143 7),Z5271,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R (R Z5842 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2938 57),(R Z7472 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z653,(R (R Z4875 u63 63) u127 127),Z653,Z653⟩,⟨(R u28 Z1404 28),(R Z5392 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2276 100),Z6060,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,(R Z5032 u109 109),Z899,Z899⟩,⟨(R u100 Z1739 100),Z5547,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2611,Z6468,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z316 7),Z3821,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5172,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1931,Z5775,Z1931,Z1931⟩,⟨(R u126 Z2806 126),Z6890,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u75 Z529 75),Z4782,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1182,Z5301,Z1182,Z1182⟩,⟨Z2171,Z5860,Z2171,Z2171⟩,⟨(R u121 Z2956 121),Z7587,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4894,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1459,Z5410,Z1459,Z1459⟩,⟨(R Z2318 u46 46),Z6124,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z916,(R (R Z5055 u63 63) u127 127),Z916,Z916⟩,⟨Z1763,Z5577,Z1763,Z1763⟩,⟨Z2635,(R Z6527 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z341 7),Z3862,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1072 u69 69),(R (R Z5192 u63 63) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1981 7),Z5799,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u63 63),Z7006,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u28 Z566 28),Z4804,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1231,Z5322,Z1231,Z1231⟩,⟨(R u75 Z2219 75),Z5918,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u57 Z3022 57),(R Z7703 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4919,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5463 u63 63) u127 127),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2432,Z6264,Z2432,Z2432⟩,Z3386⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3735,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z966 u67 67),Z5084,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1817 u67 67),Z5733,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2670,Z6628,Z2670,Z2670⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4365 u63 63) u127 127),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1105,Z5219,Z1105,Z1105⟩,⟨(R Z2024 u104 104),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2897,Z7303,Z2897,Z2897⟩⟩,⟨⟨Z615,(R (R Z4858 u63 63) u127 127),Z615,Z615⟩,⟨Z1341,Z5375,Z1341,Z1341⟩,⟨Z2246,Z6016,Z2246,Z2246⟩,⟨(R Z3120 u92 92),(R Z7785 u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z802,(R Z4944 u109 109),Z802,Z802⟩,⟨(R Z1605 u127 127),(R Z5482 u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2487,(R Z6332 u104 104),Z2487,Z2487⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3583,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,Z4976,Z877,Z877⟩,⟨(R u65 Z1694 65),Z5503,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z6420,Z2556,Z2556⟩⟩,⟨⟨Z292,Z3787,Z292,Z292⟩,⟨(R u28 Z988 28),Z5148,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1900,Z5758,Z1900,Z1900⟩,⟨(R Z2744 u54 54),(R Z6712 u116 116),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z483,Z4766,Z483,Z483⟩,⟨(R u7 Z1149 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R (R Z5846 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2943 57),Z7483,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4881 u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1409 28),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u100 Z2282 100),Z6076,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z904,Z5037,Z904,Z904⟩,⟨Z1744,(R (R Z5558 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2616,Z6484,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z322 71),Z3827,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,(R (R Z5177 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1955,Z5781,Z1955,Z1955⟩,⟨(R u126 Z2813 126),Z6895,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4789,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u32 Z1197 32),Z5307,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2185,Z5864,Z2185,Z2185⟩,⟨(R u121 (R Z2964 u89 89) 121),(R Z7628 u116 116),(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4899,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1470,Z5415,Z1470,Z1470⟩,⟨(R u126 Z2390 126),Z6148,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,Z5059,Z940,Z940⟩,⟨(R Z1788 u36 36),Z5581,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,Z6572,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),Z3873,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,Z5198,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5805,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,(R Z7036 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u75 Z577 75),Z4809,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u57 Z1239 57),(R (R Z5326 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u75 Z2224 75),Z5956,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 Z3046 121),Z7731,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z758,Z4926,Z758,Z758⟩,⟨(R u62 Z1520 62),Z5468,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6280,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3741,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z970,Z5088,Z970,Z970⟩,⟨(R u100 Z1859 100),Z5740,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2677,(R Z6648 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z452,Z4709,Z452,Z452⟩,⟨Z1115,(R Z5227 u109 109),Z1115,Z1115⟩,⟨(R Z2051 u36 36),(R Z5829 u109 109),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7425,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z623,Z4862,Z623,Z623⟩,⟨Z1359,Z5379,Z1359,Z1359⟩,⟨Z2254,Z6029,Z2254,Z2254⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7792 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z808 u96 96),Z4948,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5486 u109 109),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2505 u104 104),(R Z6344 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,Z5006,Z885,Z885⟩,⟨(R u65 Z1701 65),(R (R Z5507 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u54 54),Z6436,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R Z296 u69 69),Z3799,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z999,(R (R Z5156 u63 63) u127 127),Z999,Z999⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5766 u109 109),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2764,Z6836,Z2764,Z2764⟩⟩,⟨⟨Z487,Z4770,Z487,Z487⟩,⟨(R u71 Z1165 71),(R Z5285 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,(R (R Z5851 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u57 Z2947 57),Z7492,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,Z4885,Z679,Z679⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5401,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2286 100),(R Z6095 u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z5045,Z908,Z908⟩,⟨(R u100 Z1751 100),(R Z5563 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2623,Z6500,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3833,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1051,(R (R Z5182 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1960,(R (R Z5785 u63 63) u127 127),Z1960,Z1960⟩,⟨Z2821,(R Z6899 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4793,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1212,(R (R Z5311 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2189,(R (R Z5868 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7656,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4903 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z5423 u109 109),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R Z2396 u109 109),Z6160,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3359⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3712,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z945,Z5071,Z945,Z945⟩,⟨(R u100 Z1792 100),(R (R Z5585 u63 63) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2660 u116 116),Z6588,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3877,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1081,Z5202,Z1081,Z1081⟩,⟨(R u7 Z1996 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2873 u127 127),(R Z7077 u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z585,(R Z4818 u109 109),Z585,Z585⟩,⟨(R u28 Z1290 28),Z5336,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u75 Z2230 75),Z5976,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u121 Z3059 121),Z7773,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u32 Z774 32),Z4932,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1556 32),(R (R Z5472 u63 63) u127 127),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2459,Z6296,Z2459,Z2459⟩,Z3451⟩⟩,⟨⟨⟨Z247,Z3756,Z247,Z247⟩,⟨(R u28 Z975 28),Z5096,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5744,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2687 u36 36),(R Z6668 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z467,Z4746,Z467,Z467⟩,⟨(R Z1127 u94 94),Z5232,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2055 u36 36),(R Z5833 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2926 u116 116),Z7443,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z631,Z4866,Z631,Z631⟩,⟨(R (R Z1389 u89 89) u92 92),Z5384,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R Z2267 u36 36),Z6040,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7796 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5490,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u57 Z2512 57),Z6360,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z5016,Z892,Z892⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨Z2605,Z6452,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z306 7),Z3805,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5165 u109 109),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R (R Z1923 u69 69) u109 109),Z5771,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2770,Z6886,Z2770,Z2770⟩⟩,⟨⟨Z491,Z4777,Z491,Z491⟩,⟨(R u71 Z1172 71),Z5293,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u46 46),Z5855,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2951 121),(R Z7537 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z689,Z4889,Z689,Z689⟩,⟨Z1449,Z5405,Z1449,Z1449⟩,⟨Z2308,Z6112,Z2308,Z2308⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z912,Z5051,Z912,Z912⟩,⟨Z1755,(R (R Z5571 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2630,(R Z6516 u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z337 7),Z3858,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1060,Z5188,Z1060,Z1060⟩,⟨(R Z1974 u104 104),(R Z5793 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2846 u63 63),(R Z6944 u116 116),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u28 Z562 28),Z4797,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1224,Z5318,Z1224,Z1224⟩,⟨(R Z2212 u11 11),(R (R Z5872 u63 63) u127 127),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7683 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4914,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 Z1507 62),(R (R Z5430 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2423,Z6244,Z2423,Z2423⟩,Z3380⟩⟩,⟨⟨⟨Z181,Z3718,Z181,Z181⟩,⟨Z952,Z5079,Z952,Z952⟩,⟨(R u100 Z1797 100),(R (R Z5724 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2664 u116 116),Z6604,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3979,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1100 u54 54),Z5206,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5815 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,Z7142,Z2878,Z2878⟩⟩,⟨⟨Z599,(R Z4851 u109 109),Z599,Z599⟩,⟨Z1313,Z5371,Z1313,Z1313⟩,⟨Z2236,Z5996,Z2236,Z2236⟩,⟨(R u28 Z3091 28),Z7779,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z791,(R (R Z4936 u63 63) u127 127),Z791,Z791⟩,⟨(R (R Z1601 u96 96) u127 127),Z5478,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6316,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3458⟩⟩,⟨⟨⟨Z269,Z3763,Z269,Z269⟩,⟨(R u28 Z979 28),Z5100,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1876,(R (R Z5749 u63 63) u127 127),Z1876,Z1876⟩,⟨(R Z2692 u36 36),(R (R Z6684 u104 104) u116 116),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z473,Z4752,Z473,Z473⟩,⟨(R u7 Z1135 7),Z5266,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7460,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z4871,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5388,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2272,Z6047,Z2272,Z2272⟩,⟨(R u126 Z3198 126),(R Z7849 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4963,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z6384 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46136 ok46136)
