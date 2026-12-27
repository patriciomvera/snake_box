import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s34359 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 2214846491) (lf 8412670146501176623132) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 8412670172889455689804) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1044923084412551188) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 94562295316487) (lf 221195) (lf 221195)) (node (lf 6778298373) (lf 15301640232) (lf 6778298373) (lf 6778298373)) (node (lf 59928551710789) (lf 693631316683603980) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023635) (lf 8781442897289941483546) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 128651921129578) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 8043618185729653817398) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 7305631303900850290696) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 1044931881713664038) (lf 3277079) (lf 3277079))) (node (node (lf 88520954929301) (lf 126454038577176) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 112162668904506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967062686) (lf 1071975467697684488) (lf 14967062686) (lf 14967062686)) (node (lf 3227973) (lf 936859785516154954) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 128656551526476) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355992209000642732106) (lf 7453376399873705295892) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 112711552966797) (lf 1026920777309929483) (lf 112711552966797) (lf 112711552966797)) (node (lf 88858040197222780681601030) (lf 100067101294636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 15571026043) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 747685503637438496) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704425491) (lf 8633778871607937433624) (lf 5704425491) (lf 5704425491)) (node (lf 35737416605737) (lf 918834385313693750) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470487) (lf 747672309497905160) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211553) (lf 1044943976341749798) (lf 3211553) (lf 3211553))) (node (node (lf 119307817394313) (lf 774704902110019612) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819325107) (lf 126456320278586) (lf 12819325107) (lf 12819325107)) (node (lf 7181459523) (lf 8191020978444014092300) (lf 7181459523) (lf 7181459523)) (node (lf 3490125) (lf 7674737351848366751806) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 954846692946640920) (lf 4630814725) (lf 4630814725)) (node (lf 88521357631641) (lf 102258876825640) (lf 88521357631641) (lf 88521357631641)) (node (lf 128107132035209) (lf 128657088397396) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648378493627121710) (lf 8191075027137100775446) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1695889) (lf 954873081225707592) (lf 1695889) (lf 1695889)) (node (lf 1333091880732491784) (lf 8633977040986658373676) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972619) (lf 6124985639985762959368) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 936836688792551456) (lf 3318163) (lf 3318163))) (node (node (lf 954848893111279762) (lf 819738699360550936) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3691405347) (lf 12214517814) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 855785093397463048) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 936845484885573680) (lf 3178801) (lf 3178801))) (node (node (lf 102814874558611) (lf 8412535038512355262492) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192414) (lf 1035944469373550656) (lf 105015844192414) (lf 105015844192414)) (node (lf 59930162274341) (lf 855785093665898508) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391835) (lf 8191291226307494019142) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 1053928081825431563) (lf 1630343) (lf 1630343)) (node (lf 15235063971) (lf 13422362664) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 126458467762266) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908913) (lf 972891878788300822) (lf 1908913) (lf 1908913))) (node (node (lf 3288604689) (lf 1053958868151468043) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 94566053756972) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432137) (lf 8191029983444245594120) (lf 14027432137) (lf 14027432137)) (node (lf 3260685) (lf 7305703376888051138596) (lf 3260685) (lf 3260685))) (node (node (lf 87421443301523) (lf 109961363914776) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437512784544503578646) (lf 1053944574500143162) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 118756383162376) (lf 6241869909) (lf 6241869909)) (node (lf 3506491) (lf 118760007991358) (lf 3506491) (lf 3506491))) (node (node (lf 18143888187405) (lf 1026906483658850332) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 918844283200045128) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 7305586274501646270484) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391851)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 2080595991) (lf 1026906483659030556) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 1026932871938097228) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 828753600833699860) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 80999653353768227677749252) (lf 954857684640038923) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 94569074278532) (lf 15704342568) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 891789700288266252) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 7674737332057157451802) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 1106040) (lf 5570224147) (lf 5570224147)) (node (lf 1450159) (lf 900819985864589366) (lf 1450159) (lf 1450159)) (node (lf 46734814781461) (lf 8191075019440519381000) (lf 46734814781461) (lf 46734814781461)) (node (lf 3490073) (lf 909828290939273254) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349911) (lf 819740897712603164) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651826838) (lf 116560715481146) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376005665) (lf 5682263784414951669772) (lf 6376005665) (lf 6376005665)) (node (lf 3227975) (lf 127557308973136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 9060024331) (lf 1597603) (lf 1597603)) (node (lf 8191210140627843104918) (lf 819749693805658152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453641) (lf 116556286312532) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772442827) (lf 8781541973183208931348) (lf 15772442827) (lf 15772442827))) (node (node (lf 918828892453707908) (lf 981886979388424203) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 127005875298467) (lf 8633913990591875072044) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 6493884492663606050824) (lf 7449747535) (lf 7449747535)) (node (lf 1007707) (lf 792721499911225376) (lf 1007707) (lf 1007707))) (node (node (lf 5704491029) (lf 83567179005976) (lf 5704491029) (lf 5704491029)) (node (lf 11215841098488869093392) (lf 8633995060882726027318) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248672326) (lf 972868788104249352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162407) (lf 127557845696550) (lf 3162407) (lf 3162407))) (node (node (lf 7969714099905612644488) (lf 8043555121041219354652) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 918844280247222336) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 828747003226963980) (lf 15369789635) (lf 15369789635)) (node (lf 3293521) (lf 999907975236206660) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000375941) (lf 10201653272) (lf 10000375941) (lf 10000375941)) (node (lf 88521290514584) (lf 102262634922024) (lf 88521290514584) (lf 88521290514584)) (node (lf 1044949476249747592) (lf 14630469718) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943823) (lf 101165136642070) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433759) (lf 1053952273028038728) (lf 1433759) (lf 1433759)) (node (lf 15772000419) (lf 8043699245025388494892) (lf 15772000419) (lf 15772000419)) (node (lf 16040845519) (lf 7305577260705321746440) (lf 16040845519) (lf 16040845519)) (node (lf 3514795) (lf 7674737335355692335136) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 8412553050711841521688) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 119858981978166) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 118759604944904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326257) (lf 7674737344151785357360) (lf 3326257) (lf 3326257))) (node (node (lf 120407194820755) (lf 100066027552796) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356162593) (lf 8053768256) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134568224772871192612) (lf 936849886958714892) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375457) (lf 1044957172628963398) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926082057) (lf 100059182333963) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466531) (lf 1026932871938015272) (lf 1466531) (lf 1466531)) (node (lf 129206509461699) (lf 1035953266674679908) (lf 129206509461699) (lf 129206509461699)) (node (lf 1007735) (lf 828750302701420570) (lf 1007735) (lf 1007735))) (node (node (lf 10805715085) (lf 704523) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510409228) (lf 981879284820557868) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 941365585509941392) (lf 828747002958528520) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211535) (lf 936849888569327652) (lf 3211535) (lf 3211535))) (node (node (lf 6715326495144419672198) (lf 954846689658306584) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 8043681238323460374586) (lf 105015777091735) (lf 105015777091735)) (node (lf 761933) (lf 972886380290555912) (lf 761933) (lf 761933)) (node (lf 3309887) (lf 111063023042628) (lf 3309887) (lf 3309887))) (node (node (lf 10478164980977407000588) (lf 10469507100) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734143692867) (lf 954873080219074632) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608643271) (lf 7305604288900155785236) (lf 128108608643271) (lf 128108608643271)) (lf 3162479)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 6375596055) (lf 8412697168098940895260) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 8634058123372137234508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257893) (lf 891813891221798932) (lf 15638257893) (lf 15638257893))) (node (node (lf 86321394720901) (lf 11543085063) (lf 86321394720901) (lf 86321394720901)) (node (lf 1026915284114751620) (lf 7379517379178834346028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 936830094608564244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147479) (lf 999917874867585050) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 6715317487938654404632) (lf 14161191059) (lf 14161191059)) (node (lf 1433767) (lf 1026920777310011446) (lf 1433767) (lf 1433767)) (node (lf 1531274456545656852) (lf 7305649318299359805448) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3277083) (lf 127555698212902) (lf 3277083) (lf 3277083))) (node (node (lf 119309428007063) (lf 954848888546983964) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416630936) (lf 12482953274) (lf 12416630936) (lf 12416630936)) (node (lf 193520355377184) (lf 6493920523659648335884) (lf 193520355377184) (lf 193520355377184)) (node (lf 3457353) (lf 130856380727406) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 116557292929035) (lf 1409359877) (lf 1409359877)) (node (lf 35736342732825) (lf 94566053412904) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311039013063) (lf 119860995244116) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315742765) (lf 6125012669280108625942) (lf 7315742765) (lf 7315742765))) (node (node (lf 647179) (lf 12482723851) (lf 647179) (lf 647179)) (node (lf 1035927981061849222) (lf 954857684640202796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 7674476113383164837896) (lf 6375989319) (lf 6375989319)) (node (lf 893021) (lf 891813892027105312) (lf 893021) (lf 893021))) (node (node (lf 117108257235091) (lf 6862963498122637312024) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686289) (lf 8043735279319965663286) (lf 11879686289) (lf 11879686289)) (node (lf 14564360392) (lf 828759097586614280) (lf 14564360392) (lf 14564360392)) (node (lf 3309863) (lf 101166881472560) (lf 3309863) (lf 3309863))) (node (node (lf 7969822190145161560200) (lf 94568469331996) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356211759) (lf 13422362688) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 7674539165976971395084) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 999913472794427460) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 900805696441352220) (lf 1105927) (lf 1105927)) (node (lf 1335331) (lf 5771886632) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 15301640278) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411994799) (lf 127555698081814) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 981896874993221643) (lf 1187857) (lf 1187857)) (node (lf 15772115119) (lf 112161729380396) (lf 15772115119) (lf 15772115119)) (node (lf 5436465225) (lf 1044916486537379848) (lf 5436465225) (lf 5436465225)) (node (lf 3211529) (lf 972891879459389472) (lf 3211529) (lf 3211529))) (node (node (lf 47830836387863) (lf 954846689523925016) (lf 47830836387863) (lf 47830836387863)) (node (lf 20669939748) (lf 1053942376416755766) (lf 20669939748) (lf 20669939748)) (node (lf 122610245001371) (lf 855758700554993672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 972891880533131312) (lf 3473717) (lf 3473717))) (node (node (lf 981871590655615122) (lf 8043618171436002656284) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1597507) (lf 1035953265466703936) (lf 1597507) (lf 1597507)) (node (lf 127558718603428) (lf 118756651597836) (lf 127558718603428) (lf 127558718603428)) (node (lf 3514795) (lf 999917878491463760) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869319544422404) (lf 116553870016523) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3020202019) (lf 1053958868151468072) (lf 3020202019) (lf 3020202019)) (node (lf 1053955576194228418) (lf 15301804132) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1007715) (lf 7674566195271317061658) (lf 1007715) (lf 1007715))) (node (node (lf 11879456905) (lf 14630838362) (lf 11879456905) (lf 11879456905)) (node (lf 11879686309) (lf 125355869110316) (lf 11879686309) (lf 11879686309)) (node (lf 6107619411) (lf 972862191034384392) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 1044943976207532068) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 116558433779736) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 109963645616186) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241755165) (lf 972888579313844232) (lf 6241755165) (lf 6241755165)) (node (lf 3408193) (lf 15570763844) (lf 3408193) (lf 3408193))) (node (node (lf 86322065875085) (lf 109961632350236) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 8634058121173113978952) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 6493974571253223391252) (lf 131407277777063) (lf 131407277777063)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 12819112095) (lf 8634103132980131954716) (lf 12819112095) (lf 12819112095)) (node (lf 927851487757353094) (lf 1026932873280389196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108541542600) (lf 127555698065428) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552868493) (lf 100064618348598) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628003282983) (lf 8412535047308448284716) (lf 56628003282983) (lf 56628003282983)) (node (lf 114362968260748) (lf 101166210834470) (lf 114362968260748) (lf 114362968260748)) (node (lf 7986667575) (lf 828752502127362080) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 7822122132363240767512) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 8633977046484216512566) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 1044925282630533128) (lf 118761551708308) (lf 118761551708308)) (node (lf 3440925) (lf 936839987327434790) (lf 3440925) (lf 3440925))) (node (node (lf 101715094446217) (lf 85769960357916) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 8486529196882861523002) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 7305577262904345001996) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 891817184522174526) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 702645113813434392) (lf 2483134469) (lf 2483134469)) (node (lf 2214797329) (lf 918834384642424872) (lf 2214797329) (lf 2214797329)) (node (lf 119310502125705) (lf 8634112170965712289876) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 828750302432985110) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 125353386082368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 22542605918217) (lf 1035922479140831276) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 5534689829625983565832) (lf 14027448519) (lf 14027448519)) (node (lf 3195139) (lf 999900283084193824) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235077) (lf 8486276976612030644248) (lf 117108257235077) (lf 117108257235077)) (node (lf 483379) (lf 116560447045686) (lf 483379) (lf 483379)) (node (lf 119311240331416) (lf 7453277314084833198088) (lf 119311240331416) (lf 119311240331416)) (node (lf 3391789) (lf 118759605272624) (lf 3391789) (lf 3391789))) (node (node (lf 85232590831888008332066826) (lf 7527091322972686172188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309487) (lf 112158239719488) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 7305631306099873546252) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 130856380121156) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 1026906486007955484) (lf 581639) (lf 581639)) (node (lf 6644097059) (lf 8053588008) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385788735498) (lf 983126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927409) (lf 118757322686486) (lf 16040927409) (lf 16040927409))) (node (node (lf 5435957261) (lf 1026937272333533268) (lf 5435957261) (lf 5435957261)) (node (lf 128655344124076) (lf 8634031084182186917932) (lf 128655344124076) (lf 128655344124076)) (node (lf 12396576851988690042896) (lf 675614715459846152) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326217) (lf 7305658340891777351716) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 1053925882802470936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 918836583665762362) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 972881982243979272) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408183) (lf 104465953226814) (lf 3408183) (lf 3408183))) (node (node (lf 1286173) (lf 900805692213428252) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 128650914381888) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 127557845483532) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457381) (lf 1071978771601277022) (lf 3457381) (lf 3457381)))) (node (node (node (lf 900799099506311300) (lf 9060679720) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2751766533) (lf 1053962166686400552) (lf 2751766533) (lf 2751766533)) (node (lf 1679437) (lf 720650715424620552) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 8191102050933888303130) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 15301640203) (lf 14027202705) (lf 14027202705)) (node (lf 96768634421388) (lf 11543707692) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698586323) (lf 6493974564656153624584) (lf 14698586323) (lf 14698586323)) (node (lf 3277077) (lf 1044957170347261988) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768329) (lf 981868289704280088) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 8412634134196832010298) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054863) (lf 8191291192222633558024) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 118760544862278) (lf 3547567) (lf 3547567))) (node (node (lf 87971467575436) (lf 8633995046589074866204) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042021381) (lf 126457259802696) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526567) (lf 7305631310497920057364) (lf 131407143526567) (lf 131407143526567)) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 8486457122796149047324) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 8634031101774372962380) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805189808295) (lf 6125057704176870785044) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 94567060209708) (lf 614411) (lf 614411)) (node (lf 88255274378863047984037892) (lf 126451891093544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 720652914447876108) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 855785094605422618) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 15704580202) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 8412553067204515938358) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 7453205256490795139080) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293463) (lf 855785095410728998) (lf 3293463) (lf 3293463))) (node (node (lf 84122774184073) (lf 128653061865496) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 8043735281518988918842) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177917086) (lf 1044957168468213768) (lf 122610177917086) (lf 122610177917086)) (node (lf 3342661) (lf 118760813297738) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 12819095703) (lf 1053928082765594652) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 13691191372) (lf 1646665) (lf 1646665)) (node (lf 13355992207901063921738) (lf 7674737328758622568468) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 774704907479523460) (lf 12214919222) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 88859811084653856798556166) (lf 7527109346167288709164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 5460866824533992112136) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 7305658338692754096160) (lf 25233924214) (lf 25233924214))) (node (node (lf 1946361877) (lf 702645112806801432) (lf 1946361877) (lf 1946361877)) (node (lf 35737416605713) (lf 8043699250522946633782) (lf 35737416605713) (lf 35737416605713)) (node (lf 47834326425623) (lf 7305658325498614562824) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244321) (lf 972888581327110182) (lf 3244321) (lf 3244321))) (node (node (lf 119309428072601) (lf 7379472334386467536924) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819325083) (lf 1053944575440011322) (lf 12819325083) (lf 12819325083)) (node (lf 106993846205060452603936802) (lf 1044916486805815308) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178833) (lf 972886383914434622) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 83571944112152) (lf 9463472261) (lf 9463472261)) (node (lf 88521223381137) (lf 954865381221548072) (lf 88521223381137) (lf 88521223381137)) (node (lf 128107668906121) (lf 14228062292) (lf 128107668906121) (lf 128107668906121)) (node (lf 1648378493358686254) (lf 1044923084546768918) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1302663) (lf 109960223178824) (lf 1302663) (lf 1302663)) (node (lf 12550791341) (lf 109962706092076) (lf 12550791341) (lf 12550791341)) (node (lf 16040714443) (lf 6493920521460625080328) (lf 16040714443) (lf 16040714443)) (node (lf 3326211) (lf 118757993775136) (lf 3326211) (lf 3326211))) (node (node (lf 954846693886673028) (lf 7527091320773662916632) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550856883) (lf 8412697182392592056374) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 101164197117960) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 118759067516976) (lf 3211569) (lf 3211569))) (node (node (lf 120407060603027) (lf 8486322014807327686684) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844126878) (lf 1053958868151468096) (lf 105015844126878) (lf 105015844126878)) (node (lf 1603340847750594628) (lf 101164465553420) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3440987) (lf 1044949476047454278) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 10469212167) (lf 1122313) (lf 1122313)) (node (lf 1368227) (lf 954875276826345512) (lf 1368227) (lf 1368227)) (node (lf 129206375243971) (lf 1053962167626055770) (lf 129206375243971) (lf 129206375243971)) (node (lf 15638077617) (lf 999917874599149590) (lf 15638077617) (lf 15638077617))) (node (node (lf 5436088337) (lf 14228185172) (lf 5436088337) (lf 5436088337)) (node (lf 59926672416805) (lf 11543429164) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724066449) (lf 1044917586049024008) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293453) (lf 972874287541518372) (lf 3293453) (lf 3293453))) (node (node (lf 100615582834835) (lf 7822338305145354944536) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 12482773050) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869901) (lf 999873890375729160) (lf 6241869901) (lf 6241869901)) (node (lf 3522875) (lf 999903583229689918) (lf 3522875) (lf 3522875))) (node (node (lf 51129505521677) (lf 1035913683047809052) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161633475) (lf 112163608428616) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 972859992816402452) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 4228112411) (lf 1053928081825906716) (lf 4228112411) (lf 4228112411)) (node (lf 56630687948871) (lf 1053954470104973388) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 7305658332095684329492) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000833945388945089052676) (lf 981879282806915083) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125355869642914) (lf 983080) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162573) (lf 118756652048396) (lf 59928820162573) (lf 59928820162573)) (node (lf 135255098540210) (lf 8191246166121964421146) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659219) (lf 983051) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 918834384642506806) (lf 11879702695) (lf 11879702695)) (node (lf 1531274456545771588) (lf 1044923083607244808) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3162395) (lf 936849888703545382) (lf 3162395) (lf 3162395))) (node (node (lf 119307817394327) (lf 837755296490520604) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653868811560468630) (lf 1026922976333447226) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241787937) (lf 5903624713299868942348) (lf 6241787937) (lf 6241787937)) (node (lf 3260743) (lf 1071971072872398928) (lf 3260743) (lf 3260743)))) (node (node (node (lf 873787397950718084) (lf 102263641554955) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1318945) (lf 837764092583575592) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 14227783764) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857656139978) (lf 972891878654083092) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 253969) (lf 1026922976333217803) (lf 253969) (lf 253969)) (node (lf 127005875364007) (lf 102266124582956) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 828739306377019400) (lf 5302214727) (lf 5302214727)) (node (lf 1007675) (lf 7305703374689027883040) (lf 1007675) (lf 1007675))) (node (node (lf 5704425477) (lf 1026904284635398168) (lf 5704425477) (lf 5704425477)) (node (lf 11215908654132681342992) (lf 918834387595395126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 8191102041038283653128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211559) (lf 1071975469710950438) (lf 3211559) (lf 3211559))) (node (node (lf 7969822190145161576596) (lf 8412490002516081475612) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356244535) (lf 954873077803057216) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 693631312992616460) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 127556636950596) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 774704900767711243) (lf 11074117765) (lf 11074117765)) (node (lf 88521290514576) (lf 12482723880) (lf 88521290514576) (lf 88521290514576)) (node (lf 1044953874766045320) (lf 1035953265466703958) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040943791) (lf 891813891356016662) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695903) (lf 109960223457352) (lf 1695903) (lf 1695903)) (node (lf 15772115117) (lf 8412634126500250615852) (lf 15772115117) (lf 15772115117)) (node (lf 8781650092566125297862) (lf 7674512142180183867400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3547567) (lf 972886381901168672) (lf 3547567) (lf 3547567))) (node (node (lf 30238247673875) (lf 8633913979596758794264) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550824083) (lf 8634103147273783115830) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 999900281473581064) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375413) (lf 972886382974910512) (lf 3375413) (lf 3375413))) (node (node (lf 120409073901723) (lf 7379535384781250838556) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028272) (lf 704576) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603340847750348836) (lf 118759604977676) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3408225) (lf 1071984267951456326) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79790579942186610048679940) (lf 109960223064104) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1859747) (lf 112158239719464) (lf 1859747) (lf 1859747)) (node (lf 129207314800843) (lf 126459138850916) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 720660607338283034) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1026940568519524363) (lf 11879456909) (lf 11879456909)) (node (lf 1351139265060642852) (lf 119858310889516) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 1728595) (lf 7305604282303086018568) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 118759605174308) (lf 3244303) (lf 3244303))) (node (node (lf 711652314142883974) (lf 8043735262827291246616) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 135802505339063) (lf 8486403096093294919738) (lf 135802505339063) (lf 135802505339063)) (node (lf 761885) (lf 8191246156226359771144) (lf 761885) (lf 761885)) (node (lf 3326271) (lf 114361557975108) (lf 3326271) (lf 3326271))) (node (node (lf 10478164982626875768844) (lf 7527172387765978988572) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 46734412128323) (lf 116561655005256) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608643239) (lf 7674539170375017906196) (lf 128108608643239) (lf 128108608643239)) (lf 3211631)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 6375858207) (lf 8634058096983858167836) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 981896877006602316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659657) (lf 936849887495585812) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112709673787525) (lf 11543085067) (lf 112709673787525) (lf 112709673787525)) (node (lf 125355869642884) (lf 7527091331768779194412) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114897932) (lf 999880489391865876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121147447) (lf 8781650062872800903194) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 6862891440528599253016) (lf 10403111059) (lf 10403111059)) (node (lf 1564847) (lf 1053942375476887606) (lf 1564847) (lf 1564847)) (node (lf 119311307530389) (lf 7453223270889304653832) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326235) (lf 1071957877524906022) (lf 3326235) (lf 3326235))) (node (node (lf 88520954912905) (lf 981870486713860124) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416630936) (lf 8634058113476532584506) (lf 12416630936) (lf 12416630936)) (node (lf 193520221159456) (lf 828743704692031500) (lf 193520221159456) (lf 193520221159456)) (node (lf 3490121) (lf 127558248497246) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483101701) (lf 9060401163) (lf 2483101701) (lf 2483101701)) (node (lf 2214830105) (lf 11543085096) (lf 2214830105) (lf 2214830105)) (node (lf 128107132035271) (lf 8486529211176512684116) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693645) (lf 7305604289999667413014) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 109960223064128) (lf 385055) (lf 385055)) (node (lf 1035927981531652230) (lf 94563771875372) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 972854494452875272) (lf 7449731143) (lf 7449731143)) (node (lf 208915397443676) (lf 909828290536620064) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 117108525670547) (lf 774702703086764056) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318457409680) (lf 8412670160794827784246) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564360344) (lf 7010555456314998652936) (lf 14564360344) (lf 14564360344)) (node (lf 3375401) (lf 891813893100847152) (lf 3375401) (lf 3375401))) (node (node (lf 1269787) (lf 6863008536317934354460) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 954875276826345536) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442819) (lf 8781343810401557757964) (lf 15772442819) (lf 15772442819)) (node (lf 3424597) (lf 127557308121156) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 954848891969896476) (lf 73735) (lf 73735)) (node (lf 2617548835) (lf 119852807749672) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 15435874390) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1076488969238724782) (lf 8191210135125922136086) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 1026932871938015243) (lf 1140957193) (lf 1140957193)) (node (lf 15772115107) (lf 954857684774584364) (lf 15772115107) (lf 15772115107)) (node (lf 5436448841) (lf 8781316786604770230280) (lf 5436448841) (lf 5436448841)) (node (lf 3227913) (lf 999917875270238240) (lf 3227913) (lf 3227913))) (node (node (lf 47832447000599) (lf 83568655597592) (lf 47832447000599) (lf 47832447000599)) (node (lf 20669939732) (lf 128655075131446) (lf 20669939732) (lf 20669939732)) (node (lf 120410684874907) (lf 7305766411889671651336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 999917876343980080) (lf 3506485) (lf 3506485))) (node (node (lf 981886983952629915) (lf 8412553052910864777244) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4765294659) (lf 1053967664244621376) (lf 4765294659) (lf 4765294659)) (node (lf 15369781412) (lf 7674737324360576057356) (lf 15369781412) (lf 15369781412)) (node (lf 3342691) (lf 127557846040656) (lf 3342691) (lf 3342691)))) (node (node (node (lf 79791760605869320014209030) (lf 9060401192) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6778298403) (lf 14227767336) (lf 6778298403) (lf 6778298403)) (node (lf 1053962173398221003) (lf 128658296356966) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1007699) (lf 828753601236353050) (lf 1007699) (lf 1007699))) (node (node (lf 14026940553) (lf 1053967666190827620) (lf 14026940553) (lf 14026940553)) (node (lf 11879686285) (lf 126455380754476) (lf 11879686285) (lf 11879686285)) (node (lf 5839151171) (lf 8781343808202534502408) (lf 5839151171) (lf 5839151171)) (node (lf 3178773) (lf 972891879727824932) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 1026904284635775000) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 7822338323837052616762) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 1044946173351772168) (lf 1826911) (lf 1826911)) (node (lf 3440961) (lf 130854232637508) (lf 3440961) (lf 3440961))) (node (node (lf 88521223348365) (lf 7822338307344378200092) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505183301) (lf 119860189937736) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 828750302298767380) (lf 135805324288199) (lf 135805324288199)) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 14966595743) (lf 1026906485001322524) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 125358016593996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 891794094777991188) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 918834384642424839) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628540153895) (lf 8486322023603420708908) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362968260748) (lf 114361558327376) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577781943) (lf 7305649331493499338784) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 702645110525100056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 900819989085880374) (lf 16040583343) (lf 16040583343)) (node (lf 14295908500) (lf 6494001586253917896712) (lf 14295908500) (lf 14295908500)) (node (lf 3490077) (lf 118758396428326) (lf 3490077) (lf 3490077))) (node (node (lf 119307280490633) (lf 10469310492) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414197357364863026) (lf 8634103149472806371386) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 7181492323) (lf 7453151215494289850380) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 936853181466968126) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 83571943735320) (lf 4630618117) (lf 4630618117)) (node (lf 4362346521) (lf 954863182198259752) (lf 4362346521) (lf 4362346521)) (node (lf 128106595147913) (lf 1035944470581657684) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076833871) (lf 7305631311597431685142) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187975) (lf 128651921014848) (lf 1187975) (lf 1187975)) (node (lf 26940786663433) (lf 1053936877918748716) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 5682263782215928414216) (lf 14966989007) (lf 14966989007)) (node (lf 3227907) (lf 127555698163744) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 8633850929201975492632) (lf 117108525670533) (lf 117108525670533)) (node (lf 417827) (lf 981884780365398070) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 7674638242969750470664) (lf 1794139) (lf 1794139)) (node (lf 3440941) (lf 999900284157935664) (lf 3440941) (lf 3440941))) (node (node (lf 85232590957989897410068490) (lf 7822239228152575868956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 13690830912) (lf 105015911309471) (lf 105015911309471)) (node (lf 59930162520133) (lf 7674566187574735667212) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359063) (lf 1044946177512521798) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 1026906483658555403) (lf 1122439) (lf 1122439)) (node (lf 11208532131) (lf 524328) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 8634103167064992415834) (lf 113813212455107) (lf 113813212455107)) (node (lf 1958097) (lf 127553415708694) (lf 1958097) (lf 1958097))) (node (node (lf 2214731785) (lf 1026937269984591883) (lf 2214731785) (lf 2214731785)) (node (lf 128655344107682) (lf 116559775957036) (lf 128655344107682) (lf 128655344107682)) (node (lf 114912858317001) (lf 7305586267904576503816) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178765) (lf 972868789983297572) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546404981246148614) (lf 83570937298968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 954865381221597242) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410617757850) (lf 8191210127429340741640) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522871) (lf 891817192172601406) (lf 3522871) (lf 3522871))) (node (node (lf 18143888236565) (lf 918820090991345692) (lf 18143888236565) (lf 18143888236565)) (node (lf 97322144410151951708749891) (lf 15704342592) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 65428391780423) (lf 1071975467966119948) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408231) (lf 130857454731374) (lf 3408231) (lf 3408231)))) (node (node (node (lf 900803497552822404) (lf 1105960) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6778331173) (lf 119854821228584) (lf 6778331173) (lf 6778331173)) (node (lf 44535388921925) (lf 101164197568520) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 828759098794573850) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 126452897874022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 837769590544482358) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 828750301493461000) (lf 14295916739) (lf 14295916739)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391))) (node (node (lf 18143619751945) (lf 119856968712216) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322663) (lf 8486421110491804434490) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054815) (lf 1044949471886704648) (lf 6376054815) (lf 6376054815)) (node (lf 3457347) (lf 999907981276201030) (lf 3457347) (lf 3457347))) (node (node (lf 86321998758028) (lf 918820093944234012) (lf 86321998758028) (lf 86321998758028)) (node (lf 97926090784102505085681668) (lf 1053952272021405768) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 7674566191972782178324) (lf 127008828350631) (lf 127008828350631)) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 8634031075386093895708) (lf 4228128799) (lf 4228128799)) (node (lf 56630151028807) (lf 954875279242330188) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394310) (lf 6493992585651732906004) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155085) (lf 918828887084204043) (lf 1155085) (lf 1155085)) (node (lf 125905692565667) (lf 15435874344) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132727140421) (lf 101164466003980) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859795) (lf 118759605092378) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 15704342539) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 837769594302578742) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 7674566185375712411656) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 101166210383910) (lf 3326231) (lf 3326231))) (node (node (lf 101715094462613) (lf 10201530392) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 8412670162993851039802) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966964382) (lf 1071984263790706696) (lf 14966964382) (lf 14966964382)) (node (lf 3162439) (lf 999910180299456586) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 83571943604235) (lf 1335443) (lf 1335443)) (node (lf 14966579351) (lf 128653330300956) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 1026937269984608340) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 972886381095862292) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 918820095555379332) (lf 918836583665713163) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 88859811120685952419553286) (lf 7822257251347178405932) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 5682227753418909384712) (lf 5436465223) (lf 5436465223)) (node (lf 3080313) (lf 8191102054232423186464) (lf 3080313) (lf 3080313))) (node (node (lf 5704458261) (lf 85772107743256) (lf 5704458261) (lf 5704458261)) (node (lf 35737416572945) (lf 8412634131997808754742) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641372183) (lf 7453232278088559411208) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178789) (lf 972891879862042662) (lf 3178789) (lf 3178789))) (node (node (lf 119309428007049) (lf 7527046286976412385308) (lf 119309428007049) (lf 119309428007049)) (node (lf 12550824091) (lf 128655343566906) (lf 12550824091) (lf 12550824091)) (node (lf 15504023779) (lf 8781316788803793485836) (lf 15504023779) (lf 15504023779)) (node (lf 3211601) (lf 972891881472655422) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 1035911486239457304) (lf 10000343173) (lf 10000343173)) (node (lf 725166411895472272) (lf 1026922976333217832) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1044953874766045382) (lf 1053962166686400598) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13503516619794991923246) (lf 828752501456273430) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 981894678989979720) (lf 1433735) (lf 1433735)) (node (lf 15772016813) (lf 7822338316140471222316) (lf 15772016813) (lf 15772016813)) (node (lf 14966972615) (lf 828743704423596040) (lf 14966972615) (lf 14966972615)) (node (lf 3416479) (lf 127554086797344) (lf 3416479) (lf 3416479))) (node (node (lf 954848892909928580) (lf 8412535036313332006936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388643) (lf 8634058111277509328950) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961290) (lf 891813890416492552) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244337) (lf 127555160539184) (lf 3244337) (lf 3244337))) (node (node (lf 120409073885339) (lf 8633895967397272535068) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015575691422) (lf 14227767360) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603340847750594596) (lf 891813890684928012) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3490139) (lf 999917877820375110) (lf 3490139) (lf 3490139)))) (node (node (node (lf 22541666164741) (lf 10470088732) (lf 22541666164741) (lf 22541666164741)) (node (lf 12013854883) (lf 112155958018088) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 128657491050586) (lf 129207314784459) (lf 129207314784459)) (node (lf 1712305) (lf 127557845565462) (lf 1712305) (lf 1712305))) (node (node (lf 5436219409) (lf 14227767307) (lf 5436219409) (lf 5436219409)) (node (lf 59926672416781) (lf 8412697176895033917484) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432081) (lf 5903651732698609958920) (lf 14027432081) (lf 14027432081)) (node (lf 3326221) (lf 1044931881579446308) (lf 3326221) (lf 3326221))) (node (node (lf 100615985504407) (lf 918817892639277080) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 7527172404258653405242) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 127552476184584) (lf 6241869853) (lf 6241869853)) (node (lf 3244351) (lf 127556101013566) (lf 3244351) (lf 3244351))) (node (node (lf 10478164982626875818004) (lf 1053928081825726492) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235375299) (lf 8043735289215570313288) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 828747003763834900) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 6375596059) (lf 85769960734748) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 13690912844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 8781397857995132813332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017446539126980612) (lf 1053936877918584839) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1026915284114751620) (lf 6863008545114027376684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458639373) (lf 1071933685383413772) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023543) (lf 8781541976481743814682) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 702645107438092312) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 954863182198341686) (lf 12819243183) (lf 12819243183)) (node (lf 1531274456545771540) (lf 6493992579054663139336) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3195163) (lf 118759605190694) (lf 3195163) (lf 3195163))) (node (node (lf 101715094462601) (lf 85766202261532) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416630936) (lf 1053944574500323386) (lf 12416630936) (lf 12416630936)) (node (lf 193520355475536) (lf 6051198665889813790732) (lf 193520355475536) (lf 193520355475536)) (node (lf 3293511) (lf 122060287705182) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 9060220939) (lf 1089541) (lf 1089541)) (node (lf 2214846493) (lf 94562295316520) (lf 2214846493) (lf 2214846493)) (node (lf 1477224663142154308) (lf 8412697198885266473044) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7315742821) (lf 999917874464931860) (lf 7315742821) (lf 7315742821))) (node (node (lf 647185) (lf 1053944574500093963) (lf 647185) (lf 647185)) (node (lf 819750800901554310) (lf 900814488306450476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 630578719186059272) (lf 6375989323) (lf 6375989323)) (node (lf 1007725) (lf 855785095008075808) (lf 1007725) (lf 1007725))) (node (node (lf 83418980732527781374738436) (lf 10200875032) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215908654132681310224) (lf 112162400469046) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104419007622332438) (lf 1044926382142177288) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227943) (lf 1044957170481479718) (lf 3227943) (lf 3227943))) (node (node (lf 7969822186296669536392) (lf 8633850931400998748188) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244527) (lf 981894675969933376) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772475619) (lf 7305604284502109274124) (lf 15772475619) (lf 15772475619)) (node (lf 3277139) (lf 118760812396612) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074183301) (lf 819740903148535836) (lf 11074183301) (lf 11074183301)) (node (lf 88521290481808) (lf 112155286831144) (lf 88521290481808) (lf 88521290481808)) (node (lf 1663051) (lf 1053967664244621398) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 118759605059606) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 13422362631) (lf 1695919) (lf 1695919)) (node (lf 12550791331) (lf 8633995055385167888428) (lf 12550791331) (lf 12550791331)) (node (lf 1712209) (lf 972858892499451912) (lf 1712209) (lf 1712209)) (node (lf 3383707) (lf 8191246169420499304480) (lf 3383707) (lf 3383707))) (node (node (lf 47830433718291) (lf 102264782405656) (lf 47830433718291) (lf 47830433718291)) (node (lf 837769598262853778) (lf 125356540198966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825607806998102042) (lf 127555697967112) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3391797) (lf 1044943977012838448) (lf 3391797) (lf 3391797))) (node (node (lf 120409073868947) (lf 7527109337371195686940) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028256) (lf 1026940568519524416) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425509) (lf 127555697999884) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440993) (lf 999917878088810570) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 112155286634507) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 13690830888) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 1053967665184194660) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 7305631313796454940698) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1053962166686400523) (lf 14026940557) (lf 14026940557)) (node (lf 1351139264859242508) (lf 8634103141776224976940) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5839167571) (lf 7453178234893030866952) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 999900283352629284) (lf 3260687) (lf 3260687))) (node (node (lf 819738705199775878) (lf 8486457120597125791768) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107859607) (lf 8633977048683239768122) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 1044943974328483848) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 14497022020) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 8633977032190565351452) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505150531) (lf 1053952271081717832) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726957799) (lf 6051252713483388846100) (lf 135805726957799) (lf 135805726957799)) (lf 3244399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 981870488727535644) (lf 10805829787) (lf 10805829787)) (node (lf 127007083520195) (lf 119860458373196) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257865) (lf 118759605043220) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293082253) (lf 837769590141796359) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 7822239236948668891180) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 101165137092630) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798679) (lf 6125057710773940551712) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 702645109048705048) (lf 12013723795) (lf 12013723795)) (node (lf 1958063) (lf 100063611715638) (lf 1958063) (lf 1958063)) (node (lf 14497259730) (lf 7674584199774221926408) (lf 14497259730) (lf 14497259730)) (node (lf 3375389) (lf 8191210143922015158310) (lf 3375389) (lf 3375389))) (node (node (lf 101715631349909) (lf 1026906483658653724) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416630936) (lf 981886981401952314) (lf 12416630936) (lf 12416630936)) (node (lf 1859683) (lf 7010429357724455305228) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 1071978769453793374) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 126452897726475) (lf 4630585349) (lf 4630585349)) (node (lf 2214830097) (lf 837769590141796392) (lf 2214830097) (lf 2214830097)) (node (lf 114912455614601) (lf 8634103163766457532500) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693613) (lf 7453178242589612261398) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 116557292929088) (lf 647199) (lf 647199)) (node (lf 8486322024707295297670) (lf 981879282807078956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 1044912088490803208) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 936849888300892192) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657349) (lf 7822194189957278826520) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 8486457137089800208438) (lf 1466419) (lf 1466419)) (node (lf 119311240331416) (lf 792708305771692040) (lf 119311240331416) (lf 119311240331416)) (node (lf 3457321) (lf 909828291610361904) (lf 3457321) (lf 3457321))) (node (node (lf 50031738724379) (lf 819740898383806492) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 112155958018112) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442787) (lf 828750301761896460) (lf 15772442787) (lf 15772442787)) (node (lf 3473749) (lf 122060286967876) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 954848888546885643) (lf 188423) (lf 188423)) (node (lf 3422855203) (lf 125351036977192) (lf 3422855203) (lf 3422855203)) (node (lf 99740291179273090748661770) (lf 128650914381910) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958121) (lf 891795194289618966) (lf 1958121) (lf 1958121))) (node (node (lf 2214731789) (lf 13690830855) (lf 2214731789) (lf 2214731789)) (node (lf 102266259734690) (lf 8043735273822407524396) (lf 102266259734690) (lf 102266259734690)) (node (lf 5436448785) (lf 5903633718300100444168) (lf 5436448785) (lf 5436448785)) (node (lf 3260681) (lf 127557845647392) (lf 3260681) (lf 3260681))) (node (node (lf 47832447049751) (lf 1026904284635594776) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328146415636) (lf 12214796342) (lf 169328146415636) (lf 169328146415636)) (node (lf 122060489244874) (lf 7453340364479616499720) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522869) (lf 127557845778480) (lf 3522869) (lf 3522869))) (node (node (lf 981886983818403986) (lf 8633913981795782049820) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033730115) (lf 15301640256) (lf 5033730115) (lf 5033730115)) (node (lf 15571132580) (lf 1044943974596919308) (lf 15571132580) (lf 15571132580)) (node (lf 3391845) (lf 1071975472529522768) (lf 3391845) (lf 3391845)))) (node (node (node (lf 684626317392527492) (lf 119855827861544) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3020234789) (lf 8053768232) (lf 3020234789) (lf 3020234789)) (node (lf 1053962173263995074) (lf 15436021862) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1007667) (lf 747682205102555162) (lf 1007667) (lf 1007667))) (node (node (lf 11879587985) (lf 15301640199) (lf 11879587985) (lf 11879587985)) (node (lf 11611185293) (lf 1053936878858616876) (lf 11611185293) (lf 11611185293)) (node (lf 5839151123) (lf 6051252706886319079432) (lf 5839151123) (lf 5839151123)) (node (lf 3195157) (lf 999917875538673700) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 10201251864) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 918836584336949306) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087639) (lf 8781559980984648679432) (lf 6376087639) (lf 6376087639)) (node (lf 3506497) (lf 909835988728627270) (lf 3506497) (lf 3506497))) (node (node (lf 720662262378037388) (lf 8043699236229295472668) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 8634103157169387765832) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 7010483405318030360596) (lf 135805324288167) (lf 135805324288167)) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 10671579287) (lf 125354795368476) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 126457528238156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030211084363) (lf 936830091722784788) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112710479093893) (lf 918834384642424843) (lf 112710479093893) (lf 112710479093893)) (node (lf 30239724199971) (lf 8633895976193365557292) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758972044) (lf 14497022075) (lf 13758972044) (lf 13758972044)) (node (lf 16577773750) (lf 6494001599448057430048) (lf 16577773750) (lf 16577773750))) (node (node (lf 1220629) (lf 8043483061248158040088) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (node (lf 14497259668) (lf 828753600028393480) (lf 14497259668) (lf 14497259668)) (node (lf 3522845) (lf 127554489450534) (lf 3522845) (lf 3522845))) (node (node (lf 119309428007061) (lf 6715389547731715719196) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104751532957909018) (lf 1026922977675739194) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913024067) (lf 7674512144379207122956) (lf 6913024067) (lf 6913024067)) (node (lf 3391821) (lf 118760007041086) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 83571943931928) (lf 2483200005) (lf 2483200005)) (node (lf 4362346513) (lf 1026920777309929512) (lf 4362346513) (lf 4362346513)) (node (lf 128107668971721) (lf 126458065109076) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076833839) (lf 7674566193072293806102) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302673) (lf 1105984) (lf 1302673) (lf 1302673)) (node (lf 26940786647049) (lf 11543248940) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040730831) (lf 5903624711100845686792) (lf 16040730831) (lf 16040730831)) (node (lf 3260675) (lf 7305766425083811184672) (lf 3260675) (lf 3260675))) (node (node (lf 702645114753925252) (lf 94568200896536) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 417811) (lf 1026920777310191670) (lf 417811) (lf 417811)) (node (lf 51133398278219) (lf 972874285662470152) (lf 51133398278219) (lf 51133398278219)) (node (lf 3457325) (lf 127555698294832) (lf 3457325) (lf 3457325))) (node (node (lf 102815008792731) (lf 819740899860201500) (lf 102815008792731) (lf 102815008792731)) (node (lf 860289795624386718) (lf 116554004594752) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 59930162520101) (lf 828753600296828940) (lf 59930162520101) (lf 59930162520101)) (node (lf 3408215) (lf 8781560015069509140550) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 1035913685262712860) (lf 1237127) (lf 1237127)) (node (lf 1351843) (lf 954873077803057192) (lf 1351843) (lf 1351843)) (node (lf 120410416455883) (lf 1026940569861783642) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958065) (lf 7674737329858134196246) (lf 1958065) (lf 1958065))) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 3288473609) (lf 3288473609)) (node (lf 128655344124066) (lf 981879282807259180) (lf 128655344124066) (lf 128655344124066)) (node (lf 14027448525) (lf 7674521149379438624776) (lf 14027448525) (lf 14027448525)) (node (lf 3195149) (lf 1044926384021225508) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279848181766) (lf 10201071640) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 102260353269818) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 909801896486141960) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359035) (lf 909831590682116158) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236557) (lf 954848888547180572) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 983104) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 5903633724897170210836) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 1071984269562069086) (lf 3457383) (lf 3457383)))) (node (node (node (lf 900803498022609030) (lf 819749693805658123) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3020201989) (lf 14630469672) (lf 3020201989) (lf 3020201989)) (node (lf 59928820162635) (lf 936823497538797576) (lf 59928820162635) (lf 59928820162635)) (node (lf 13651140118577370775602) (lf 7305703371390492999706) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1204243) (lf 15436144742) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 7527109351664846848054) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 7010483398720960593928) (lf 14295916691) (lf 14295916691)) (node (lf 3211543) (lf 7305703377987562766374) (lf 3211543) (lf 3211543))) (node (node (lf 1261025489527685128) (lf 8634103130781108699160) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 135802505322647) (lf 8633995063081749282874) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967062734) (lf 999917873659625480) (lf 14967062734) (lf 14967062734)) (node (lf 3178821) (lf 127556637884486) (lf 3178821) (lf 3178821))) (node (node (lf 87971467526284) (lf 112160655638556) (lf 87971467526284) (lf 87971467526284)) (node (lf 97926681079912863791333380) (lf 128656283091016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 972865490374623252) (lf 135805726941383) (lf 135805726941383)) (lf 3424627))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 116558702215196) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 116561923440716) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 6494001592850987663380) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42334217805837) (lf 954857684640038919) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565637) (lf 128650914381864) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162629) (lf 855760903269236748) (lf 59928820162629) (lf 59928820162629)) (node (lf 1859763) (lf 891797393312874522) (lf 1859763) (lf 1859763))) (node (node (lf 3422740499) (lf 983047) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 102266795671606) (lf 7449600047) (lf 7449600047)) (node (lf 51132995625029) (lf 972865489569316872) (lf 51132995625029) (lf 51132995625029)) (node (lf 3424537) (lf 891813892429758502) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507029) (lf 774704900767809564) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076626847213796245654) (lf 8634031091878768312378) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 5534689831825006821388) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211591) (lf 118761215950928) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 85770966892555) (lf 1597587) (lf 1597587)) (node (lf 14966841503) (lf 10469965852) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 1053958868151484500) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 1044943975133790228) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401540) (lf 954865381221548043) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 88859811120685952352403462) (lf 8412553061706957799468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 5903588682303826657288) (lf 6376005711) (lf 6376005711)) (node (lf 1007723) (lf 828759099197227040) (lf 1007723) (lf 1007723))) (node (node (lf 1946329093) (lf 819738698689347608) (lf 1946329093) (lf 1946329093)) (node (lf 91880723694654925561987088) (lf 8486421108292781178934) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 65426780905495) (lf 7674593206973476683784) (lf 65426780905495) (lf 65426780905495)) (node (lf 3309861) (lf 999917875672891430) (lf 3309861) (lf 3309861))) (node (node (lf 6789122479188201341064) (lf 7822194192156302082076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104466155454618) (lf 12483231802) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772459235) (lf 6125012663782550487052) (lf 15772459235) (lf 15772459235)) (node (lf 3244369) (lf 118760543928388) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 83571944390680) (lf 11074084997) (lf 11074084997)) (node (lf 725166411895472272) (lf 1053944574500093992) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 972891882211819656) (lf 119854821228630) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943847) (lf 828753600967917590) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695879) (lf 1026930675263766600) (lf 1695879) (lf 1695879)) (node (lf 12550774947) (lf 918828887755554860) (lf 12550774947) (lf 12550774947)) (node (lf 16040714439) (lf 666607516205088776) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 7453376406470775062560) (lf 3449251) (lf 3449251))) (node (node (lf 954848893111279748) (lf 7527109335172172431384) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12282388627) (lf 981884782378696758) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 936849886690279432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309873) (lf 7453376415266868084784) (lf 3309873) (lf 3309873))) (node (node (lf 102815008776339) (lf 819740902141902876) (lf 102815008776339) (lf 102815008776339)) (node (lf 860289795624386718) (lf 125351037157440) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603336999258325028) (lf 909828289194442764) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3318163) (lf 127557845958726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 10469212171) (lf 40134926016521) (lf 40134926016521)) (node (lf 15235080355) (lf 981896874993221672) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 14630715482) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857454665904) (lf 6125039693076896153626) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 9731940489) (lf 1106006) (lf 9731940489) (lf 9731940489)) (node (lf 59926403915789) (lf 8634058105779951190060) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399313) (lf 6125012661583527231496) (lf 14027399313) (lf 14027399313)) (node (lf 3162383) (lf 891813892295540772) (lf 3162383) (lf 3162383))) (node (node (lf 100615985488019) (lf 112160387203096) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 7822320309438543102010) (lf 105015777091751) (lf 105015777091751)) (node (lf 761941) (lf 7674737322161552801800) (lf 761941) (lf 761941)) (node (lf 3277119) (lf 108863999754308) (lf 3277119) (lf 3277119))) (node (node (lf 10478164982626875817996) (lf 85769960554524) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1017928978064261315) (lf 8634031099575349706824) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407277777123) (lf 693635711039127572) (lf 131407277777123) (lf 131407277777123)) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 4228112407) (lf 10469687324) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 8412697194487219961932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 7305703368091958116372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136196747268) (lf 1053936877918584843) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125355399856260) (lf 819749694476828716) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947140) (lf 720657312494387220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121147495) (lf 8781587012478017601562) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 6346382606463792283672) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 100061330014262) (lf 16040468655) (lf 16040468655)) (node (lf 12544200348022960848916) (lf 828752500516749320) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3244315) (lf 999900283486847014) (lf 3244315) (lf 3244315))) (node (node (lf 119307280507017) (lf 918820090991149084) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515702) (lf 102262635151418) (lf 1515702) (lf 1515702)) (node (lf 193520355475488) (lf 6124985642184786214924) (lf 193520355475488) (lf 193520355475488)) (node (lf 3342663) (lf 15571026104) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 112159246352395) (lf 872488965) (lf 872488965)) (node (lf 4362346527) (lf 981879282806915112) (lf 4362346527) (lf 4362346527)) (node (lf 1477220814650114056) (lf 8634058127770183745620) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7315742797) (lf 1044957169273520148) (lf 7315742797) (lf 7315742797))) (node (node (lf 253963) (lf 12483354682) (lf 253963) (lf 253963)) (node (lf 1035923583015338118) (lf 918828887084367916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 7453115184498247565320) (lf 7449731147) (lf 7449731147)) (node (lf 1007709) (lf 101165807730720) (lf 1007709) (lf 1007709))) (node (node (lf 86321931657363) (lf 6715389545532692463640) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 954863182332723254) (lf 11879702701) (lf 11879702701)) (node (lf 119311307448473) (lf 8781397851398063046664) (lf 119311307448473) (lf 119311307448473)) (node (lf 3260711) (lf 855785096081817648) (lf 3260711) (lf 3260711))) (node (node (lf 7969822190145161576584) (lf 774704905868115996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244511) (lf 109959216431168) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007363) (lf 7453178237092054122508) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 118761215098948) (lf 3375445) (lf 3375445)))) (node (node (node (lf 738671712145571973) (lf 837755296490422283) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 88521156264080) (lf 116553870213160) (lf 88521156264080) (lf 88521156264080)) (node (lf 58829979623499) (lf 125352379449430) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994831) (lf 999900282413105174) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 927837191354318982) (lf 13422878792) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15772016803) (lf 918828890037256236) (lf 15772016803) (lf 15772016803)) (node (lf 5436465229) (lf 8191020976244990836744) (lf 5436465229) (lf 5436465229)) (node (lf 3178761) (lf 1044943975939096608) (lf 3178761) (lf 3178761))) (node (node (lf 30238650343447) (lf 900803493190172696) (lf 30238650343447) (lf 30238650343447)) (node (lf 3422855189) (lf 126456051843126) (lf 3422855189) (lf 3422855189)) (node (lf 122610245066907) (lf 1071957875511640072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 972888581998198832) (lf 3424565) (lf 3424565))) (node (node (lf 837756402579759250) (lf 7822257242551085383708) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 175926222913568) (lf 14630469696) (lf 175926222913568) (lf 175926222913568)) (node (lf 15571132642) (lf 7305766414088694906892) (lf 15571132642) (lf 15571132642)) (node (lf 3490145) (lf 127557845991498) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605864921497911300) (lf 116557292929064) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751766563) (lf 1026937269984591912) (lf 2751766563) (lf 2751766563)) (node (lf 981897982156300482) (lf 128658162139236) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974899) (lf 7453205266386399789082) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 14630469639) (lf 10805715081) (lf 10805715081)) (node (lf 11068532859376786243596) (lf 1026915281094344748) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 7674539163777948139528) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 127555698196516) (lf 3293455) (lf 3293455))) (node (node (lf 819742003801809030) (lf 8634031073187070640152) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 135802102669479) (lf 900822188109135930) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 7674755336560062316552) (lf 6241820701) (lf 6241820701)) (node (lf 3375425) (lf 122058139484228) (lf 3375425) (lf 3375425))) (node (node (lf 88521223397517) (lf 900805695434719260) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 13422477384) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777095) (lf 6125039689778361270292) (lf 131407277777095) (lf 131407277777095)) (lf 3260783)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 10805829783) (lf 119857237147676) (lf 10805829783) (lf 10805829783)) (node (lf 127007486189767) (lf 8634103159368411021388) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241481) (lf 999900282278887444) (lf 15638241481) (lf 15638241481))) (node (node (lf 112710479126669) (lf 837769590141796363) (lf 112710479126669) (lf 112710479126669)) (node (lf 56627600613411) (lf 819749695953223724) (lf 56627600613411) (lf 56627600613411)) (node (lf 13960323274) (lf 101166076616740) (lf 13960323274) (lf 13960323274)) (node (lf 7986798647) (lf 6493992592248802672672) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 7379400274593406222360) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 12214337590) (lf 12819226791) (lf 12819226791)) (node (lf 118761551708308) (lf 972867688592605192) (lf 118761551708308) (lf 118761551708308)) (node (lf 3391773) (lf 891803990382641190) (lf 3391773) (lf 3391773))) (node (node (lf 119307817394325) (lf 1053928081825529884) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515672) (lf 119859250413626) (lf 1515672) (lf 1515672)) (node (lf 6913040483) (lf 666609715228344332) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 130857454469230) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 1105931) (lf 1409392645) (lf 1409392645)) (node (lf 4362346525) (lf 100059853537320) (lf 4362346525) (lf 4362346525)) (node (lf 128107668906183) (lf 125358553464916) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315497005) (lf 8781343815899115896854) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 116553870213131) (lf 647215) (lf 647215)) (node (lf 26940786663461) (lf 1026915279751872556) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 8781280757807751200776) (lf 14027448523) (lf 14027448523)) (node (lf 3187075) (lf 118759605141536) (lf 3187075) (lf 3187075))) (node (node (lf 117108525703317) (lf 8412490000317058220056) (lf 117108525703317) (lf 117108525703317)) (node (lf 450611) (lf 8634031089679745056822) (lf 450611) (lf 450611)) (node (lf 14564262040) (lf 7305703361494888349704) (lf 14564262040) (lf 14564262040)) (node (lf 3522857) (lf 936849889374634032) (lf 3522857) (lf 3522857))) (node (node (lf 85231410240267290920763402) (lf 7379517370382741323804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 1026932871938015296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8634112179769926238370) (lf 720652910756888588) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490133) (lf 15571025988) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 981870486713761803) (lf 319495) (lf 319495)) (node (lf 3422871587) (lf 128649974513704) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385855918090) (lf 15704342614) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040927441) (lf 936831191234412566) (lf 16040927441) (lf 16040927441))) (node (node (lf 3288473613) (lf 13690830859) (lf 3288473613) (lf 3288473613)) (node (lf 128654538801314) (lf 8412670155297269645356) (lf 128654538801314) (lf 128654538801314)) (node (lf 5436416017) (lf 828744803935240200) (lf 5436416017) (lf 5436416017)) (node (lf 3293449) (lf 828753601907441700) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 1035911484024553496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 20669825044) (lf 900822184887844922) (lf 20669825044) (lf 20669825044)) (node (lf 122060489244826) (lf 7674701293364533772296) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359031) (lf 1071975470382039088) (lf 3359031) (lf 3359031))) (node (node (lf 981886983952621714) (lf 102265050841116) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5570601027) (lf 15435874368) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 999917873928060940) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 127558248759390) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7379382255801213173892) (lf 119852807553035) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528357437477) (lf 704552) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173398212802) (lf 15704457322) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 811091) (lf 7674593216869081333786) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 15301927012) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 128654404042796) (lf 97318390243469) (lf 97318390243469)) (node (lf 102157552558725185994768402) (lf 6125039683181291503624) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3227925) (lf 127557845680164) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 8634058094784834912280) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 8043699252721969889338) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087631) (lf 972891877848776712) (lf 6376087631) (lf 6376087631)) (node (lf 3522881) (lf 936857586492899398) (lf 3522881) (lf 3522881))) (node (node (lf 87971467575444) (lf 8412634117704157593628) (lf 87971467575444) (lf 87971467575444)) (node (lf 55531042086981) (lf 125357748158536) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 720657308803399700) (lf 128108608413863) (lf 128108608413863)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 12819095707) (lf 8634112140179386712092) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 1053954471044661324) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930565173323) (lf 127553281490964) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 112711552835717) (lf 1026920777309929479) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540203047) (lf 819749698234925100) (lf 56628540203047) (lf 56628540203047)) (node (lf 13960323212) (lf 14496522308) (lf 13960323212) (lf 13960323212)) (node (lf 25233924214) (lf 828753601639006240) (lf 25233924214) (lf 25233924214))) (node (node (lf 1946329107) (lf 8412417942723020161048) (lf 1946329107) (lf 1946329107)) (node (lf 35737416622121) (lf 7822338321638029361206) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641470535) (lf 7010510420318724866056) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178785) (lf 7674737338654227218470) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349897) (lf 6862963500321660567580) (lf 101715631349897) (lf 101715631349897)) (node (lf 1414197357163462682) (lf 125356808634426) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 6913024035) (lf 972858892767887372) (lf 6913024035) (lf 6913024035)) (node (lf 3457357) (lf 7453376422963449479230) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 900803497418096664) (lf 4630683653) (lf 4630683653)) (node (lf 87045020344130017658339344) (lf 12214255656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119311039013001) (lf 1053958869091172436) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503516619794991923246) (lf 972865490508840982) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 524299) (lf 1433745) (lf 1433745)) (node (lf 1333091880732508196) (lf 7822320301741961707564) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893198023) (lf 6051198663690790535176) (lf 13893198023) (lf 13893198023)) (node (lf 3293443) (lf 891800691847757856) (lf 3293443) (lf 3293443))) (node (node (lf 7822122132367603810436) (lf 6863008534118911098904) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959873587) (lf 100063611895862) (lf 3959873587) (lf 3959873587)) (node (lf 51133398212635) (lf 1044931879700398088) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522861) (lf 7305766433879904206896) (lf 3522861) (lf 3522861))) (node (node (lf 120407194837147) (lf 8043600157037493141532) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844192430) (lf 1026937269984591936) (lf 105015844192430) (lf 105015844192430)) (node (lf 55531981545509) (lf 7305703363693911605260) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359067) (lf 972891882009526342) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 1053928083772227612) (lf 1368199) (lf 1368199)) (node (lf 12013838499) (lf 109959216431144) (lf 12013838499) (lf 12013838499)) (node (lf 129206509478091) (lf 125358956118106) (lf 129206509478091) (lf 129206509478091)) (node (lf 1908945) (lf 1044943975268007958) (lf 1908945) (lf 1908945))) (node (node (lf 5435957257) (lf 1053958870097805396) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 1026915279752052780) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 972859992011096072) (lf 14027448521) (lf 14027448521)) (node (lf 3244301) (lf 828759099465662500) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 7527172385566955733016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 1026922976333267002) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761947) (lf 936823494653018120) (lf 761947) (lf 761947)) (node (lf 3391803) (lf 936853188446388286) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 85767678853148) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 7822338331533634011208) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 828744804740546580) (lf 65427854647335) (lf 65427854647335)) (lf 3359083))) (node (node (node (lf 106507) (lf 837764092583575563) (lf 106507) (lf 106507)) (node (lf 6778363941) (lf 125352379449384) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921869) (lf 666609718919331852) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 7453277323980437848090) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 15435874315) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 7822257256844736544822) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 720650711733633032) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 972874287675736102) (lf 3227927) (lf 3227927))) (node (node (lf 1261025489527668744) (lf 125354526933016) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135801968320663) (lf 918836586618650682) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610177917086) (lf 127557845450760) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195205) (lf 1071965575314260038) (lf 3195205) (lf 3195205))) (node (node (lf 1302559) (lf 8043735265026314502172) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 13422755912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805726941351) (lf 8191075026037589147668) (lf 135805726941351) (lf 135805726941351)) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p34359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8401c8088a26b03fc0ba8156a2670884891513184f63ffa897c163023544b618a86528a87016c02380788a7f150c29f9004a2570adc84346ed8086185403c40b98dda02e221dc43b00f144a607c91278972033a892c4f12011448e07c91218976033a88fd0b501191be63f886f8a23b10a426c511b85be0ca228fc51f200941b63c286ce8dcf02e483686e68f0f1c343c35119a062183a852d0a50171445e07c91148f2f204c3cb51158612033a889c05301721b9c40886cf00de001414951118662033a853c0b9214e0562887c05f0616033a885c20b0102442a886c35d0e61442e082835d218d4426017808c8ddf02e437787c70fe6190a882c4a300a60f64882510780a64416214840e8dd702e437586d300dd1bc637880b8a207014c0bc8158a2031b4c3d350e782f2439a87fc6e7017143f61e48541179d0a4e14982a28ff720643fd867c8e8b1b4c3a250ad82f2036c15d82fd0e61423e1e4832c8e63014c85687c70e620a840078005211d42b602986d70e0642b2852d0a505491d9e3f88766a123005405c90910d7143ee08590f882db01740b650f980ba08940b5478190021e023c7c76d0f1d42d685a80b8a1ef012c17a90f584ba0a22374c6e901714336866823ea1e706541cb50f180a6034c044806d21df1b4c36f50ed8abe13c42ba8546a0ff017c83f50eb861a0f0a874c321079d1d7e40c875ea1cf014c06d8203047e055c37f8722a1cb1eac3b686e4a17303ac17b90b8a1c7201c3b9496f92de048c0928a0492df25bc0948920a1c30c2c15646a18d42437e35988051032205a39ac7f70e69437602e810b02d9436e277856120f91b2636487b6a0ff0c2c83f50d9a07a163a3e0c8190f81201e4048806a1af1bbc05c47b190321ec23aec33906a51b36366875ca1ab0ce41a843c7843e0f1a362c6c50d654276074909ca1a70ce41ce90d18eba208c40186a08e53039c39450cf817a420a819c04720651cb6400872ca19b1c8c369c8010da5432e0ed823ea17b015c15d90bca19305e411f50c780aa02e4853815ea18b208c3ae50c381ee0932860c0cb078d42fe1a88743a0de1a8236ec6dd0e860ca20c9c045032542f6018806aa177204c36e5087a10e0ca2802c67d0d6640143fc50b98096028a852d0a50e5942de10081dd0172022c85ac6e710221b6a850c0d705c20ca2394c04301451b06021804503f51ade39487310d6e1b04367878d214142ce37580b8a1434284037478990021e22858c3d90a4a104a857c105214542b6035800302ad405602390148e87204c3a150ab896e033a854d0a70171428e85180b88dff200437f50a78dfe429640086eaa1471bb42f981568e8f1b043a350a1800e103a84fc04b051142760f990828df7204437d509b882a1854302407582e601d284cc06b210b02e484286ce8e231fc4388508ba1161ca284bc20902ad42564088728a127016c03a470d90261c323c2c8110f09424640986e88e5f02f419947018e021fc4397508f82ae01ac846c6fb2117204436746f590261bd2844c6c10e611f8640c87e085271cc405c86c10ddd0a2e145801b0525421e05c8741210b204437350838092028a840c05f062e41fe12d82ac80f7016c03d4815803a00a4144475b902a1aca1e0c4cd092d0efe1e080c9077d1b2e365875aa0bb41743ae426784ca099c345507d8a1a41ee3db86a30d931b2440650798ad608cc2c75077812e127a83ac68f0d3d41ce0da81e4a0e304740d45053a0a61d72837c8050e9b20643a646c7900e1b1c3b983caa0db1adc3d184d8a0d703dc12550698d2a101c2945067844e0f0c06685848edf098401546cd8d9a1dba832c23b0799418e3b7875790461d5a830c2370799417e09b81f68e9f1d3c1e686c70ee54176411874aa0b70d4c810c6b320421d3a82cc15306c11ff63fe867ca0af1c643d9c8090f651c263648708a0ab1f143e887608f5f1ebc3dfc8230f7d414e4118802a0a303d4199504f8cfa1f0c40487fc8f77208c3dd504d874e0d2416b504b8e324126404874e8b6f009401385b6a08f1a640a9852aa08b0c4c16a504386220b5a820c465092d40fe34f858d207b201c40487cca07713b42855039874e097481bc31305ad40d602d80f100e940ce02d844300f5403e1ee900ea06312fc1ee8476a05f042c09e502d817a03042bf502b8182032c123441980c210620c9c05b01de064c03b50298f1617ce3f887008bd317a42f9868aa04f031c01550258b96408e35987d72043202440d426184be0984345501f80c212fc20c501d898211da80dc05b01ee068421f8076a033132406745038222140a80bc21b0afd093e05d80c30495092612780bd0491405602d844100f1404e064824aa023016c0788078a01f12fc2374581843609122bec581019615f2806c4bb0b0510d625c84350831402e35983cb102e20643b846c590361b1c3a788170d8a20147f350098ac61aa4227862f200f151435987bf200b208c40a5003862a0b62800c26305a93ffe35085c51ffb20143eac8190fa93fee35485630c6e3fe61758ff78d661cf43fb881c9feb1aa42b1844f0a953fce2af85469fe3044408c81f69fdf1a443514fed823207427f5c6930d453fa627d84fd00553f9e351866f06a13f96355833f07560e6a7f1c26306220ad27f0c55f0d5215d427885449fbf134c216c4070859) (ReplayFast.packedGroup 6 0x1452917c3dd083548b638e81e8a4570cdc3aa8350a4531edc3fc52278abe163a912c4f90a2d476e31691daa4471ec43ea85c30cee142a910c56d07ee124290fc5a7243b185c2e7521b814248660e281faa42f13e428d52158c6218863ad876d0c41484e3d687df0c45484634285cea41f0714906c4650ab5482e2d3862aa41311942aa52078e361fe2902c7cb0b19480e0e28556a4031ecc28651ff86260f0a8fec8050d4547ee11d8592a3f3070c01551f78276146a8fac5ab0b5200aa8eac56b23a947ce286811d03fa127c11584cd0b2547c627c8554a2230cbc88851cb8ac2472a871d0e3079947be09b85168a9b13c42a651ed825207a28f5c3a9079947a61cf91e7a18a1c528f2c7190e3a201c8f1c6b30cd21a8a8f0c75b067243141cf51df86720e7a8eec25d05ad476e04191cca3b3201c3f151d7a39e1c628eac08100fe474e11b81e6a3a343b43e1d1cf0f854346868839ea39f201c35151cd8b32188a8e5c4ef0a950f1e18983a3078d472602b878d0f1242248e3d0b300160a8a8e2c083095e1f428e1c0e9019d470600c82888cfb178c3ee867ca37f0134147506d881e41b4037454f898a08542a7857ea37b086c07b9120a377015429288112052057a8dcc03700aa03548da8801236f1bec36d51b583c202221dac2ff07920ed28d9c5ad0c5546c617f83c921ae1da41da51af81ae120c8d6c03b104146ae01a8427081e46a6836806c9e973d2c7a1c4271e85469e02180a4a34b087408981cea347153c7f651a1861a0cca130c68b04c200ac2d48290a33f083c1ae8156a33b043410a81ed039d466e06c803b091202328ccc1cf03a604642aa51978d9e01ba8cac1f30491464e21f807ca323088c0b551478b6a451a8c7c53b0afd463625d858487c30f841ef868aa117422c151518b8972106a8c4c30d20a1461e21c8076a30b00bc215848900da460e877808aa303122426c517f8032424a8bec5a70b9d45ee2af877aa2f30c3c1995177866645d606684e8a033089c80c517387a610328b8c649019d45be085817086fb0df41ba868aa2db13142105019863640628b5c4c5083d45a637b86dea2cf1c2c0dc516586720e6a8b1c489011545861ac83bca2bf12e420c515d8bde10828adc4b909d1456636790bca2af1f4437886cf0f1e01bc003840ca2ab14940af51538f8e190237cc12d0df21af28a8c399036d44d6369806ea253011c849511f87a6103a88ed0230b91442e1cc83bca2131acc883c7770799440e035908d212d43fe18d83c4a1e3011484950d38ff21f3c2c650b781ee13a2858c7a10ff142b6085816aa14b13bc1f8850aa11f10dc20f46dd8dba02227f9c179212d0e26211853687030e043418388904712d4321482180fe447a149c0570525207e02b90a4903b1a4c869481b81aa42da40cc0e522391ade02c86b6902f0bfc84748138606442a408c4ad2161202603f90f09003080c89a46ed80b61bb221dc06108751ffe03091288ffb080c88147f7840642b23fac4a5220d1fce03f910880df014c037406b80a601aa038c05300e101b6029806c80e7014c03946218d4e1882311c6a70c451536354854c8a931aa42a445458d5215120dbc081036d0a8602b82a0811b01fc046408f80fe023a0dcc081037106ee04081ba881f0164207408980fe022222ac08308a9103602c840c88270164209441180b21042153c057054d0a8e02b82a2854b015c152415f80aa057a0acc05502b1056e02a815a82bb01540ae415780aa055a229c08308a5115e0418456811701fc0454459810611621cdc6ab0735152e354854a8a8f1aa42a347e98d523fca1cfc6ab073d0e76355839c8fcb20243fe470790121c1a3ebc8090fad1f4e40c87d28f3b20643ce473990321ce238bc8190e2d1aee40086ba8def200437b47d1902243fa35ac8110d691e5640887e88ef320443ca47778ef21dda3b1c7790ec51d563bc87548e7f1de439f47378ef21cda38ec7790e391f3e3e887ce8f8b1f443e247b78fa21eda3d0c7d10f411e4e3e887928e371f4438d43db8fee0f6a3efc7f70fc91f763fb87dc8f3f1fdc3cf47918fee1e423ecc7f70fb11b0e41186c28edb208c3ef45a38eda168a3f8c76d0fe91eae3b687aa8f071db43c147c78f8e1fca393c7c70e4d13de3f884f68d73204c35c477f90261dfa359c8210d651fe640f86b28fa7205c35947ad903a1aca3bdc81b0d6519f63ff867c8d871fe433e45a38fa6168a27bc7ad09ed0f6e3bd83da802b1b0c00a46bf8d7e005235ec6bd00291aee35d80148d731ae400a46b58d6a0052866c0db00a6433284bc10500aa425a8a4c2012291453e07380432125438602f90e0a1db1aa4876443580c210d2156c05f05590ad602f82b48563017c15842af80be0aba159c05f0565106e030841a82d301740b4417180ba05c203bc05b00ed01f602d807c82d701740b5407980b601e220ec0610839107e030841ea03f0f7480f5011808e404280ac0f320293f8e02f8fe2a29b05cc86e514b8b520f9a866d0cd00d54526040810103b606da8a3c5b3005545163a8873d8fee1cf285ec0dd217905be02e816e80eb010c073805b00e9450e3b483b68843018421047658dfe1d928a0c21b0b0944fe81585848ed31f1c3b4479b8eda1e6a89ec047206944ee27084968e1720443855139897a126a89bc07f01ae)) (q (ReplayFast.packedGroup 6 0x198c77f52419db63bcc15d86631dc53b1602f85dd0cbe3c92717c8dd266a018432f8fbe91bb21bc70c88dd00ba067492084271cb6392c7178ec4a483018402e8e5f1c963b3c717c1791091237606393231fad217647d884524821a9446e880d026e1f3c42e856b0b1921be43793251c5d18363a683568c13183433f860890df4cd499b80611c46198c707805f1c160aec4374875892a3662437c8790d4a20343e7858d0ace157c437921710e94cde99a84270cbe3872725c0c301764cda70cd3351c96384c32f8e189c97392c9a79355832e3f229a7d3351f1e197c7c34e4b80ba392c41f84271c9339240bc8eae9c9701847258f759ee2109c7be4e4b80c24cd49a9805f0cc6392c98b8427269d392e02d806108464cd49a986571ee6031c05d866309d2030c19685851edd0cb623c806100be01740288427006a3c1c7258eb11e660c1406d820300d61b3c36886d7238a42ec3a38f75065a125411b808b1b894d4e7bb9351884e3daa9a7cf0505763cc2986d30d001a104a98bc06100be3c1c98b86631ef94d3609685050a614cd699a933f085601849928fa8a2d307848b4534ba69639b40ef8db8a69707840ed8daca693065412653478cf619bc29453458df6055a9a1c06100ba38ec0bb8df8a6831194315533fa66a4cf602d8061264a35aa99dc5510b054ce6050849ea66f068c12653358852109406380c300b616146b15333833a14da998c3d908a54a161049284a65f0eb41cd532d900a4af63a6835099cb09ec86a4cbba57a1a92653c35d214532966528cbd1946077465d4ca5994a329c0ef8ce4994b07840ed8ca49bbf030c05d8173049a377a8b4c08b22d204b2836d32b1a8938062b3858e9083004c002906c9073007c00b8143247a007c00b81431072210411b8e00998f018466384290856386a663c06100b633242128cc69bbf017402d8dde8297053c0a59090a65710a42158f66a6531b3c3c2840ca3570f4c8d54efd80c2017c02d8d231db33b6415e8efca64f0adc15c8d3c9fab4adc1a847458e8a0ca27d2c0c300c201747308fbf06ba17747d290ff1fa94c96063932381861612990c77f07f54c7e02d8d7c9bbf1c046ef8cc500ba016c98ec17519ad377e02e870100b633ea380c70102f205ec6ef47019be605dc71c415f854e1c040af4fdd82f23ae27e4c0c301760932670c05d00b633841ae8d5a9e5b3cb47e485dd1fb94c6e15b8d3ea63307140fb48538e9a0d4a420c853108120fe030805d00b6392c6a281791d6120ee41d8845107e210c98d840726314c6e02f805b1a3a3bec15e8ed69dbf0aec15c8edea633018402d8d4505723b9a98bc06100b6351415d8f32a62b005c010828ea627110c03e53118daa1e2c214840d000e01b2987c6270c5218121dac20507694c3617e91c8a6170bf414946b78d6e0a8a831d06307994c2616e930786860e9a982c21d2607063c0b55135a26a1e9a980c04301ce01da97fc4c708354bf62fb9288a5f7193c2d68604a5f3030405f8652a5ef0c0406b90b2a5eb099c15652f38a8206ea978c081074633ba977c213060e0eda976c3e50d1506060c0816aa5d7154480752e981ce01e2958d2b10c7d4b9e02685d2a5cb08ec971d0e30d491896261862507ca11c2420c83902522102429c123024a214a970c05d019d4b7e40287d50b854b5e31992d6a5bb011403d52db8cf20d5296cc5990b854aa6336866f25514b5e1f985c2a5ab086492752d387ea488a968c46509394b162d292c489271eb43cf8492a59f117c24d52cd8c6a09dc19082ee9ee73dcc6a784271efd4b2e68e8f05084e3c1a964c77b20920d42845d08b00dd4b1e2b586a0a58b184c2e752c3a4a2163a960c56d0d414afe2278fe09bcb37cc6f281dd1b254af6402874d0eb94aee09b81faa5731d0c1a952b78fb21d4295ac33702460d4a959c33706a54ac63e390d6a45b48b435952af84ea408681090d4a55b16642e252ab89de143282cc69920b14aa628692a786a64a963aa87b88bcf179c34552a38f5a1f642e152a18d561f4a365c6cb101d4a7e19c905aa53b00bc03690ef0fe536c60f081db1b614a6e914850aa5331a7c40287d50fa619c42e2529786224a5613182aea52742340ab529186164a2252eca6f14c60fcc52e528f8cd619dc29442e78e9a1f4c1738356a51b09a4135868aa5173f842ba87c10f96163a944c25b055d4a1e02b82530d694a1608290a6a507020c25687d0a503035c0708ca6a4ff012493ec0eb05e6029a93dc21f0746073a93cc61b05ad49de07a92758432033a939c0f524e3086c067526f9eda10ac7c3526d898e107a935c30905e249a612e82d4a4cf0f343b887730e9a49964038fe6a4c73f6c79485dd1f8d49867fe869e8b9316642e4525f88fe11ec6cb51a9a352103292ec79b0029496e07b80e91b39383617e83011c1949662a08452a4af01340a146e18e221b840455255841204140db5101a2021362929d0ef011149463e787f8a49f0c4c067524d81fe04146c450a780aa429a925c0ef034201da924c5af248f1a6c3455245843a044c0b8522f897e48ba854c20321520572921c3a3208949062b3858d0f961f343d888070a1a19b434f523fa0921dca91ec0a103f948ee2cb85c4a47313b42864147821a073a0a0c1470032050291bc7170f9548d69088514a4670c4c1e2523189f2) (ReplayFast.packedGroup 6 0x7640f081db19ae39746e98e890406028c179801f00ba018472e805f1e3e3d246b382bb221a49ec7d04cd7865a018402e842b1caa0cb4215806100be3c5c10180b103b2007c196842b1a8a07840bd80db00c2335c6ea86611b7e359c15d910d24f6373a66bc32d0162335c21580610cc23eaa66bc203003e030c0e7817b01b601846b38de11af6361466b84a31f753786061801f03a210ac03085510b123ea26c2cd670186007c10181cf02f6036c0308d7b19ae12a425186551f7935ee0418f4707460aec8868f9e9acf018400f82fd060649ec79f4cd7840605ec06d803100a21f44367806b197a335a6a2c1db00c23a1a680cd0104060174030865f1cbd340619680b10846031c05d84e91a02351423c80610cbe19940bd80311baa3d3442390ef2179351606380bb084613a424a80610cbe199432d8fcb060a05ec06d806100a23eec7a691c522b13406030805f0cbe3c8266bccd700c23bf4668c2b91dc133262c49334908f07844234cbd8176005c17a80a2997300dc423c0d50115211637b870e906b00dc06a9168865b0cb432f805b00c235b2395c5cf085f1a1428d43898cbe173a196c05b00c2359c6a2832d1ad2068c68085892679041e34f8107085d0cb602d8061084614dc6b440b18846018402d80b1108e0cb41c48d7b0e564ccc664472b8846016c3958d6508461cac258805f00ba016c1e98cd119c606742928e4b0422342c696865b00c2017c02d86091b0a014418285dd108a20d42098789047242ca395c05d00b638649998cb9197a149439581730a6d35ee1c4832d00b6052a1c4c32d00c2016c1c48d451adf350c2128d4687130cb41c44d3b80c2016c682ccff1a0a1094680440580c2016c6b68d65084a35ea1c4c4050712211a665c4251a4d32c665884251959331e69a84251a7521d602e805b19b220fe2128cdc880b016c6638cca865b211c211806100be38741968f072666382a196ce1d108e108c196840500c238649998df8880b387442380611c224d54758432d818e101405d842309d2386c01a8e1d108e02c4030822b10ea3dd498b883f0cae198c1968f7e90eb081c06d80c7017613a4030805d00a24ccc6f08e2702f235bc32b86631c52383c25a82bb00d61b3c94187d11c4201fc43a44059c3610ac70e884700c23ddc2028e229ea30d743fb4ec185c2023270dc0611c3a3d9c4238e1b071306741c44e1f90161a9270ece1d02e63b0270ec429084e02c4258806100be016c0288f510422149470e93531eea3c1432b86631ee63cc42ee80dd05764c347324e1d908e109c2148e1f033a387270fc0b1084e10a47a885251085387670e865f1c3d3d4602e8e571cb7197c72d4f258cc63cc2760c389108d39860b98359072138660d185369adf017c0308e0b05fa0c1470786591c51333e2ba88e691f71d541ab46c987e21b242854873846e164a423c0b11c3221cc6678ec1108e030c05d93491add211e66788fb00c23efc42385891d9523ee02f805d08523c947308f5111f63e92439ce19016221cc779506fa0de0d4a439c65f10e53e962588051042214944198e6581ba0aec17e87d1214e1b3c001806a90e7017c02e8fa51eaa3ca44398e649f4b01847e348738a4a0aec4394ef380b6197c6bf4ec180c23b0471284291c553b0602d8ccc999f01846678f791c5f10a47c34e1980c219943308fc70bb3353c2ec4e0d884e3eda6b7c05b1a0e16246bb4d4f88523f4a66bc31d05763bf2669c3590789333e02d8d4898fb0adc98548dd838a4c1a43cc56125551d0e3a1875c90df3afc2148ec090bb161498f4847818602ec9a448298cde0d4a3c9c8050e9a4aca12cc25904ae1b0a058c05b10de02c49928cce8e57017402d8cb90406017c66080611992014433186571986334c70680e1096617743838413001a004485347078f161e242f990b300120562058c86f00c2016c0588d45080a35a2058c70701620e5a383d33510de016c6a3814b8cbe3532058d33510de02c402f805b02e6052c6a38d1d1a1e353432b8d4f0bba21743089314829721bc02d819d264a35f2084c5990c5a1712058c86f266a02c402d85910f9a201c383817f0212052c6a4819719f5052e0ce81951a0d04263528846816321bc05881090cb602c4332814b080a17622efd31b1a59176602d8d7e880b06741cb414b80be017402d8d1d19ae353c6988253040612cc2ee82b701c220a4985410990de197c05841078f262032058d33500b635dc02d93351af2351c0ce8d5f07a601046bd81090162198469d40b180ba016c66e820300be349c1298c7d056e038405881068213016c03f8081104a32c4677823303e2209a083c2fd00a21ba486b930b0d7242242ef85d9020e042415086c30296200c34f88468163017c02d8d2705fa017466e80c701860144058840509560a8c6b7872b0d72041499d8cee9037020440d486f90de21e421193331c3121e646e933510f21a94402880d101e1d343e787770b2216342b58e2f1da309b41ab4e2f80be490432f80db00be01747308f251de605e4101803304a601ac86686cf212a38bc1e58ec586064432717c05f1e4a017473082fd0fee0a8c1ac8fa491f7017473080c3017605cc0bc824d1da121e6717842711ba21bc99a887911f63b147dccfaf0cae3ee243cc05f004218448df88792483490415c82bd1e4a))) (q (q (ReplayFast.packedGroup 6 0x33523cac05d0f2a392c32f8e428f2b10a402e8e4b1c791c8e056832d0f2a109c02e8e5b0e451e5602d80ad00ba1e546648cdc8f2b016c02e865f19c51c8e02e8875084e10a472b46f5884a35e22ecc56109de142a202c7b10f96164a201c8050ac213bc2ec43bd84a631f2056c14b015a0e5a14ec6c70d4908fe9288592816315440e840ad8f2a0ef40a581a302e602c407f832d0846031c05d805f00b60144202823f0e462094416820309d211e424a80ad1a4234d465682fd01c2078465c90bb080502b621180c7017613a424a8479040603fc02d805107a600fc14e80b7015a12cc20190bb108e32d432b8cb6853b031c05d84e9092a016c37a80c7017613a423c820300be016c02881e101aa0a744218d2d1a360c0432b8d2e904b0cb41de8795047e1c8c202814b034605cc05880ff00be016c0288825195e12ac1ec8ca91a4233fc69a8d5105fa080c0708ca6995303fc02f805b00a200fc6548cf719f233f417e820f233e0d7485186fd25021ae412990f719e932a601f80ff00be016c0288203197a34cc68d919f06ba0c0c37e90a30d7203541298ca921ee343265ec0ff023a108c06380c300be016c65e8d1f05fe32c42928d2b0a62485c2bf4cbd81c2080c07f80c70186014417e90a3196214942c28ce0995f017c02d80511a06349469c8d550406038417e835d1ae6428c25986571ae9209619683bd0f2a08fc39184050296068c0b980b101fe031402f805b00a200844128d031a4a357469c820307a600fc07082fd08061c3485d86b904a6344c657924305aa33b41cc81db24a932be16f82f5236a32ba658c20301c2429a42ec2890ba52096196814b077a1e5411f8723080a068c0b980b101fe016c416820310ba2094070865f1a7d217632f805f00b634fc17e8d2c905b016c32f8d0a904b108c06380bb09d211e41ec84ab0186016c02890a7080614943cb84530a7615fc32f8d828e471c8c041805b1a8a125432f8d728e4701fc02d86f58cbe32d211fc32d0f2a209402d8405198e0bf41de814b034634ec070820302e602c407f80511996357c1e9803f0dea20b43918403047e1ae40ec81e104a632c465e8d148deb209417e80e1018a030c02d83c91aae1bd497883c28deb016c6af803f07a6080c41280ff00a2100c85d86f50d72094c42e8d15025a0fc442390f71961100e37e84030dd1332e3ca83bd0296068c6648d3a99670d641e3485d80b6007c0ec81db24f633ba421c0ff0fa21bcc9a647238e461c7c37f87d10807100c0ac44058f2a19943308404905f40a4209482580be016c6658d208f2b20941968427077a052c0d1805f1d421e543328825065a109c1de814b03463aa415d887a904b1e541968427016205cc028882f104a199432f8f44905f1e54196842700be197c78e4795865a10a421380b1077a052c0d1817300be1e5478c842708520144412882f0cc23d02417c429084e3eca412c20301b603fc85e82bb05fa1b3c36986fb212a1ff42038403238d1e56213806110dd17663d8850a877b0cb41de8e0d0bb202c41de8177065a10a4213805f0cc63d0c78d8fb9217a0bf425985dd0d9e1e5432145d9865a0ef421484271f5d0ef6058832d023a017402d882f077a06a42ec840310851766417805b0162047402e83bd03522094683832d10ba17646bf485d80b6341c6648d768bb3080c02f805b1a5203fc06380c30cc634f417e80e1214e149442e43bd865a3bcc2ec8db9016203fc417805b1aee129406380c5018602ec028824b03b232cc6c28d591af6373c1ac83bd073236fc05c90a70e22149498f9255202e07146784dbf80b63bcc6df8d769b9f0cb477985d900b635dc05880ff105e12946bd80c30176092c6598db900a2428c6dfc211267d36e602f805b1a520bf41828d3d0cb236026bdc05b1af5361602d80c30176092c659805f1a520144181835d041e428c6bdc0e50cc234f2659c07f010232cc0f78cf0905f016c0588175105e341a6b7c6810d120e2a0a5c14b016204746ef482f82e63f220a5c32d00b620bc0a58d6e9acf10946a1414b80b620bc0a5429d806e01fc07f8203108e035436f86db0dfe1aec3e8829d02ad351621180c7017613a2417c0611eea20bc06e832d0852198432f8f36905f0cb4214806126a602c4417832d084e018402f8f751e0a42f4792482f80c220bc7ba4cd7842214940ac482f865a109c02f8f0508523dac36b87470d9e1e54062806100b6008432b86631ee63cc425985dd06020aec194863f05be49e2196c061065a20bc9958f750cbe3dda417c82f00c2335c7258fc699af20bc196842300c2197c70c8cd69a033eac2158fc299af3e9c2158fbe905f018466b882f1d5601843308ece905f02c4030805d19ae38ec07f805f1d4604741969343003e42f436786fb233e3af441781d91a0249ec9a54d0181620cb466b8061105e076408e934300be3a8c85e86d70e8e0bf415d80dd0176005c88d80a2905f018402e8e3b01fe04749a1805f1d4642f436786d10dea42ec06e8031025a34047648ebf07e20fa40458db921ee3a6c9438083105e12547634d0180c21334215886e99af340466b8d67065a02c40bd842300c2017c02e8cc91e3e39747a490bd1a8a3efa6b3ccc91a0201843308fc29a8b03fc0bd80310da21bd49a64cd79a020cb4058817b01b602ec030805d002e) (ReplayFast.packedGroup 6 0x155c34285011bfe3884230844d188238a442c4e2b99223092713c4070bc138860f38dff0aae140434284eb1c4211847138e2992da388c70d4e27889a32446288e2598e2386450e4e2384ba174a710c1e70aae13ac70b4e1d8ebe1dc48304e17944a04a470b4e1b85ba03140154e198252384a6ffc5570a021a243428dff074d385e62b8c771c271a4483e4dff858e37fa708c4e3093d383e5028bc3187e309c83086911627473c3b947b9825214343dc87770eaa41849598b129bff1174230894f075211346ff802b249e25b4706c3bb1c1a32445ea8c71169a36e450e4e0d9c1631023c9c7931fd5382e63b8b53144a0cdc094906f1fd537fe22680ad120632446eac06100b6233c4ab88f69b7308dc5c2d0e31fd525b614385d292af138430b844892a741241a9494f813221d23f2c3370fca1f8a46cc215019d20f602a90a883cf079c22e849f107246945c28ded1bea37545b0883d11b2196c27086650cbe36e417c85cf0d0e19fc2d28543071648bc298838f03523344931896c91b320f441c8ded16c211745c28dd51bea236424f48f38d4e484a46cd1a5099a06cc27086650cbe36e417c85cf0d0e19fc2d28543071648bc298838f19a206a447981291bfe38944a78953080e255a41ec839093e13340d9844d0cca0be4136883d1173310442ccc91186d20f6226883d192228740948dff16be0ce41cf905d06a920f65128dff17b520e624f845d08c20e941d18859107a138400b8b610176017c02e805b0cbe36e42e7867f071614c41c781a91bbe20e241ec2c7039a1d8401580f9050e0be241cc8391079216624f845d089a216446c8e0a90b3127c26681b308ba1134272876110b237fc45c4e0b89ca1d826f9c23312a9217e7098df30b12385a42cc8591922217a460c0ad1181236646f8c9111b1374e11b81e4917704a46e948b99172324445d4dff825208dc2c9923703c937be21e8dee9beb098c18882dc9be304a411b8df29bdf10c43044ded8036006416e80c9039d2e1605f80bd05ba00940e74b61821a0512479c9151222244c49183ab103921d6272849e83cf11742308495013e02640f3483b81ca421a3b0c2c30396033a0f3cdd505e60bd40428553036623cc41d91a516c217542e986870cfe21d40648311028e0e2c1258617071e01e40d38b8906720e7c3b0871b140e474c0f3823312a12d860d9844d1bde1a9c5b08a01170a37b45df4def970e28145e18ded867247a48e94dd5862649ec10f801f019d20ee22681cd074a0e8c16381cb028a00ac02e805f11be324446c85d50ba619fc2d2883a99231a9c5b0c62d16c123ce17982f50aa623cc2ea85d30d0e19fc64891a510ea03241898311028e0e2c1258617071e01e429881a719a2374c09489249ba737f471585891c5932462ea85d30b4a09ac33f8687039a0e8c0e581450056017402f883b8716092c02e805b0c2e0e3c6ef81a7107523ce17982f5010a06cc22688f3039a04340e4824b1922374c512862d1439374e09491ed0e3241243d98dcf8a1a324e33d835291e705144794c919922324c4ea89d30d4e2d82649c6ab23c132460948dcf192632442c48c8e96c3166490948f3a4f6154c0d9844d05be23cc0e791a5018607fc10a802b04c64a343468dd51ba62d826eacb610c5a37546ee89d31436378619c90d09bab2d7c6ea89e096c32d845128ddd825208dc6fd8dff1bba37c46f78ded1bea129c02a82ff01ca44aa5b0c9e516c23756094833923d207a2479c1b30586072c067824b11ee23cc48186a71b9e2192479c62d117623cc42f8129046e37b42e08df69ba71a9c3ad8dcf218a1db431186790b320e7c4e94dcf825248b26dfd0df0d4918863538620847f08dc11f4db9842a092a40ec6ab1039361606f93109b0701fc97b4d7b842246ea40cc4a9103133563488cd499971334665403980723b026bace0d1f8d35ce10692f29abf03648b1430d861a49da67ec0d92309205e0708816902301644084809805e2022132c26519f931f62518c7c905b088441640b1844202c2423c037108d060610b81808b9318b42e44d5d82264c126aac22721fd353e2b392388ddb039c376480180aa20023f9c0d30fe5351602192e89a7f08848d14d3b8622400268fcd1f1a66029a69cc47308e200a41f1920305b534d60c5902a9a67006c00e8d2f85ae03342384d2d8bba1ada695c1c50ab1349604091de9a3f02fc06082d7005211c268dc4c91a2b0c540674d13a0960d4a686c27f05d9342e0e28cae9a07096c1564d0184ee18d491d4cff804a00641474cfd86ca0ac2678c25b056133be06e86b699c71a241c34ce1a11a01b2420c16f22de06c235bc8410d6d3376113858299ab13b42964cd18e023522665c4291a01332634d85a50c09331e1789038997b35fc6a78fc6930f00bc4c34cb9831e10fc9804cb784a60c0c1504cb581ce469a657c4f90aad32b61108146995315948394ca78b6200aa63ec3d508f6114a4d5c5ef25fd26561319042930f034c929806a90eb4a34345862905b9210e76c82bb19a120b6260933a904b16cc231862a8f2b1e5413a827b13551e564c3827f13290dde02e837f06ee099c34583e500551c8e11183c4865b03c4989414b8d1e165c96f869e815b017419680ad02961c8c2138e588e47017402d8cde8297017402d80ad02960cb439187951c96)) (q (ReplayFast.packedGroup 6 0x199c30a85b70d161a347a6869f101e1ddc6488e8725ca418448f4fbd826244ba5cec44d19220b1c1618b9d005614dc1f2845b0a3604740cb818703363ef411483bb07421a2c3468f4d0d4620143a687c106a60cdc5a18fe116793a1e7438df39be6278270bc8c71c36145463b8e170492065c28d4e1785860b1c7dd80231c2e31945ed85371f8611dc01580cb069604c41d3811b02c60f127e1c2c3089a0f9422d851b030e066c7de822907520e84345868d0d46201440787c10eee3f848308a0a9f7b033c888809909ca03ea7ddc01d013e3ee623b84dd093d3ece06583c49c2f138428d849f023a0bcc04f8b9d004e0d2c23b84c30cce18542db868b0d1a31dc34f88050e9a385c1ab4921846e24827d5c58f1c4340f434f4e1b858e231c0118e1b1fd238827bfc5d305ea127a710c8c71c36008c7bf8e21089a3e966488a1d1c5738ac7cfc23718a24a2c62f4f7f858e146c0868e1980560f9470c4e21889a2f6c512823718ca4a2c62b4e1b803200740e880cb08ed231e27c846108ba155c4638de10142070c0df91f71c42386a6f6cded1739378627c85571bc237b6086851a9bc313e42ab88c71bda06cc230844d1c3609ac12e928d0ba61a346f08c911efe3d326f0cc771bc22e927bfcde1173d3dd61d58b84918f1174230844d038a073446387609bab02b446748c789f2005c5ce88c70b7202b46ea48cb815a232a459c0ad1165231e4648c91015a231a464c0ad11912e7628a851b0a5e04f23b0c1cd058e13e43b0802b0132127c28d80f917393dce0da91de9e931a443504ec78d4e1dec47990490b2a3b1a7a3c7c124093d160d991de9c1b38347a34f25823a0d4a42cc4e3019d17d609283528047008c79241e783ce17d477e8f451e923dcc226885901421134706c4ef19223834351869118a13dce2268f4c9ecf18b48e64f4d992231c27a4cefd089a3d1e6488c5e9e8b079c2fa8c65188213bc63b8f4381423d0670686a49e7f09040674f378486050a792c0c708ed3bf60509339123212dc77e4f2187ca11da706c805101a1ec43e791f28beb079c2fa8e0c9e3b1a9c2cd868f1e371fec8fe4ee18d564a7a706c44d1c1a3c6c6488c371c1a3c6c2268c9118be28742268c911dc22e7a78dcc4118ca28942268ba51dc306d48e5905523bd38367708f1b019a11dc1f28e0c9e370b74711c26b1c453b8677082dd019a3bf623b8ef387ca173a770c26b04ba174276cc21d022607426e7c6a3100a1d343d88dce9d8f19e41aa8ec184da174a3d7cfe10f5e353a75fd32d0d493a8e8eb8dd28f733a8c27787b88cef23cc3bd867724013af61d490609d571a9c64887d311e6286c402866b0d453aa640286a490531f4c3bd8805209220a434f4ea38252318c3c98b449d4308dc0f54e5fa452143a712c75b0f7e3f8462b4e17951209ec6374e0f8252049449249178b3623ca2fac1e70dda17d245dc60d10091bb6261845b09ba032c06080c70dda1f0e179849e8ddb0b1c818844d0cce092c24f82f5013e00ac37685d30c22185c33f92971a8a22ec48b83a90a621f0c3528805101e1f043bb9061141e3f8450b47c398ce31d45ff87c318b1245e1a583a716c2044c1c58531071e245a45dc53117962f3c5eb8bb10f87101c2ba8fc48ddb0d2c37683a707521f0c6488c3718be31442778e248f87383c63284ef1c2d1bb61a5808503660e8c5b08fed02261bb4345868d1bba31043e18e5f025247b438c9049100e0d5c34f827b150d1bb633f85b70bd61bb430a838b0a620e3c48b88ba8beb33442fa4e9ba47e0f3a715cc9117a917d60f3847707ca17d470cc5cf1c1b174c705c2f5123117d616381e708ee007414785f4985b324474d8c2d251638aa689cc411a2638622fac44d03ce11dc0118027003a05142fa82f9092a0b0c04c80cf05f2026404282c70586383411592d5074e4c2419a8e0b188238ac648928b1859382e7058e9b9922344c508928b1411344e0948d1303d53a1e6488bcd25162f1a70cca132516282a706c85f04520ea47064df181ca1b9a42fc2c70586088c984838f1172382c42f8c911be2287242fcc9113c204a442f45f58bea33461798b138cca127a4b5cb13079d17d60f3847707ca0b1c2fa82f91d1225a62e789198cbe127a48bc917034e334448c89691d0e25aa4a8c4ed1c31245e0d38cd11be2245c48ad26f1a9122ee0d3853719a2254445d89149d13396c23b47c98f7e1f22743c2372515396e00e828e8beb079c23b802703a2085410e81ff07460e940d9801d028a0f941f1844d05be021417a84950ba617d4345868d1bbb324461b87c39bba47b450887c31435377638c8715100e1efc8e586a318b917d63458c4117b61a3472d86671cbe37742fa92969cbf284c51187c38f86472a72dd12d2492382a0f3c87503cd384e2768e12908321040d74e3d8042031416e4b9d809a0be243ac45d08c22e744a780a103f607e42ab81111c7a006c43a813505ba3966064824c9c7b386c0a182411c412e76230845d129e028422681b3038606fc71082dd1c360c2417c826d009a0a1c71e9339099a48f41158c911c522e74725c5931c8740f43524e3d9c522e9271dd03d0b2538a68ef905d21a93886010825d22220be24a7c0a10586071490d81f90aae04440c086810d12253c1d392d50432093402f8195878a06541c341e783ce) (q (ReplayFast.packedGroup 6 0x113420284910fbe050c706845d140e07142ab84eb0d120e9c18982d70036008404b80cf07761f9269cc74d0fc23f241a947e58d4e30dc6218c2b167216647b386910fc91f7e2488405089a1f7a52ec56b0fa51f7e6208adb18861a9c318856b0f5a4b1c3ef866b0c4512462028a5d1a6612444d88a27144a159c353863111631acc3bd88b10eaa201c744826d1fcd34ce0e285570d0a1a24697d0390ba5347e34d83868923101409484910ade2f6c55e86a70c621fe43db8c399a9e2f2a248c40514022be411b812918ee15bc35386310d661fe438e87b703ca12442864c338d0e173a122c0f5066603241224a5d94ba31dc52e8c71089a30fa52eca5d028611742028c391c1a30cc51241e783ce3faa664c27f066e42fa61cca5d0286101422e844d187230fe2b38c909873383450e8c33838a155c34483a706260b5c00d8021012e4b540fb811d185b159c4814acd9ece47647f54097812e07e479b81fa94bb29745008c7694bb10142b7844d1402324409486a70ade2bbc318877b0f66353c6274a018ade253a4f9c22b079d23ee02580a8916328843f3c68f0d411e8613f8677866e0d4231cc3e325d9188647d86b28b93184474486090cce332483f449189d606cc2ab448d8c5a19da233c029003a30fa0cac0f90665050e202844d1a5e30e424881950ad6050c2338a04828734bc6998d1f132a050a233c6b1134e27cc500827f1ece1f8c3f387d70e7e172424682ec832b159c24841439a7207140fc80cd0196119c813855703f641341348681028606040ca4491880a34bc61c8621092231042268c910d4e347c5008677177e34e40e281f90d6603341158777079a0ea482644918c4210146978c3918822654458844d0d4e32446008ad70cee021c6ee92150d661fe461986390e7e1e8430482ed0922185413a8a5c959748ac359486190c218d43198acc90c32bb431b8c168cef18c43178aca8c4310146978c39132a22c4226867710c231dc46f8c9111e6188450d85950b3618e40e28e3b18d1218633b84051a5e30e468f844d1d5630b44308a189d5707140fd811d120530b62268c91185938ee30786810aad19de202894f1a5e30e463b844d192219da697c025004e34ba6e7c7f90f42124261ccd33187200a461fc3e510b930e62388e23204d253e094890290bf159c61f440590be1174202894f187230fe2b58a069873159c2024c198096029242fc85f080a2fee2b3856b0ad227ca5ecc2372211288e11b83ce940709ec52d4903a552373a480c62f13f9237e317862d183122e62988f0c880b051416388b9080a217c7068f7f12022f0c61f8c03140a237c61c8237200a2f9c2698e3b20e924062268901180a377461d49018d4e1134603862f1bba23cc33592c71405101645c82c7028a217c7558903183e288c09489011c1a2f64802823717f60fc426984050a21408e09492a91f95240e0a288b91d56217c4818a24a00b185c2e785d507ca0a1c0154903858e3dfc48181b317b604a46398ec78d1e3a8a481ce0d0aae1a141f1890312da00aa755c8b9028a217c2268f7f1d5618bc7638ddd14413b1e0948ec69d573dfc42f8eab18453dfe2d286110b9d3aae4fe8c1d0d1e04a435188050f62353c6064e898b4a18442e84e0d8a0207342ab4dff896e11c2689c08505f1143e3a987550f6e1acc339850e9927324c28748b9889a344c45c4ddd8c5e245a33bc6a70252306c31786769a27051442f844d1a2621866488a25025231dc95486a3100a1d3464988609a27051442f844d1a2631b462689511431344e616812918e21a9c95486a10d4618bc4028c0909da2182616c9f70c5e3aaa458c3dd097e11c243ac689074d21863d8850d0a1604a44308a1907ee27e2430c7e10d4e3d9c3e9862f13ed217e0e285570a020f8c16384710182032c813809b03f607e409a824c907318b43e94833866e13c48024831a0c2281a3dcc38f034d1c5635385990c5a1bb681185c483cf0cdc9964145828a1bb477e86ed028a02840f3844d11ca2414706890a8ddb21d40a2c1e7028a1bb445b88a710aa34948f391d48ddb219c040807f23da1c5486283a19a4a22c20a2c831028a0e8425b849508ee0f944b443a1828a20c4376847707ca3dfa0a2c831028a12dc24a8cd1107105160a28099093d0516419883100460b0c0f3808100fe11343768477019e0f8c1f2814507520e841dd868b0d1a377443087b911c1051623b8027003a051401182c3019e1134616885f045130b61d3833500fe11341158c2d1a2520e61638e8905f120ce41883a503ce020403f844d0dda11dc1f183e50d161a346ee890490630b1c0f3808100fe11846ff81cd1072027c0158831104e20cc09481e920ae353a41cc8391bfd40ae25b851509f613e423b4fa5900a1f047f048c7918e11347d2902aa07b1d741a98337160540ae463844d18ee1a9440287c118ae3f846324fbb918e16dc0118fbb058e3f0c99c8fe92003146c09b84e10a6d3f2e45d86a29f9319e43114fc39fd214527dec133005516de4638e170b6d3a1e3538e1b91e61dec33591ce9c331a4c5a04e17858e008c7dd8fe90a36145470b85370262386270bc4e10c2e127c5cec2f50ba916de16388c700463eec7f488c70586386c7dd8e170a2a008c2268b9d004e0d2c23b83a70196137426183a9078a3ef429b849f05e6) (ReplayFast.packedGroup 6 0x157c5a145b783d216dc23a83e30286172431686a71a7222026f0c569165934e62af8569182917260f485b70b92050a61fc4d30b19172623a83e30a3604741f28473098612dc81886a70b9222043178c3f1c363dfc60d4c3f9f9609b42e98c3e8b930f8c1f2844d1a721a3434786930d1643441a185c9169d16de6f0814303d216dc7158a031f3e157c7f38e869f3f1664316855f15d63e7c7f3c69118913e7e13f8ffe9c57050c7cf8e2b1f753e7e71586a70c5a1dec40390491fcd3bf62af89929bc307a42db8de102863eec0f485b71bc21a9c226890118be2bc4318875b0f7e3f846284ec78d1e1a446294de19bc238ac77e855f18bd3a1e2269339096e11dc1f18d389c57157c50b4ded8b621a6c5984de18abe240462f4d398d62146c08e86a31a722012598c2a90c1d16de2db856b140711346484953819607422dbc1e92062050c2db847308ea15ac1f283e312a6280a55cc23712d5280e2268e2a92a715ac26184b7089a17242e9826d0a360474743862f1c363f2a2dbc1d90286254c2b585b692a715ac22689011f3e2f52480c46708ee03345984883a09242a41aa4761823a4aca0f4c14309f2155c0d98d0b03d21d8488d8a2717ba1a9c85e871d1c1a1aca428c08723a51d860a184f91a16155c6f6845d08c207a442888cb0ec121464288d0b17ba289c27c851b023a155c0d986a71ba61c74359863115f12146685856b144d07a6501814309f2155c68581e91106118422e885109f2146c08e8f7f1a1615ac480880522de1a8a480c74d06ae26c4458c2751335220e0a18d0b21bd07a635381e9028613e4440c51b023a20a2116c66f12a507a6501814311623dfc27c851b023a342c2ab8ded08ba11e40e581b30c62378448089a1155a22044418ab920ea2014405880d0e2e1e443e781e903ca021406a822d093e13342728ab30b1a033c2bc842d05f646b26f0c631028613e468585571162280c7bf851b023a06cc48089b10c623b1c57949018286342c6f048b19406458c0a18d0b12021a9c458516f8d1e28828b1c14309f2155c50181b30d4e458c8b78f7f0d4e1dec403907517ad45be3fc871b09f242f28b1c62f177618bc0a18f7f1c3613e42ab81b323ae42f270dc68f1839280e0a18e1b1406342c5134a038ad6280a50dd01f0c11280e0a18d0b1406386c8b78a1b17ba13e42ab81b30c5a458a8b7ce1b18e1458e35387f9046e1c6c85481e49c37050c70d844d22c63aa43f08f66a2d3166c3ef51639a16287270dc56b1c35456685483569c37280c70d4e3b8c5a38ea70dc44d1c3544ae3188af09fcf3f9c13f89b09bdb37b4270851b0092127a501ca03028613e42ab8d0b22561174230885189f215ac3b08017015a37b4428512b9406050c68588c6a23715ac2b489fa9407280c0a1510d8a5e145a87fc4c30ccd27de2b4856b13ed43367f58b4c93b715a42b589da9407342c8668bbb13d22f542b88a030e29433627c85570366342c86690df8ad215ac4fe50d18ad2306a866c44d192230fc35387f90e36287485ecdd32153047428d507f89f21b26026851a82871b240a18c40a0bb30c42b18c069c4718bc3168c009663388c16b49ff8abe2cc2419c55f15a91b1e2af856b13fd0e262af8832828b1b1c34f4143828641740a284b708ee0f941c4414582861b2482e907f18861a9c3648143206230c42af814508ce2b6c23b8631098617243f38c3ca0ff40c423984b70986172462186a71862301c61e855f0c5e1f9a82ec6c902864174618844d0abe18b4353907d8ff21f147f08c2aa0e718b493092d8a0bb1b2461b49f3863a27ca821c6350fa5315662a8fe118c53e9613f827b1459245e7d2869e8f5f0ab430746c9922e1ebc0a186c92062410c233847508ee137426185c9019a159c2268c6518ee28946398bdb0d1e240c351811d100a203c3e08777239606cc0fb84912099410e6378f438ace319457b8c770d5218d482146c98286245c2b3802320623d0c0a2847308ea12dc2618029004e1724802856718ca31dc6108c7317fa13bc3649074a0af199499c4f438286245c3d78c6f20ae319463b8a250ace13bc7a150578ace319461086a909de18cc1fb929a943726bc7558a1a987f18bc3168c1a922f1ebc0a18c3f20ae119c23b9031098611d426e85c9019a11342b3905d15f231d43188916a0bb159c226905d1d0e13bc353844d0c622bcc55e89b10b361a3c48186a3023a20143e087fb23960d3c0d9904d03ee0ea41159266a0bb1a9c5758c610c621f9a82bcc3f0d4e050c0118567028a11d40148027200a415c6118bff18ce18bc1f884ef2535415e2b381450f5e050c82b86a7206211342398475096e130c1f285c90ba609b482e86c58c5e1b1282ecc1d20ea20143e08fe11819415e35381432062285c82b8473182a12dc261862f0b921a843478c60a0af050c77e4f1b866e3c6a82ac3f7244530fe61f844d0ace3d342b38e1b99221a9c57886311c35410e13f86c49e6f138499c4c3f828630fc2b38144987f113461f8f369f9304944814f3798be306c27790090aea31423d7ca01028611343d74eab84fe1c523d7c12918ce1ebc62c4e3b8c622ada706c62f1845377613a8a6e8a234a9c28847e584f628ca3efc4070d46202c3ee85e0892308ac8f54405866e1a5c3614143880a12443ef81431a66281a0a1c4911882))))) (q (q (q (ReplayFast.packedGroup 6 0x49ba979c455255b1de436d4e1f8fb2387a915c0e50602421a78dc6931e350f062b383c124553ff634f8ffd25594bc63dd8802a3e700948f952ed813a07f22fac3370be91f9613f87e4a5d3159c2af8c30a5b706cc0fb5245a48a05b4012834b1c353fee13a83211ff54b6613f832105d527fe2b389fe9067159c41952b784f64ada464c1c51192480a96ac3f50bb14b1e48087faa56f19dc95b92aca57b1aa43538ae69fab3f5495652a98d521a9c62d52a7830a06240fb4859898618e423b44db89b62162430c27f2591123624688609f5b0f842104dd187e23ebc7d6847f1ba1474634891d0a53f032c2745281822e05b27a3c55f1e8e151293cc4c108e549de3df8546a40308ec96151e38d521a9c608504789e215d4823516f84ea29f2615d0ed181a49dc61550a98a1a45bc961507da42a156a697d233074d09869008d2f04c134ce3538c769a5f07146998d2f0d12156c2338fb3898211c2715c69120f640ea60fc3f120752b160d990a884c34804562826118cd2ca619b905a84c3098476091e3183e3eca562d201158a09847608e2b230a36fa562d20116522b127fac6b50efa0ff2594c2611d821aa47fa8b290ff2400483e87c516a6113c7f08b4096531aa4594507d8d5240045964ff5a0fa34e41a184ef0d521fe43e28d2f036643b47fa8c56a0fb34e41a186a90ff21f1469781b321da3032562d27904c22b143548ec11882113c83e527984c2301a82ec23b079d3b062b3905c8f6b13bc227879f87e2134c285848f0f3e1ed2594cb290d263b02594cb290c6e18bc54e4ec189de0cdc35188050e9a1fec1a885951d812ca659486311525494e38886bc958b2b1431b862f15b12b166018631158934be9298d2e814f07dc0fd80e9014d49de2778ff4a48f169492351858d4e4612937d1e10eaa0d4433a866f0d4138ae715862f0c622b22617c6a90d4e30ba59ac6930d1e2cd2933c5ab0511498619b869306bd494e34385ab1c35494619083caa403480469981c5236a490691b8584a47f2f2c5d8906917ad48de25d845d092d0b367e98ed50b123f5a010c021059a033a900c2610afa48040a1913a969f1a4c3478b4ea40315f4900522d82d60e0242ec029003a16a442e520184c2050c24e8497013a197c2e785ab0b523754900522ba1da15d47a35229a2c6145290ac4c10b09484e8f383a7043207da902d1eb074d48068f5802b23e7070470d51eb86920d2c01551e98d462c3e3498691161d479e0fb81fb01d209328f1c6a90d4e318a8f0c80f23c547662b4855f16453ee67dc849ca3af0c2416b426184c246ee27c8d0b038a23262ad84c1236a1612130d1bb04c2232469ccd390c5e18c45684d3995ee18dc610426184c2475c69c8c670d523ece6118c770eb6113c3df8fb2a3af46ec46451cd8aea3d1c7f0426184c21a9c8dd88c91a7236fa463c8070d4909868dd91851efe231c13050af80aa42ba60fcc1f0c5e18c45674c1f95ea18dc60f51c7826e40e6297851c9c572b9c31b8c10920313ac33d8f249193125c24e865f0b9e175434286871c5640e2130c26112021a82130c49709c2232413051bf84ea0d42619c60b0c0e131c20c4261892e098432f8c3284c3125c24e865f013a173c2ea86850cfe40e40e08260a377008c260882d0b0646d6064904d844e41328d6c11d25713c96792851aa34f06cc2a551a38e9e19da8c2c6a918c945be08e90a9845607da802c2750ced400634986a09f871f4c7ddc771079d3ec611b8dd303d53d3617083569d4715ac2b489f89c8b1a4c5a94c558a36047441448c78d1e31ca414c8290cd219d495c48819ffe201433c92bc845b19bc7ea4023845a231c0118e45110224042268c6d18c6307c31986a918a9220672288c7004608b46328023045a240423a83e302861aa46108c6f0c662202722c22d118e008c0a18e4518ed35e67d88fc1084e35e2722c47507ca174c13683e318bb146c08e88bb91761a92480c5690abe3042463c143045a31747228023120238944634e45828608b462e9185200131764808023045a3172712c56b0abe284a62ec44d18ca3834354855f1c4931563ad87bf18a924061168c5d1201383657b863518dd08b6011814318ee13e42ab8d0b144a2f6c0d984f9215215ac4798ea3045a1c626e9c7190e3a4124359867506a531a614382850055304e2ea8a038cc20be2479c56b1ba5237e27885448b6f15a42af8c0e83d3054c722402383d216dc5018c1308ea0f8c00e8027005211cc25b80c1004640c40a1844d1f7638347e1851b026e3d3446f916f192223cc2cd8c689827157c2b48c129e9b04dc80285369c1b07a42db844d142a3d342db81e9140611d450a83e507c6050c22685d304da146c08e8e0d0d4e1dec479904925b545be29b861521261122501c14303d2280c7dd916f230b13ec23b84dd267145be5018fbb20034ce40a190012055458e28d90bd826e14da7ddc5b703d23eea81bc27f15953eee226890118e232442af8c66989f1a6c2d8868a940716dc0f48c4f142a280a7d9cfe118b1385e13f827b146103ae02480eb0145313e0f485b7142a050c7dd8c4e942b157c2b58a1498bb385c0a14c4f8b6e07a4353844d12023174577855f0c621d6c3df8fe1189d3e7e034817e96631a143408b309d0f027424f4e2b83e2146a70dd037074d2d0e0668fb28b93) (ReplayFast.packedGroup 6 0x25829c2cd491e720aec7865305a60a00829c1c38303220e2a9c0c317055d0ef687b83bca6ff0c6c329537d8ba616ac16d52858a4a4a129bdcba707562d529add35b072d0ef62e985ab260a0ef416d535da5d246145798d391b7e3fea982c5a721ee174a95ed20b04ba4d728c5c461092d40de236920a9ec3197c24b4403a57a100a1ded37b0b4e16ac9be809b01420ef47e084939baa00aa1dec0a126f6169c04283bd04da124a35bd18b25fe199a1ded37d26f6169c2d5867f0d0e3dfc0508475013602546a282f3252e0b7471e80c9019a0bec18a83130056160c274841b0a6240dc35b838f1ec20ef2813c26d0cbe14c45a34fc18a02070c8138fb30ab52d1e7e08b46a04f15542ab84710386409a5a3cb471d7e310a249d30509254df62d4937b85ea174a7e0c3391f814cf60df8556a60b4c14760933d18ce4aec62187b518ed4c16760866f230a4aec35083391de92d1e99e8b472575124e76092bb260a124a541d3170266070408d81f70316484a435c0ad1dbe21aa114c5dd150505960de83bb04820594114537994be134c53553778d364d4c3455375980e18bc62047e797d62ff45fc85670d4e18c43f38bfea6e728fc52583ab14b546d68ef8b629dbf46d46878edf1dad3fee6118bdd15163fec633533584ea4aea91fd335247d4dc613a936f86420ba29b6c321057d4dae13a82bea6d309d486a5367870e4d9608b868aa6c729cc2ec8a7ca6c302fc05e83c2a6bf1a9440687cf04ea4ccc2c684d314d940de81b838b072e044c953535d8c960b527a1d32d1e854d4e1a29352a6af2b6c9ab84ed15c52bce5558af915e634e435593330fcd4d6e1c7935982c606a27b0c2131ec14d5e5558af915ee2bcc19c8f1ca6ab1954905532d95d615d45714f4395862b8c5688af309a63d0a8dad32d23694d4e1a3802aa69f303462c933718ad4d3653b8a8b23a229f218cc319055d4cf65f58bfd17fe2f8c2b3862f24dd399602b8e649cab4cf472a8bdc89273afc63b8bff1a66124a9a4c23b268715a499f4f3b9e1e352c79d8e4f0fee3ae21decf391f0e3e0c7868eeb1ef23e447c684a701ca020c1de533f89a6164a99ecbdd16c62eec5ed86ab0ad24cde31786a0a66b2f2c2ba8bce9deb18bc5d246b79fb23bd47a98fcd1f8a3c9c6be8fd1095e177415b86b6892718bc2698492a667159c2b48c068d6f037435b47b58c5e1ed21dec5dd07794cb615e82b71a39333e66788f0a1b72a2c5398a8514fa24b4092868f21b54c966a68f3d26470aec78853179fd200ac0998516a60b3afc97bcbff07e2310a95ecbb117760fc45e252bb9702308c93bc3391d7d38a67148ba6a48b028424d522d9a92261c6e551f38d120e0a201cbdd17ae2f145e7840320e946ee4bd857512e946d677d8edf1a6144ae08781110d1542a606080cb049940de1a383829ffb01e4121807a9e7f090c79f4cbd84320f0a404c531197a35fc4048dd89f832dc45c08b4717112d162d38b449e87101c7e04e57880e3dea5a3c4d3168d39563478bd69c8b017406183c30701387e3488c0c99b31a4453b4cc98a02155a631c3972459311e763869e968f0fc47d74b458caa173a59dc4ef0ac207a259bce5719b210a472a4af5838a156a574c6810a291ade21486b695bb11343114979817e02f41e248c982a639321c4c69b0c0d09863538c4083d349dc3ad402184c20084637802104c207a42af83892376317a1c4c5670042098461b41e983d21a9c010826122563d2462843498ace30da0f4d323004300840f4834907120d0c19a86890a36047472292b887130d240f480210d124c4c57a8d331c3e318c2af8f42869300841a1931703d239141a48e1f15ee461431a903716a50d262b38b3719922b620f4c1e900420d0c70f83490abe2cec5a28aea8693387c0f4862d00420d0c19a90a915ba18b4353886083d3166431686a700420d0c0f48a9f15c21a64464838915d107a698b862d0d4e00841a18349066a1a24130827f11061dec2af8e1f188e2d1c8fb82910a3604dc4bc9245072207a270fc8c9004108b611685c4994f16bc653473f838a0e9a010ce1f00423ff439f51598c6a3d0a7fec55f260a2bda70fc0210e7e18b42af86a915ce18b497b4ae79e922b8a56ec6a91e92400454b4a2f81c61b9a04bce1f0b89008639f8261004246ec04b8ffd15ce2b742cc8691226228ba7fec261004246ec04b873f04fe319462485990d223ffa5a2c63504fe3ff459d8cc9168942a659d9305257a1a827a1c27f0ef63aae82491588e7f3aac2af86a9262e4c4c39f81b30abe1aa4989875b0f7e43b462c473f874e2f7457c83a90d661ddc39f90651a1a261404292ba9d574c5c8dd8c669c1b18b47fe4b3b8d221a4c59d4c918c2a14da04bc62d1c19008698b8021230a025c7a1862d26192b362268544812f4ba456d8eab1881008698b82610042159c04b8af71c1a4bda04bd3170042159c0e286a70c5a1dec64887b3089a156c69584eb0ae642a2010c1c51c36006c1d391f315b631045668b3907763aac2b48c07012e008422e84dd092d2b3662081c506b234bc8da8559089a2b3298bd31726470984638531b889a125a98bcaf918864c4c69985670d661cfc5ee931325b22a2a464c68911914c5639c8770a62718d43168af4a6230e8c1c5530d8ace36fa985c0e509b14c1631a92f784fe)) (q (ReplayFast.packedGroup 6 0x100c0c288cb0326050c63486e3050a0a1c16e80cd093a127c32f85cf0b523c8401581c3025e07ea371c5a712d1064e0c2817308060b7c1de86e305f24a5c13687b50a62064c0d98e288f6b100c1de86e3252e06140b982df059630142988193038a1ed2371c40305e249e21e0d37b17b906160b9840305be0ef40c2814318d20a1c14283c1252e127424f84b70a62064c4b485a90b4e3c8471e91f88927491433390ff0c4e44b21e0c185077a2c4a0cfc4dd259d050e0b9840305be0ef4165853109260a1c1428143252e064c662819e832707640fd81f921e6064c9c2922c833f06cc0e281c10afa00ac01188c1015a230c1e088c4828719940cf81432489124e201832b0ba9050e0a1882d21e50cae32f9338830b100c1de818518d20a14195917d24d60b7405f80cd062a1b8a195c3bd0806061463490270a620ef4201818518d20a14143826d02e60b7c94b926b0caa124c6e58f0d1e72015c17e832a892743cc40490370386124a404cc47100a3b0485246e389d2199a0c2c17308060b7c1de853118260a1c0c28dcb033e3ce494b8f0d00ae0bf47c7832b81ae076432f86551f0e3db47c884a90076122467e8d5f104235243718ffd0e8e3adc117832a833f19847c7418588060ef41c790f30686070494b83a3030a173c33f85a9071601740cf4185877a100c87982df02e60b2c2988c13050e0a140e28ec1239a15f440483a3252e0b0c8c281b3071e0d0c13681d90b9a197c32a8dd522ee061420f83e10182150c6f189870d1a4d3c9a6926f0aea35c430e8c64930f3d5c6c08f2b1bb60aec4c3418587ce132c3408f3f071606140fe480983b2198433290110b9e16a420e8808a4f319842ea5263878e0f1410c81f8a47f16ac2e951cda4f2050a8bbc02b03824812634c2f90ba60cbc2d585a705b9067e63483430ba60b1c94b86850cfe067c01581c122c704bc897419f868604d4027819f031a4c440fa502b9dee35fc15c8f289e870be419782dc998b16a44b447018e0233ec98e8cc48f3f101c62c427984f24352201cf7f08060ef47a1879f004242c469c902b22ee2be2815cd39004242c4815916315a145de5458c23174e09d42b49020a05740ac8b1c5691b7d42c635586a717493d0e1de85a70b9e24647a14ffb8abe47327a1c5a70b9e174c20183bd0cbe195490590f5245e04ec83f851b03f607f427581b3105a08ac9a68f431ff61a94401880f0f761ddc874923ea0574cd45364f558d521aac5cb4e3f89f6146a6ecc6370c622df23cfc49d093e119c8158fb909f2458a201c4030f3e00846998c7715f2310c5458ba70c62159c9574c058ace15a4602479fa2fa100c8bb8bff18862be46118e3f0c6e1e7c22693548f3f134c2b3879f091e19cc8584b47a5f2199a2c1c583105a1f9e11383a688073dfc5a3840300421f9c1de92630a623d546ec82e121b63bda87fc4dd21fd2d1e20180210d4a20143a6861124c64df413690d506a22e945c48b910cea2d1a931c02126ad43ce0fc90f303f5100e201917ca36b159c2c94403880645de1de891888074d54352880f0eee20143af83bd08064bdc8bc9177009a43d28bcc5a70ba545de0fe81fb045606cc0e291b523be2aac8748a4a8807184422686a5101e1ddc40687cf100a1f042d383bd08d63b0420185d321ea01340fe81fb045606cc9ac935b21d24cfc5304e5588e22e862d485ce8fcf3dfc3f383bd093a1a9472a938b245e00848bc88050e9a1754136929121aa2e8429892629cab1f9c1de8663093d2d1e2b386311e912bce332849a8fcf0ccc9c5872f063a0ef47bf938d1caa2d1c90887e7045634e41e78777266647823f3c02103f207f4086811d03ae15542b98af30fce4d7c45d4b47a7160084199938d1efe45dc9ae86a5100a1d345798d390fce2d1c2b9935f257649bc86a856d17112d1e01085550d0a14c42e9826d168d39569c58f7f00423952664c1c319914e36233847086670334199538b8b4e19842e7538986120b529aec61126b94a7e05e929ea70f08740b5472f81921cba8bbc0f922ed45e697c9178a6b7301c8e58c14a6b32b6c8e58aea8667030419951c18076357a86dc25d05b53d3e6a48f0d1e720aec86d4f23843a044c0b44dfd804a47026f1cdd71afa3ed467e8fd09ae33c8c6b882bb1e9d337e23a85a90ba51ed63da8c42999b337c6fe8ccd02f2378a3b5c6410fe21daa982c0ff02b14bde233846e9c7f4bdc6114cdfa60a337c0bd8e3ea60b05d40bb8d068f6b31dc5ff8c230f6a319a953c31305b942963a687b121aa2e245cb8b71214a2e028c8c3e308dd21ae1c3919107050ef61de90f71a8a174c2ea86850b5216ac28d8137027604cc33083970056017c4354e859fd248a25cec4f924510ef61de9305173a3a1429892a68e9f1d3c1a852a7a60a2e74330865f03de07cc6a292a71a92245479c82f51dd60af453052a781360e5c1c792a706860bd416385d30d0a16a408d84929d0b197c1de93051efe4e242e985a90b5614c404d8d451d0a232c01582f3252e4d6448a8edf14bd4d661cb812f26b53a1604d82df1a8a4d646a48eb71f0e245402980db270e07c474286610caa4a5c04082011e723e4476f83010952421a9c3ceb7270e35229accd45072e0e3c9ac811d025e00ac61688c0a6b34d640d4805d00554e261de82f526094e1e0d88e1502f6) (q (ReplayFast.packedGroup 6 0x9f486a48498aca1f4a02ec05d240a044c01548378bba3df2413c2fd19dd200616882c300411d2610a80f721551bae02986ea8c27099c158432981ca0ca426c87ab0e9117fe018810103b6036c0dc85ff00d9099613284211f5a00a41b782b08b2303cc02d8227224114ae18880ce891712ac1ec840c84d7040410081b8849f0b6416a826b0c55069e1089154829b211c8db8800818f03b425b8495014a007423740c5a0961dc2061c75d254a353a056c0dd00dd01462b9858e802f069c0a680171212239c0638fef101e1ddc402874d015a1a4402f805d00a2093c0b9819d0346228c467887b11fa14bc45e88e30ace253c43280c306864c641c58ccf11e20ea42c88e85079608bc18f884c818702b446780c501860f0c4578d8521aa184c13d88f6849f053448488e7072e031a028c1a7029a005c48488e7018e0e5c06381a3033a05cc7f788050e9a02b406280c300be017402888371146233c43d852f117a238c2b3894f10ca093c6679319078622bc1c590d50d0e09b413d8f4e849f3fbc40287b11a9e04ac09084ed0ace20343e788030f76202c39a86910b223a142c6852b0a5208bc2528801081232a437e8299063e1ae413782be834f0d640a6890911ce0e3c063c0c711463fbc402874d0d22017c02e805b066e22f433b92b904da04746ef8849034e08ac4b5831d1dbe21ea063c0c500be01747228343070d005e00b805d00b6031c0d4822b121202b446788e700c2016c3488fef101a1f3c2458ccf244a093c471448b8b1e3a142af88e3244a23c2063c0c30176017402d8849049a333200bc14d003e005c08e848b104e212409e890911ce031c061858500ba1a443a18fef115e203468587cf199e23c498f8e630abe05e42c7482791ce047402f805d026e2194484869125723fbc19a8337101e228c3bb838b1d7a22f2245c8e7023a238c6a787b7101a239c7f78908829b24240a688bc849f159c74d8592829b0534667814d049e08dc245424f829a093c2b5814d09171a3435188050ebe15cc45a8864849f1a34351880f0eee0f3c40687cf0b26039402883cd05fe084c25386810ae6201438b875f104e1f443678557036602b402d86e71506093c43291d311e6048c01b848b00da31e43504a838d0215cc901868d0d46203c3bb83cd079e0bfc10984a701ca014440287170ebe209c05c876715060eac4574a8385fe084c8ef83b6904f475441347b98ad21f4a0a6c14d018e030c47387b90b0a22f41ac868d0d46203c3bb805f00ba016c54183cd079608ac18e8f3b06d63c546ad87f71ca52a0e34686a3101a1f3c46088650b220d6440187bb100a1d7c0b988b511e213c48e8852b0412425c42686fd075a2a0a45ac681240622bc7a28556909b1a8c40687cf10061eec40287c10abe13c48e88fe10b1a14ac04084a3215d1ee645187b90d1a1a8c40687cf118202b40a6868100ba016c19b88cf2572213408e8d0911c516464078777101a1f3c11e8591116703941e7489981fe13d4295484d80ba016c29791ef049e21340d4833723591ee6473814d0d1a1a0402e805b113222cc19b87b9116a14bc8f7824f20e24ae23dcc6a3100a1ec402e805b1a9e3a1408e87b89a1338043dcc22b0f710e467278fdd1a95053647380bb0186093434680c700c2017c02e805b07221a6c47e88bd0b0a20dc424823b015a39047528ecd1a1225ac0a6840902ee0aec06e8ddb11750e4605d80c3049a031c1c888bd0b0a212411d8eb8a0971d7c7ab5037836a43b2813c65908913ff609492b2905704dc8864827904e3494901882a9f230cdc4624f5786720e727a7c5d311ed3d3629792249e570cfc1af4e9b899a111a742c5671f55396629792309c7b09b445d4e298d560ce43614de38e9a1aac19c89010d85376e0199287232d375619f83ab06bd3616030805f00ba1a6c20186870715360621785d29aeb0c5494693089ae3180418c4d5f8abe4a2a662c0a109391b1e2b386c68073035c01c418182160602411c307104532a602a90a298d308148d8470780aa1c1a60fc42b006a01b23fec1791b0a10a42f987fd0022000c8d442e585ca307a173ce9b0eb90b9635682e505ce3eea60fc7d30ef61dc48248f4d079d304e2b1877a80ef011403b4c0582521d72589c56d183d2a0e3869254930f32a44b4d04b0eb9232e871869e918b048c95c48c3861e49ca460c2370ad6163a404cd3b0c1d1ed66ba8d7e8c170dac34545ff8e1a1b42249c5ff0d15100e34d860a877b47ac24941858ad23d220a1cdd508060ef40c28c69050a050c1438e848dc70eac3a74193855e0e020c2c143080606140c98343065617542e782870b523754249cfe9150600aa195c5ab050a17420c9c18508060ef46ea85d50b9e0a1c14285a922ee0b0c93141859baa0ef420181430cc20be414382c71d09050e7bf8403077a050c0c2832b18d2064c14286e310110cae20183bd0656304c0c982f10926139412681bd043207ec1d3810f24ad06160a18403077a0614634828503261ed4404c2dd017e39623dac143030a169c2e783bd080631a46ea8287032642a4142865524161ed481b802b228233223dac19308de009c92b81fb03af08540eb41858286100c1de82cb18260a1c142807b05e24a5c0c281c503f6495c0138fc0830b0e5c0c2419383fa07e40869256830b14e47a74143877a) (ReplayFast.packedGroup 6 0x9966d18ca301b6365406593cf1b1a0af46c88d930cb236943838d990bee0992383c1ff060e12cc38385251b4208846c4924d010232a2383c707107a00349cb8412a79f368c65180db01924bf49448d990bae17c46d284b3279d4f7e7f98d88a7bb0d6466653db80c2493a9eccd870a4a36841548317044e0f129ebc60126394e569ca8d94a7ab0bfc1838d911b4a03e425e910ea7a74a5c6c753d182e6055c6cf82030346362a9e7d1ab1b2d4bde97b8d9ea74f129421493cf274a4e9a9e7c6cf0f0a4e5c20753a78852037c252805906164e74036817312ba362404093a70bae17c42078da50f124f341bc8d95060e082c85953cd855a00940b653a786164a4415993a71b194f2e25183d508a94f262218d9e905f0bf49e34591862e03cc9cd8d8b040601e42c88d97003636841e982af0a4a175c417815ca78f19646c853c5a75e3642007c20f00aa0d740af90b3218e1cb400782a682bf0024005815ea787361c1bc8d94a6cb04549b253c18b0a36829dfcd9b11ee36629dec17302f205a46c353a18a4a4e829ddd3931fc64ee62f88da2a76f10c46cf53b5844e16129d9c4391b3d4ec630d82dca75f19646d153ad80b603c406753ab873207640e741898312364a88bc2fd222e36429d4c4bd0b094d7692d84a5094e36649ae8da0886b0f7421a53a78572364c1b68d8ea74b00d46cb52999b260db46c34ddfa532377c6c852999b3e110c94c8d92a74719646d24ddf9bbe4df62c48da09bbf377c10182011b0e36247d7895c9bbf377c02c80830946038c37487971b3e4df4221807d1b2e02f4060918f18f9377e17d82fd0602363c6ef8da4a74305c46c3539f803600a46cf84390832030403c535f89624d7c6d0539d81be01ba9cdcd9f03424e661cb8d928fdb10946cb45ed8bda363c3f687890e464e5e2eb92969b9f0db46c94723885212cc3fa91050822373c6cd857b0e4636829cacccd27270d9c6c95391a03e36629c7c359271b0f1c6c4538b83fe081c9c3d18d1b41464e152881f212a00048c95385856e0aec6d18d8d194617b480a8d9c8bdb368c9bd8ca31b2617b46cf537f9b3e4df60d28d92a6f7039418282bb085234b29b3c6571b454d7e25285911b3918fe30d863ea1170004005908aa6bb086c2628584a6b74d6c6ca820b105a36229adc4c10c4e4dfa391c82d1b12082c1048d951b0e0c5c1bc87229b9f003418080e5094a016437886e70fe219042b483d907a631fc3178dcea6b30f4c6cb416f82de4d5e6c9934f8322367a7d7c18d1b2517b60d290328bcf17b42f34d77812a07f26b0cd771ac210a47d74d77884a109c6bb4e498d4e392274dc6350c662b426f2ce9b1bc94d365a68bd507562e7a9a5cabd15420eac55550c981b643224b8ce0f12e124d649a8123024a269a49ac9350252243a724c6a90d562e4a6a1ce491a8544d606f9135117946062529180a67f131c6b886010052108299ac4b50fa14a76069929ca63f13643d2879708a922f623d88bca63b131c210416182c2046a872d0e509b121ee323887aa6233bbc78882b91a992436486823b04662632486c929046e243297bc1a519dd4b3e0798076a5832e445a083ab17954aee7d28a54a56f18dc17652af8d562dc26b2c429084a359294cc0f12517069403e52798d224b02829cfeb20a63f92931c12310512f662b58bd8a4af13c42a34fc38ad61aac11b8fc29bd34d2c6f4423f8ad608fa3c3c8110f0e35ca1a6c029004e0d3292ac4eb0a3548b6353862f0ae21f4a913c62d256d488e01384ff1a13156c6848554a3f315ac4ee51f38d623b928f7c56b142d479e16391cd8056073490251b78b560a142e951b1867a047c1a950178aa2405a8d6c6330459056e07f815a84af094c12b8350a353287413d899a8b8f171c8cbc67906a13cae31a8f2aa3271b3c0355155841e4c12890c0df183d44360118554a1ff0b2c169828ca1e73c44728835d1ec9438e08e8cbaa15f0e0c1c3822326ce05aa656c55b195a1552795c27f04593c0691191fc9dcb09ec11648c38992230a76ec4651a551f9e11087e69a330a6c79545df9dba177c68c4edd9dba0aec15c8ee49dbb3b7415e8f00a0e31a442ba903e9d4b2a9c13d8a2a9d3741c474d8ea4a14b04340888556a147191c8d9507183c23a92825c46107cd40be34091f29a5b12cc6964fdd81a601ba7a7c20501c61bc26eac31505b91a5e34b829b1ba93c5625c841e9cd73bbc79e82b71e2136de2b787d29b5736ac0ef81db1b6d36ae6d581e11cd537a66f48d989d7b379c0ee8df69bd337e40ee8de89d4b36d40ed8da89d37077c7344e8584f609d454c4ddb8066376a729c0250279056608281589c9f44ac09e4e45820a06e2720d28d05a9380610f83a32331377e13185f1055d376e15e806a9b0b0f64255840e9ab700bc036439d867e0e72684c221039d1e0e112816e8dcb1e0c3724cef81e6464a667c217049933361318c7986220ab2541d1e7042e07da4aec113270d2426022902e91fb03bc12648f7897e0f7421048f1801a004c14948e791ce257411989e891cf08ec11b892491c712d4254858c8c8b12d4322488180aa015c1b1422d910219ac116488191021a7a3a2c0dd0e8a01ba467c575244d22f625184d8916b15ac96148afa53219ac33486ec91471a142ab855b07ca3eca43dc5ad0c0d21962368554909b)))) (q (q (ReplayFast.packedGroup 6 0x10ce219915e9ae312a42598d9d0ffe3662411c20f00aa0a7c36780090fa20c0c6c793b9252d00461078055053e05e441186cf0da61e1437d8157001200444178da5267e36649cb87f490470a7c4114007841e015414f8001000e000c01981571b1a1c1437f92910f1e175c3fa8d990c023694417c4a9060e42ca056c2bb0159016e03c84c1105e016c0789114905f13046b88da51bbe362c6cc8d970846133465184491e9e175c4174f4f87a6129402c829f2356103c0b981790f1e364c6c393a70f0625746c783691b120c146ca80811e9d377e6cc84a51b2e0a7c03c939b01ea328c8878d8f0bba46ac0b9824c9ae313042668079061e4eb4813415da736362c6d1815d26f9338618d883d80f20f123f8c18b218505762eb939b1b16377c6cd805b02ba1fc46d2882f8bba4f4a3f8c62725f105762608079019e05746c785dd0e0f0c546d2415d8a5601e67d78079107a36742158d9680f320f46ce829f00f2363c0ae84a71b42089411382210436361c6ca8d891b160d743838ca302f23fcc36ac5f30daa208a383c83d1b3a05742518d9b1ae236646cf8439203d05767d787071b1620f46ce829f00f2363c0ae8081000200246c4821d043e361c6ca817919c2467a0aecda300f2363c3f88da5105e1fc46d2883d1b3a0a7c0ae80791b1e07fc88982bb278d1fc641e8d9d053e01e46c7805703fe1fc4182924da1661b4c411cc1f1b2d1c1e41e8d9d053e057403c8d8f03fe4e6c10b82150432328c6c38d89249a3654040830306ba444c65482bb0fe210466c893a31b450a7e06f80e3082105762eb8d711b32057465193b31ae23664065841e82bb175c6b88d99107a367403c8d8f00ae07fc0ae92f7245e366c041925f0dcd057603c8d8f06060a7c14c8d950e0e208c0ae52f79b3e35c46cc9097886e368a847c42522e535c641e8d9d1ae2361c10b8d8b044a4df26b8c83d1b3a129403c8d8f03fe367c6b88d8b01c6423c2928da1044e08846ca8d89249a0c0c1ae8081195205cc0bc8ca3212e4a2e2218da2a12f02f403e508f907a36746b88d8b094a038c3fe8faf9946367c05e8da308864a2c6c94d71907a367425280791b1e4e6c10a821b0432328c6c48da11b2a037c2928812907b20f465192f71b2520f603c8d8f00ae07fc6d1883d1b2a0864111821f044e1c1c6c58d871b1249346d080db01023ebc8478d991ae2198c6c88d9705fa0aec01a90989ae312d42568da51ae2366a847c83d1b2a087c6c48081044e36841118d870e0e368c03c8d8f03fe12c42928e6527293ebe21184331b2e366401a8ce119ad20f66d1883d272935c61ee89aa907b20f46c382171b16036c10e8d89010208946d08da300f2363c15d80791b1e0c0c02b81ff0cae205c6d293350e8120f66d1883d0fe2195c6d2483d80f2363c6d1883d05764e5241ec0791b1e368c0ff8ec501ba4e52411d08d00e51c1e10c82231b1605e46c345919b4212c46cc84ad1b364edc80f444181c20374208cd8b2736328a0aec2190446087c6c593df1b0d01e66668dcf02ba02f46d1859100f109969c98d9480f309942088da51b0e02f406487071b3211042eb82af00364f2403c470781924e7c377c5f7055d05762088da51b0e328c3f886ef02ba367a377cd8b0432365410d8da1042a36240648263055e0ab484785d706b2369484b87030f8e208a0aec15d1b4a1046131908e82bb328c0bc93e502ba00cc9e78d8c82bb05e40ae93dd01b607fc208806b00124a4a208c7f100a605740ff80db27ba440c84c8d89060e087c6ca4265817a0324156801b0ddd057605e80c904ca361c208815d0e0e0ab400d8faf21251c1e1329298882309946c380bd019205cc2088ca32126006c6e782ac882309946c380c90fe236946c9883d06da340a132c0c90e0e0d641328ca302ba1fc40bc80691b4a362c41e82150436096c944924d1b4235c42eb8d99034e149425887050f1e1042383c0bd01920ab400d825b0e0e05cc8498ca30fe220f46d2470781920ab400d80bd02ba1bbe9bf909284cb09942eb80bd1b4617c42fb8da51b3211042c8c173279201f2220c4b31b2e0d649cd8d8b0dde367422085911b2a1c1c07093958cc63642377c4b307a6038c2128707081e36543c5821f044e17cc92681a71b410996064929482bb4a5c6d18ca300a607fc2eb85f10bee36946cc84b302ba361c111821d042e36546c48d8b060e020406d86ee82bb368c2f88da50bee36642598ca326b205746d08227043609929acc38f1b2509961328d8a82bb36642928da50bae07fc1ac815d0e0a1e3c9f0841300ce00340088ca9060e4e52847c0c927720aba41ecd8d057a4f123f8cd9f107a1fc46c5483d82e603240bc8d871b2620f49e68d8e907b032c0b993e71b4605e46c3908f1b32036c0ff805304463654183821d1b1202048598789107a14dc2119359081d423e21b8536907b175c2ee908f1b311fc69f38da300a6085c10a821b0432361c6c48da11b2a20f46c787f101ba037c32cc6591b211fc6183808103fe032c37888130fe214943218d990bae423a9f3d3e51b3d4f361b693cca7cb12cc25484af1b3236746cd93e38862407a41ec1791b16015441e80dd01be36446ce86631b454f862928410907b08646ca83070436368425a82151b1202040ff86f10fe24e5c3214265a7ba099232cc6631b39) (ReplayFast.packedGroup 6 0x154132801f004a01e430186e9102606dc38687970a4a0e646d082b505ba033c30d86271b360f6422c853b2059180e20b8d9902de361c00f8079094212940678d9d01e6496c6518f511b151806383825980b6363c0b78d8704b2180c6c884410c020d7431fc3131b29180e1848259882e366402d8d8f0bba05bc6c380fd003e01e412c860301a20a7c2fc80cf1b3a0d7425d84b71b2a36846cd910b0f0d180e0b78d8700b6363c300835d1b2a096441e4601882e3664259816f1b0e0824132808100aa1bc43c790d72112016c6c785dd01fa32a440f82a7270a004c1298d91081e363421180692022328a12cc4171b3212cc02d8d8f0bba05bc0d98d870412020402a826501fa31fc1ac8347023613ac2fc90d70de232a4863881f21121e3c2939385054e004c1298259081e1ccc03482c08bf3105c6cc816f1b0e03f400f807901a20a7c0678d9d097612dc6d08d7b1b35016e18885f9004a016c18b93930559016e6d1805b053e110432c405b8bae368c2f585f127ba105c6cc8da5096605bc6c382090102015413280fd004e006400f802500f21bc465490c70f1e05cc2928da11b3e0c443008d91224643841968d9d26ee328c7f491050a6a016c6cd460182de361c2eb8d951b4617c46d293dd00aa105c6cc84b30412099404090d70f8e06dc1cc863f1be906de0b78d870102082407e8265195205cc02a86e90e1a31a40db8d8b03b2092220bc16f1b0e105c3008d8f06ba36541ac8079246518069ee84168bf70d746aa8d948877493c6ca44219b2e307c651441782de361c02a8265004e108425084c5097e12e46d08d9b1b3a0844041829f0de21eac20b841d084622f46cb4417884213146d0816f1b0e128410884b91b3a0a7c07e8265097e366c0418d9f195205cc20b85368843009c6ef8418846b08d403740ad857602b411ac005054105be11a8707046a05bc186c3091b2105be0b78d8f062208d20b7c235017e00640b782bb270a328c6cc843b1b4505be013816f095212cc6ce8d990866368a0b7c05708820c3411a81131b12020413290d70e8e0c4c6ca816f19464e6c40b8d8a82df0c340898d890102099411a80cd004e01e42108d990bba207c1ac816e8843108420c85d70846444a186c235019a02fc0898d89003e01e41068201041636846c58d9520324e6c18683171b4a328c6c88d8f0bce36649bd8d9d0fe2367a2f3c07927b5124e6cd85d711ed0de63f68d2d194508d611a8d9500f20f141b48d92856b128407e8025098e13242618d991b42366c2a08d7307b20ad211ac3791b1e015c0898d890102045413280250752082c11a83710926128426384c909861bc46cc8da11b361e6c2a083d90c061162249c235022e045424985e71b45124e11a81130752045401284931b36189c22b4493804e08d4249931d1b320dc40898d890102099410583791b1e015c2fd86f10f360f6432980790c36463c22c4493846a0dc40898d890102099410583791b1e015c0138115022e17ec378879b075200946d086011b36150422b861b08b20f6424946018c4e155c23b45fb8bf636842588493a63a36621b8c01f00f2034414f80cf097a367211ac1131b12082c1d483791b1e045413280fd003e009403c8da506e2034414f80cf1b3a12e425d8d991b4217746cf82350fde191211ac29f1b3a12ec6d084b71b36150438881b903b208d469a8d8a86e3369424981131b120204132820b06f2363c02b86010de21e6c86b87c7004e0dc46d087130bba36646d188f70866366c6ce8541204d1c4e1d481150226099401286458c8a180e30d845686e31804013916d1b32364c1b8934f0f050dc61bc8d8f0bba015c0898d890102099410590d721120ea408b8115003200941ac8371054e207c3458253270a4c246c68d910b4e43fc9354601896612bc9df44939b4a0de46c78057022601e42498601094212d49e046018c36175c6d28d890416020413292b08bf701e42c2449382260ea408a802508af0e9c16e43799b9e0de21bfc5fb0c061a2a15ac45907324ec2132c2fb004a115c156837f1b4a09946cc82b508ae03f403c8359068e18042eb864f0926045c2808d870b0e36846bd86271b35180622b82fb0bf30094157437f88ae0bec01282ad060e17e46ca426588ae0dfc1328457004e0c1c9eb8da48bf34e4c22b437f88ae0bec1bcc02505590ad622b82fb004a0ab422b82b51b4a0c1c13242b588ae0bec07e80250bf212f426384c9098636746cc8da11b36180415a83590fda0de46c38525034e40a42454379804a115c17d8601056a044c08b837f06f235d2300d3b908ad17e617d802505ba0bec00f8457004e006401291eb0c020abc249c5f909251806013839908ae0bec07e8079022e140408c8d8708ee36246cd86530bae18046cc87870b0e368222bc2fb003e009403c8d8f05fa3644887845722220b5a22bcd8f060636548878457276a368222bcd8f060a36943138d9b0c360c0c6ca9115074636241cc801f1f5e367405b80fd0a8235cc389879b24be115a88acd8f00f20c0c8ff8d94a21f363c1818d9505f601e41e183051b4a130c6cd84c91b42007c7d78d9d0606365407e8399074636242a08d730e261e6c813cc7d1b2d3ebe1828da500f212f488b4189842208341038d871b12362c0898079031205aa7a7c029083a377e6d184371b3d)) (q (ReplayFast.packedGroup 6 0x53e08c8d9d00be01e489340698232367402f807900d2368425d852a80d304646ce8267001e01e49b38d9f1b4a01a40a782070422362c6c3818b02d101a618083d90956020c220815d1946014c007807921661e240348811036e104a034c301088205746518053238a1b3c00780790bae4a246c68ddb02e6430c6c58069277904666d1826702ba328c08c8d99094a4a542eb85f11b4a0c04184830b057a36342f686428617057465193a5054d0c260ae8ca30d9e1e1439141198bee0462133c2671b210abe0088d8a854f10a49ce4297885644d2133c6611b4509969de8d8a84a70ae41298033273a0a0c39386d684b305cc0b4423584ce0aba0dbd299274105be03c8589278101ee03d81ce82bf1294212911e82bb4dfc9cc414f8422084c9e141199e9e1bba056cd9f212e45aa03dc399076901a60bc92988023364c1ac836d06ce361c0088d9480cb0be4921405b840e4a0a00fc591002701e42508584801f105c6cc805b1b12003c25884ab1b4220b46cd400f80b636240b78d8704ca03f400f807902be3684009800f00ca369420684c9019e01a46ce925b226603cc6c58d91194605e4658406980f601a46c5407b80f6003c0328da5081a057c6d08259002604646c784171b3205bc6c3805504ca007c9cd88c30fda328c6c8915702ba1e343c790890db202b40a7807282bb105c6cc81191b1e1fb400f80651b4a057c6d088c31b2201ec9cd8ca3104e175c0b78d8704ca0154009800f04b210348ab848b26b6366a03dc0651b4a04646c7815f1b42007c0348d8b2736230c65182bb1b2101a600780651b4a10340af8da104b2004c20b8d9902de361c13280fd0032080c3fe90a70ca6328a032c15f1b42003c12c801300b6362420b8d9902de361c13280fd0032007c03c80651b2244cc6ce80691b16080c3fe8ca3275a03c426090931b3605cc04190a680d301a4007815f1b42007c0328d910232363c9cd927319460ccc15c82f11b1901a6007815f1b42007c02d8d8900ca36448998d9d082e366408c8d8f0bba0964009816f1b0e09940db82031b164e6c1bc4065882e366408c8d8f0bba057c6d0800f04b2004c0b78d8704ca007c9c281b70406362c9cd91bd19464dec6ce400f802604646c784171b3205bc6c3826500ca0c546d285dd001e18fa032c4410619004e0af8da10026110418682588027105c6cc816f1b0e04646c7815f1b42016c6c480fd003e004c10181551b164e6c1858ca3053e36946cd85dd07b201948de8d9d26f61fd46c8878b24e617cc85493d11b2501960669140802701946ca831300260d64032883d1b29004e0328d95082e36646cf815f1b42007c03c8309061e369420693a9061640640098d9d275e057407d4065882e36640b78d871b3e04646c7805504ca03f41ae8309061e369420690b30dd232a4369872d02e6004c20384091b46019465b82350bf23632032c1730232363c0b78d8700aa03f400c82970d72019403d8ca2802705bc6c3826501fa32a40b9805521661cb43c481191b1e105c6cc881f054e004c1298da3081e363403485f9a066328a187c3090232363c0af8da100b6362420b8d9902de361c02a826501fa007c2ee830f216632a440f87890e5a05cc9c282a71b22004c1299133081e36346ce8429227a328a187c15f1b42016c6c4801f00f2020c6cd84c10aa240b4067430982be368402d8d8900f2033418480832676366a184c3091b2204646c7816f1b0e015413290b30e5a1c1c20b8d9904ca17749c282a482330c4402d8d890232009c00c801f004a0ab415793770bd6368a185c4c922810a7e260901684b3007c03c80d1053e033c25d8d9c82bf057c6c7802504b20c3c2208d91061617e41b8c5d7055d0c3e20b8d9901fa05bc6c382590422149413288e9218d09660af8d8f06b2009463c415f82de361c0af835d06e236520afc2591b22105c6cc830f1b4a1774184816f1b0e0844292826501fa17e40af90c686e309646c8830900f2334a187c2591b220c3c1b8840d80b636240138025010610346cd437184b23644187837102de361c10884171b32149413280fd218e0d641ae8ce11b2909660b78d870422105c6cc852504ca03f400c844104b2328c9cd8d8b0c0636942fd90a70ca705cc6cf807ba51601ea2fdc0250106366c2fd86458c4e3752301c44102de361c10884171b32149413286018bba4e140db45fb80b6362420b8d9902de361c07e8399074636541ae81a70eca0ed212cc44102de361c10884171b32149402d8d8904ca009c01282bb036e17746d282590106366c18a840d8986189c16e81cd08ed09660b78d8704ca08446c984171b32149407e90a71cc2431a0dbd1c911e2104a02dc1b704b2369402d8d8f02de361c1048081082e366413280fd003e01e41878371081a033c9d680f501f2328c6c58d9d02f212949428ca91b420d642fd440d84b236940b78d870412020420b8d9900aa099425084c3099212f43788d9b1b4236743c783d90a4a1fb420641b782de361c02d8d8f036e0d746ca83590c0220f20dbcd910c02016c6c784171b3205bc6c3801f00f206dc6ca8603094212949af80cf24b6328c3fb8d8a8c07364422082591b4a05bc6c382090102105c6cc826501fa01e486385251b420ad62648584836f180422082591b4a016c6c7816f1b0e082404084171b32) (q (ReplayFast.packedGroup 6 0x364407d830102d1001e0038d950022363c00580b51b0e057465180051b1605e400980d1001e098c00f8d89220600b40198d8d05e20a22003c01301f236740088d8f001602d46c3815d194600146c58179000602dc05980d1060e001c6d2806b0d9e208c9a2401fa4f635dc9214011800a362c009800301763ebc6ce80c102dd002e001800b1b1e0bf41828410801700146c5800302ba328c03c800b1b2a4f546ce80111999002e00180b700150016001801301ea364417f8d950602369417e93bb1b1d000e009800326ba000c0ae80050026007c07d4005800604646cc8013018202fc03c80f91ae236742518da51b360f748ae8da28007017c0028d8f0006002e9c980b51b0e004c06880bf02ba328c15682b32102363415e8d911b4603e407a85f71b3a362c6cc93d90ff9000e0028d8f00be000c0b98d9306ce0e32001c0b51b0e000c0db800300d21b3c3c280b51b0e08246c4805f000a363c005807b00c20dcc0398d99015a098c03240ad8026496c05f825b1b2e0dc40af4073816a361c1088da104123624056854f06fd018600180b51b0e08246c483c700bd000e02f80051b1e002c05a8d87002603440ae8ca300a642640018033195236341ac8266801702d46c3801301a202fc0ae8ca300f2020405780010012362403583a30d9e1bec8b08156800b018405a8d8700260574651800502f2362c92d800b0d9e0962005c05f02ba328c05a8d8700c2004c0688053212a002c3e882091b120e8c9b0400b8102002c6c48cb305410016030805f016a361c00980bf00f2062400282091b120e8c1e14069802602d46c382031b1601a492d4005829e364403080b51b0e004c06880c102ba328c02987d12166426473286cf0e5a001403982a30846101c2eb841f1b31062605a8d87002603440ae8ca3010202bc6c48cb30e61053e030805f016a361c00980d102ba328c07a8d8b04061cc41ac807b01024e3203dc0b51b0e004c07a8d8b040603440ae8ca300a64e9484c406180be02d46c3801301a2057465180530576364407c80f51b3a362c0bc820300c21f44367807a80c302d46c3801301ea362c101815d194605e4040938f00c101ee009806981a20574210405f816a361c00980d102ba328c0298d95041e017c6c880f901ea36746c5817900f6363c1ae806880bf017c0ae8ca3029e0af415d82651b1a096c6c7414f802603440ae8ca300a602d46c38d95041e06243e886cf00be053c6cb426784b6004c05f82ac829f05746518035029d062602f8d95016a361c00980bf0002002c0c48d8d04ba365c132814f0d9e42541338d031b1d099e1ae82a084cb004c05f815d19460aec1568d8e829f004c068815d1946003c03c814f00d6496c132418980be02d46c38d9502ba328c15e807b1b1e0d74434407b999a017e6ca805f1b1e01ec6cb417182ae42346ed407b82e200240008359016a361c107801301a20574651807b1b2203e407a8d9d1b1610ac0bc929300d901ee0b880811b12020c6cd800906b202d46c3820f00260574651800f00f2062492d8d8b02f20f240ab90e70e0607643b4807a831306243c28da304c6004c05f92970dde099a0c4c15d194610ac00980c10f46368c94b8d930bd61a6c1b2868b2616154c23c919082e30d6405a8d87041e004c06880bf02ba328c02987d121661b3c38f87890dfe06240b88d911b2e053c15e8da31b1a4bf494482679b32175c0af4189816a361c107801301a205746518053001e01e46ce925b01f2362c6c88ff3079231a46c493ab219105c6009815d194603d4157405f86b202d46c38d95041e004c068815d1946014c02f8ec50576364407c8d9d00d34934030c01301f2367405a8d8701a2057465180090daa055a02fc359016a361c6ca820f002603440ae8ca302f2362c92d80f51b220aec6cb8035029e10ac37586cf00164254150401380d23664009805f098a06246d0405f80d23664009805f1b0e083c2f38d9480bf01846ce80691b32099c02f8d8f05fa057465182bb001e01e40b8835905261b3c84a82a1054a00142eb88f71b360a5c6cb429380c236740ae8ca304ce017c6c782bb04b3053c6cb401380c2367400980691b32099c02f8d8f05fa057465182bb0882365c01a842b0dd6422c0418492829f00d4215939c80c301a46cc806100f212e468a814e836f080c6c5414f80d2366425c807900c2053c927830c829f053c6cd808300d2366425c806100f206dc12c843a836f01a46cc81b70bae3c5212cc01304ce017c6c782fd02ba328c15d844100a6003c03c8293103e00141ac835d213209646c3430d9b2a12e403c8213278106de03493b71b31053e0348d9911ee017c0a78def1b3d053e03493908027367c0348d9900c201e49f28da50026368425384ad1b3a366c21890ab0c9a48ba05ac00f00f206da034c00f00f201a405a814f036f4d5c0b5406980d236740db8d9f001e01e49c58d8b0612361c1088da1061712ec8a04309831605aa0dbc05f1b1e01a46ce81b704ce0bf40ae8ca3057611040078079029e05c40b5835902e6464a0dbc5dd02d1053e0348d9d029e05a69b38da4823312c408c414f84ce017c6c78d8700d2367417e844100f212cc3008525270d04660098da080d3017c6c7815d1946099c6d1937b0caa369202fc31100be01e408c8d9d2156366c0a780691b31) (ReplayFast.packedGroup 6 0x37ec8bb802b13e2377c07e8087190232346438c8909660c1c320820b0fd61c340dd4b458b4e2d149a04e0597d6327c3578bef02862ffc709812913e1327e3548bf3193e13e45ff86af0d5a31526fdccaf09f2156c23593b4993f005c3538bfd0d522fcc9578c9f08ca381c342868926820b4c32485011bf6072c702815e9bf71aa45f986a717fa11942ac93b51bf5381e3538bfd0d522fcc64f92af1a33005c90681cb20820b4468c4e0589ca024c24d4dfb874e4aba64fc531193d37d6973851a815302a46f8c0490a35377e054804b22f1327e5fb8beb17c60fdc64f4865802e1404432802a9bb7373c3454dd58ae634326e7c017228d36ee1fb8baa9b5f2f7c09489ea9b4b005c90182c70a01368e151804d03af075c0fe41718d52401a06ec0dd02e136861d181d29b3f005c0508d8d065e0cc491e81fb11b21374922845f098211746cf80231e85367e01282c703ad0e2615483889b3b4d940b54d9b884e3c626ccc3d307f5365e3198c129b2b13548484d938d521a82661ce0719860ae47024d91884e3b226c7c083010238d2609c6a91825363605082f8815702ac03646eb8c661baa2f3c5610bcd362e9a08685241118fe2ce863e9a530af46944d6d85a614026b2c4f91fd90e9634583a51c81332e6658d651ad9346626e84e5019d143e28783530cea19ec72f46cb8756346436590749b130ce43a690d50ff609b42ca85d09b0f11fc3f94d7b9432280461a4d779aee077c0ee8dfa9aef000c0ed8dba9aeb3edc7e384251fa535ce03f80831b5d35c610191ae9ad31a4470c4d61904614626adc68b0a03140427f802a9aab1aac5d34d35818202f42c24d2f8a02046a57acaf513ad34562ba8bee9a1b008c8f84d03877e47ac697460ba6a6182a67cc6850c55313e30b8c4e91e723cc2b5920699ef1a0c343860698db4c4c577863118d933d613690d499c70af41e74ce188ca46ca669c31b0c1d32de28a86850ba532ce1a3912e99630f3c4b5877110a719bc4294ca381de150a36bc6330dad31fe7758f39056e3c32062c0c50799313e62785ce92e3383c4b88123140d31e660f835683cb06d409481e498d319448d94c4fa3ea30fe14385d4862f02d418b8712936726cc0948afe983f275c0948b8895eb2bd44f44b3b8ad6273257ac3ab13911e8e19c827b0f4526ae11b88b49347159c8fc49698c5a30824acc9fd1402301a0f2c96903c924865008b0c921327540948b8691e3170445d4355a54a0d52434cc371402287241ecfcd1fa2375c6be847f253914a634884f10aea1a7c9788528904704c409c802a8b8718cc2e1437184020dc240fc4612445206e31882ea902f086c126481389524c2a3b7c0250edd20462b791ec8ffb15ac8e947f589564cc23f8c4a5211d003e0cd800e8fdf085c3f84309842e0c220c1c18312111fb60698d5a8f8f00bc7ee426b83b609aa133c1f304cd083e21f820e8b0713042c147a38c5a3f523cdc6a926191e36254922a8f0f15bc811478381c231a23b7c0191f811d9631a8d0c8e670d14627473181263842396c3df0a351c9e026876e82b308240ac47238aa2407238fc3150c4e477236ec0d70db91c4e3408ce2816735840598fa68e0f41b47bb47038cfe1a1c13246f1827604cc65342b3862e0aca377c6ef046608ec4f246ef92422562375c56907ee3c02370ce4320f11b5e3bd86a10fae19ac96b46d5826e40e40a14671899a4c6a32cc6852439194e1d5833e8c872e842e786850b56146c8fb8fbc8c7f165c2cf8ff48c071d6c862839c8c0310dc4d545ffa1b23fba2fdc6a10d3e19c496f45f9843644fa2f8c4f910550cfe19f90588bdb15940da81e88bcf13bc95585470b8b047496d45c38ada41522c8c3ab073a076c5c240b381663efa2c6c7d50f621714358923883cb04a42b781e48aa741d44028de31005153e5e2812913d114ae04385711fee0bba26cc5a7243a050a251c4a91be112862b589a289273a7c72381791a3911060da839c887709ec1f044218d560cfc3fd4417894a1362208c03b07f61b9404543e18f5a1acc3ec875507c1103631a827f0faa1d341f0d1970b890ed602a805302f90e362b386a086ff097414743798ad230fa1b9c4a50ff90dc60bd85fe86db048c09289dc86cf13e42328cad0a3501a68bc92d104ba012c17a806886bb073c0ea82210aa90c6e1f0841886231224252881a861f185c2e8430d87562ec2157c4b708dd0ab62569258854f0a9c2529328854b07e402481f68547013402581fa85431dec33885c2852f18cc3178c6e852704340e8426781d2029602480a484cb0f8420e425b84b6099467c82b91d39099615e82b719ed096e74b8cf505763a5212cc03b01aa077437081b8841f066c96741b78d561a820c4c27b02df0ce485f4169a146403c987415f8c9645c20aec6711ffd053e270849e823309ec53e40fb8abe3d1c2c6866d1c4102ee013801d027902de2609270816b1a043448384816735842158d68815b25741c2407b8846050a03cc4ed07ee15b42854073a4062bd43f3921480d70dac1e24069814602fc076904105ad01967f4851a80c3125c24e805f81da028a022c09d093900ce3548b3a803f1a1c33f83828027129c10987d080230c6c93a400f808a461a005cf7f0515001e04e9176800b117c8d9400380060d649ac400382ba00140018013000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc78d888107ae040c35e84f70a7a3d9a8c7c4271a99461e95a89e0a2ef18b48ae51718c6e15b41f8866ca2db2ccc7958a9486b713b4349835aa2c318c43178a92a2bb166456e435b8b363c7420385e506b6335252ecfe5171518ee3188a5c8817166c31d840b0bc1455e1638be0a27b18bc4d24aa99bb22aa24fac55f13e9426689e89b48697286495a897c82c30d2c0b046cb8d1e1b2a0aec66902b90dce06d83728b63185c2ea43898b620e226d0c21f1b41205e07b88168edf009c3b74d73810235ca7a0c5671e8117b635585ec9a5b014c84c44a38602128a153c429054d0576356815c860b0c1469648278576209a810c6ab2041451e31a92d890a315ac428513f9e56166454b8a8d0d22378a541d0dd15052b7656e8cc49be70eac55446ef8dde18b448fc91f046e37ca48fc9e10476247a89ec23b122144d635288050e9a1a9c2cc8e94a2671a04669512f93f21bac5025127813a013a283c59920e6141c36151238ad6281288fc55f23dd28462af856b1421445e2b38b32a22b15ac4ce51138a663e3a6d2d319243208ac04d858f0ae63692415cbe11055412e8ef8afe8b5f15ac50c44158b5e105427f904aa223159c800510f89da3c6a885c11d242d441e8838a050ada27e2883c56f0ae2300a882c6910d262cf2881c2fd0e8937be344868325ea33da574cdef15d2181a87fcbe121ce04f403250e78a5e1452656d0d50cee2c0a0e5c1cb195943863198c02a12b1a9c84a82611ffa289286cc1cb21b2156434487e6a1b3072c2ad50c9804e00646fd82c3038e033a863c43107cd42fe27085d521573a1c933921c938b26e431789c4968f012c5a350978ad2159c58f4b4b8ad6425a4ddc5670ad626ea4c7c5690ad6263a54ecb4b153218b454e4b4b8c6218d45a550a98c6231ba84bc569137142563538b52a11f15ac4e04a4f89c244ec9188a4e963308dc8744a91963218c4548508d8c6e4002845c56f02521442268cfeb101e1ddc40687cf0d26418411b856b07620ecc4b5859309ae134484346738a36067428a4161838e0582336c66d0ce6142a0e4c5010392156a844d053173d420604c849aa0f338440fe50718192367280bd10723c134be0b1812f1a5d293e8188444949b295c5268a4f202e2942836c6a715113a466eb8e9103ba3b4a835d2970715418e3c389e8968f028c85c8b46a0b323dc24b5055846e4d0a814cfb3004506b694f906a835706b465181aa8e572e8439585cf204f16ac411502389ca137406750198182032c12550178d4e49e26dcc11d0923124446e47b98c661ee2656c5010ab90e1631a877a851b00a400e828c87071aac6dc42ab89f232b20b3c69b07060e14155816725c10da62b58794836313e434541a983520da40d845198d0a1462809c6850de2146a808cbe11c813dae7b5851c89cf137c27380cea00f0a5c60d4fff87720eec0674ff7813e3ee27fac5151fdb13ec411851c9fd315f42c282210ab53f7609a92ec9fab126c2aa80930a0102b61a180ad074d3f062b68fc89f7b12e418d4faf844e033a248c491263132362af8c8c9f4f1a248fb8e069f030bfc843452b8c6e14aa4a8c56f12a13dae09d8e0e9ed325741c54d2f838634ba7a8c13300553d3e0998064980315a42b38c009e8f1a9c6374db98d4e2e6a1aac4ed02520d542864b1d873a2ffa320c4ef0c810e761ce830d163a27c46dc8bb092c311b4315439d861a2c747a38b7117623fac7ba8805045608ec3af8961073a04dc96d4f47963a0c34349820b16e22fdc5f58bb11fd63dd42b3880504561a843af90430c660e745618be303663c8e05081f896af15cc0d98cae9437333450d4b0982524ae2328c64f0ca2033a186cf2316123c8c1868b569e7f193c97d84bf23653c8e5b883ab1639321e64391b285b74a3416d4f199db20e2a780c57511693b1609187428aa7165c34785529d3b0ea497249eb8ad615a44f54dc9817e404a6e3cdc91b8e11fc23d8dc29b8f3da42448dc69b9337247c084831ed5075e0eb81fa9d2f19dc959826d023a27ca74ac9011e350cfe1d5823b20c60cfa732c55f20e135b6703838693e748f44f98d8c95073c8c5414cd38d0a1a246694017802e35b268dc0171a35236600b88d89ab7005c6ad4501802e14026b0c0171ac11c9e00b87269047005c4114c4f802e313a305c0170c15340e00b8d028de3005c3784643802e190a05bc017016d329e00b8ca682bf005c0af4007802e001a730c0172155004600b801080cb005c0324e5f802e479a720c01726ed38d600b91cc9c43005c8fa4749802e1d22461c0171185386600b91769c23005c79f43bd802e0ef2707c017262d381e00b935289b7005c26d4e05802e47aa6fdc017240937d600b91109bbf005c8e140cf802e033a015c01700552f8600b8fe892bf2f847e4895e993f08c41e74c8d8aea17fa644c1290185321e80f860e990346642ac4b45802e028491e9339198a1d240fd466da53619b43504809889a428a3f5c0a1198a07ec22691a68e1b16b44044641884216ec2ec41f5810a07d2259c5c31d51082e00b86a90d4e4abc5f98bfd193e169c70284f91bea082c0e684b308da0b4c01544b3802e07342d384f91bea482c169802b0caa2e82105c0170d522fcc3538bfd255e327c5a28e0509f2156c235846d0b4e37d420c82cb15862f8c35582d30c4e) (ReplayFast.packedGroup 6 0x1a4c34f88050e9a4acc08e903918a22fdc349869f100a1d3495981e7007a200c3ab833711020b7c4078777101a1f3c38b86a7143a46c455c840520c223048ea831f064a0adc13783b30af20d8c84885210b421b0a2e1c6930d3e203c3bb88050e9a44d45e84405a3aa13421adc8f7088d0a0e353863a823f170c3d086ef1222268c2dc86930d3e200c3dd880b0fba20143a686a7256619dc3e9826d007a18c4744835b1ffa047c5d58bbd116e2f042cd8407050610121adc9d913be27741ad89e292231bbc392c6930d3e20143a692b31e9e19da141c5e509e60a6c94382570e4a0a0a377c6930d3e201437789108beb135c84845c38d26338c3d086930b8617d434f88051223268c48888398d4e20e22fac0970a5e145452784eb0c2a0cdc78e8bd68b871e8404b89270bea276c34985c312232efc50089e08b871a7c40286a70c5a3d242e145f58a5e48944ed86a70d261a7c40287c10bea18b435047a19222050c3d046f3a2ce1bca488ce510f43244449089270f4124ae0508f408f431a4c34f88050e9a1a9c3d08bbf071a19dc71d826d1b3d1e86349869f100a1f843a686a70c5a45dc1c687a0924f04743c9492192221a9c3498921177e2edc317838c92431a7c40286a70c5a170c1c681851765170e5da85c31779244604b86ef026e32446c046efa26a2f522facbb7178e4afc5e6434b8d4e35a43504097812e2d4c04b89830bea025c349869f100a1d3495a86772566265c136827b023a25bc6c0834a8beb17d437786930d3e200c3ab88050ebe1d3404b89110a73248429c90051be524867f28a46922317d40104853a1c230d22fac6ef0d261a7c4078777101a1f3c402874d012e3a5c33b85f504da214c2d8865317ce4d246014853812e214a44fcc3502fa29c2429c6930d3e20143a68a8902fa31ba377c6930d3e20143a6809714ae1bbc8028aba8ddf025c349869f100a1d343778bd30ca617d45e146ef812e0db652b81e38d261a7c402817f8e9a05f613d8676812f1a9c0be817f1282249c3528805101e1ce43bb8097125e18c419090e91b7e0db448881e304ea0bba1b6c17d02fe249c04b892f0d4a20143a6802126d224fa04bc17d02fe25041ca836d1222025c4a28249046e1bba04bc097124d0db60be817f124e1a9c04b89450ca644546df862f2206250a0bfc92102fa0db4429892b0d4a203c3bb880d0e1220143a6889f133a08c464f812302fe0d5a495c6a7145218c4526492190a60db40be89b5146e2a3c09182751175214e1b6817d10a5227e352880f0eee202c39a8a3490a7227c010885312421a94407877710161cd44958a35864243a413a82c102f622ea495ca9523222a32490ca35232228ea429c8530042227c51f86a5101e1ddc4058735100a1d3449588bb21aa2a34190892121d124ae3528803100a09b413a8e8915362a34347859b1bc5227e51b8a8f0d4a20143a6936900422bea429c8530d4a2014405880f0faa1d3439a8777113e3a140848a99064243a41ab892182f60b0244fca3d1e5628a2429ca37012e2c421b6c36d02fa2484429839504921bbc118909882ff0af40bf46ef9d6e24ac75d436d82fa248442986a5101e1ddc40687cf0e123e7c358862d0c5e1bbc51e889f114227042c792e3079e048c2c9821305fe129c1b64f9f8d4e36fc8478097149b24a44c4492190a605f44da8921146e025c58889b502460e5412488bb04663aec13686171f3d214e7d288530d4a20343e7817d0ca64454526862f0476164c26693391f922c7a526c17d1f4a194c5269115a12e440e79b81429f4b05f47d2809716993e9635288050fc21a9c51e862d0b321f4c56e85691471214e0be8fa51622194c58686a5024a20144298fcb203b09b44644fa5946e025e2cc862d04f6025a7a7c26d12ab04746c045398d2619dc0a282b724c105f64aa817d1e9e14e2473d01d004514e66488249072a32dc29c88e71d6d3e7e7448d81236e4b7433082b11dbd32de29b8cb69e9f05f4728c69319c71a7c402874d0cee09b42d8495592aa324613681e694bb04ec0998e2092ab23240be493784da19da495c6170a6d23262d881428ca7050c30b85b1189e0cac1438f4e8a7b0aec881436d82fe3e7c06f86e682fb0e541b688c902fa1a4c34f88050e9a19dc29e8795256a24dc802892a8a7b0b7c349869f100a1d349598677007a203c3bb8249123e3aec75b83cf170a14dc1d884230886255467d417d86da232464886930d3e20143a68677101e1ddc406870910061d5c3af802114ba14f40a98653047605f46718a4499231a4c34f88050e9a203c3bb8bd19d2e1a9c8688dbf0c5e306a4aac2bd0e8924a62b58dbe919344d4349869f100a1f54084827b0a0e29ca1b6c6930d3e20143a688c906da461c4aa436d8d261a7c402874d11921f54084913504f64acc1b6892894ab1d3419b92c6949b1a9c6df48c98d261a7c40287d50e9a23245268a55200a2ada526cfa502112326349869f10061d5c1ca8a4d14aa255419b8bc70d26054c1b18a83053623245e84a4d8d261a7c40287e10c5a45dc89a9227149923260a988c91922394254eca9d0fa6423c7959114a323049465d512fa25e286276acc5b096630424a4c8e71da9141e3168feb10061a9c34983370a0e1a823d0cbbf0f422ac229ecfe5129113de02091db0b321a9c34983372566)) (q (ReplayFast.packedGroup 6 0xcdc95c811d0cee09b4010900106da4014354831f14f10db64d68a011b022b62194c9e5140236045e1417d812e0104129832906da0cdc34992b9023a079c34f88050e9a00840be8a1915da16bc11b8ffd157230d41719001189a4aa46ea85fe82fb1a4c34f88030eae0cdc44088050e9a3cac0be888f135a280456c903909a22b021b6c6930d3e20143a6875f10061d5c29c432980822f4c02082531e562aea150c7b10c81094e349804106521a7c4078777100a1c5c0f3826d066e4ae4150872504a604a48308ab907520eac18e8b8705f202143fe81b3074e1a1c2e942538082094c1508725140a079c136836d0d5a14621b6c04104a60a843928a050d26079c136838d0ba6169450f8fe3071e265c14d8c988653010412982a10e4a0cdc349832913c90a86020833704a60a84349809706da1a7c95c88050e9a10141c18129113d101634983372572047481c8383066e1a4c34f88030eae2204402875f0e9a1c5c95c82df0a422c742c88b9b02fa1012290c6930d3e20343e78337257215b429085a1189a08dc46088cf0ae6343462d45a18d5a079c349869f100a16f452a456d823a485c7124521866e1a4c95c811d1c7e315427c8ff722ad0e0e349869f100a1d3450c817d132d0db61b68bd286532c245e142a18b8601040f3826d0d261a7c402874d05420e0c1948ffd157248fc744831d071e29c41588e6b1dbe185c6a282f886530ca4020825307061ab415081e704da281428cc52114150e0e15086930b861a7c402874d00824acc08e81e704da094c04b83830d261a7c402874d256620343e7875f0ada27e460582370b221464460456d8ada1a4c34f880d0f9e08dc7ba88c1268615cc5f68b6d119e34345f8456d83ce09b4349869f101a1f3c4018757141627b41bc8e890ae615d44cb8a1f14261a5c68689d48653094c0208329220e4004349869f100a1d3484a43298b860104349869f101a1f3c129832913f2302c2b58237118206dc28cc8cf0ae62df46868c108653025c2e1804103ce09b4349869f100a1d34959811d05420e0c129880d0f9e28942b89001046e0ca21c1c52f0a32174a194d34304150a8612980410b860b7c15086b107061a4c34f88030eae0cdc440880f0eee20343e788050e9a1c5c4fc8c17181608dc8308ab902fa163c2c983b1080a15e419443838082094c2e1829705431a4c34f88050e9a4acc0f3803d10061d5c19b8881101e1ddc40687cf0faa201c1c19107225e46c47fe88e1186a309c11b9061054209cc0aa858f0b260ec42bc856d18050e0e349869f100a1d34959811d101a1f3c1c189f9181608dc467921718210e0e75186930d3e201c60988050e9a4acc08e8383242e1a4c34f88050e9a46c44038c132566079c01e88030eae0cdc440880f0eee20343e787d5188a316c4768155046e418446082a104e6164c1d885790adb0fb46ca4383a42e284a129c6930b861a7c402880f0e9a1ddc74b80410b861a4c34f88050e9a1d8440687cf0dde0e0c12985670b421aa435586eb1821094e1c186ef0b8601042b682530d5a1686349869f100a1d343b0880d0f9e1d7c0f3826d1fca16842908b8d1b4a3112290c4ed0a41094e37783830ada16e4349869f100a1ec416f81e7200219b413683f10ba6175410586850cfe1694309838f1932327421e84431936094c63d43838dde1a4c34f88050f6201041c18c171816159c81d86f90d5a16ec88746f98d261a7c40287b11a9e04742b386930d3e20343e790010f361aac76a86eb9b4a2df21c1c6ef00820a5c2b686930d3e20343e788050f621bac6268d4f023a3d241c18da525511bbe02086ef0ca63102377c0410dde300c61388530ad21a4c34f880d0f9e20143a692b31e9204743558c2f1b4a2e1a377c0411842025c09b86930ad20a5c34f880d0f9e1a848588da5230918ee6c091b70c3f0a1c03245c380822f6a2d0c4ef0a433c6c2ca85d28a0f21e408e87ea89eb351468e43ff8d3e20143f0915c87af0fcc6dd4369889e3d9a1b1cc4f0285095e7f08e65089a133417a8498823f18bc5514103a43a13842d885ab213e127a020c50706d20d8c020811f0d4e11e4349869f10061d5c402874d0e2e0cdc0f392b3110209b401e8e890b6214c41c792b30b72174c27a8f6d0d0a165433f8f1b0c26040c1eb8f0d07fe095c3be86b523aa2152283c36906c62fec34986a70d4218bc4ac44f78286487427085b10b563a1c99c828889eb174c7b685950a123c6a1b4c041203a079a1b1c69303ce09b4020869f100a1d344aa92b2863f1a4c34f88050e9a442c959404186c60c7c04b817310d21a4c34f8805008215ac41c436386d20c7c349811f0d3e203c3bb880d0f9e20143e0875f0e9a200c27a83630c5e1ac4959811d066e1a9c3498e971fca388c5bc8c0909da36943618c0f0c3e3f8227ac11f06d20c7c349869f101e1ddc402874d0d4e1a846008e9706c700841b1436983b2025c0b980418d26383483980410d3e20143f091db0b3218b440187570e9a1a9c19b92b304e61a8478d8507110213dc27984f50df10d86163882282ab0ecc0aa8360863f0c7c349811f0d3e20343e788050a420da41b181e70f2a0a0c4608adf0ae615d46868ae486d31a9c349862d1c1a0da48004521804244d41b1c6930d3e20143a681e720a63a948028a44863f047c04b85c3226a) (ReplayFast.packedGroup 6 0xffa4dfc225195d26f616983bc93731a9c99b49b7a27a26b24daceeb1a920af479c49b38196073c2ae49a38cd2473a4cecf19074d0c3e1878142823f2aa46ec811e92df4c4481a8e6a92b730f461b895b14e525862b48b3a8c13191c8518ccd201e18224adcd0115b525567108d5a889f2dfc2278b9492a313842234471819611c215bc8431a460adc69b49458b5a321a4a0c45f019d0bae175931524a124be79c8f791d6e3db47c18f0d1b96393417e8059095635c2493c3d924ba1fd2491c6150ccd248613b86ec922304740a4d217029124362af856914cd240e710921c91db08dc78048e1921a3ada3cfc79f17fd22de31c849c913f0c74689489d8036028a44dc41f0e49223e6148c3b080e2fa20e9c0cb03a5000e6d58ebd000521be7dc804900be028c24b80c11e4120fe74d883e90ab373c4b0802a8bc7165c2f1435b86b6125a429c54511be21362778c24907b08ec41e483f983618dc578483d92b608cc4f347ff9a0a21bc2158d908fd7032416b47078e0e248a37ac6f51f391f7e33485fa8f43463424b479b8a02155a37cccfb0df23aba3cac1c509fe11b42ad47258d0219fc1f343838d120e0a386c6a916911c1e11b895a8df3109c758424f88364bfc91780cd049d09f613e8cfa8deb35642138fa28de715d462f46efa0fa155a375c6ab173d1b56630857518a51a5e633857518b10db61b68a868b5f1a5c2d7842708563e8234bcf9b1aa210a47cc46539bd232942138dab0006194c0ee8de68cdb48bc97f920a8ca737dc2138df88c8332fc15b8cc08c3f3edc7e9842b1afd184e94f87fe8b93191c50d90a28b87191c38644059f6e1ed42028d7e8b5f354c2128d568a5b14b468e4387966e0e1c41f8cda8a3315f428c45a19f123dc42448dcc8adb0ffc41e45399ef238bc6a4452d9e0e10a478545219ac61bd46b5451987fe3e32268c4d1264e345c15d8ee289a33bfc6948eda88a33b9c2148ee884fb09f475a440b9e663cc42138d30873749b41f3438d871a0e6a202c42b22be3f4a1cdc39b1a4d0ffe68a8bf2873734842128d22871b0e3421584291e2d0e366cd8f1e870f10ac2138e5c86531c1c19493511a8d0e0e34383e686db29ac2278a7a84af095c7b6434b8466289a194d32b1acd0c9606690c084fb10ac75742579a92109c7bc4161a7020e1a0a4cd811c7e3ee40258065236e028c06080ed08ee125a093c1270ae2158c4d44127934a159456441038686207c7034097a492329c72040418d2245a2009c01300822d4a009c0130206010435288050e9a049c4dd81610042025c2b390d515fd025e08180410026049c4dd809702c200844ff853b03b21a94402875f0e9a05cc2b38a95161a2bfc825827d06721d741cd81010291058688a89ba824f010435288050e9a025c093816102fa09b42b5855f137e06ae88588ba82fb36042e98131027238820b0c1370042360490b826d0abe43545804127900a1d348db817d104604742d48ed10ba5004e009810300821a9c04b86a5100a200c54e80210abe049c2b3916c824f07640b981270a0a1d7c3a6913f15322c0c81e91df109a04048b28149825a0ebc3794127a27e2c42009c1030026010404b86b11f3e058409386a5101e1ddc402874d0d6204dc0a489f307fe09b42e4921b1959058635288050fc21ac44dd915d222d0526348813713e62cf4136822c824f1a9440287e10d622c442b5859915ba26d2081c103024e004c02086a7012e1a946df8803029218c40208103024e2a5454b895109da1a444ce80211efe2a3454d859b1c51052627b8149165e28044de414989ee1a9440187bb100a1f043488b3912a2384c276811d1efe0e3c4e1859b1e3a38a41a789b302c214c44db8eeb080e06ac0a48cd482c316c432c921d189e0a1c12b85a902c226fc72f81cd1a050c7e30b923482070104352880d0f9e200c3dd880b0fba20143a686a7012e004c0938dbf0c6205cc18f8a97151e21f436a8f7f12021a44081899d15362ae45488237236223042cd840b0fbe101c18085930af614b426b8ca8863f025c8db817d023a04c409c8e211c7a174a0bec61f1b01049e02086a71b7e18b45a6401380823784020817d00261a9c6df862f22c22c7c500890313722c840958121023a1a9440687cf100a1f0444d889d10061a442768f7f164e166c78e8e2906762bf46d28b23191a47447f0914908a2494a009c0410d4e004c8b08dbe80270b7c020817d063e1a9c6df86a50c5e2714402880d101e2c2c44e889b0e2e1f3c3bb8237118241841e785930ae6129c51c821305fe0c9405c80130ece1b6c194812710421ff40d98caf164606d41db43298d4a201438b88bb007207aa18fc6a71b7e18c43178653152505f6020809702fa425c5a58137242e47620bec04102fa0d2a129cd690d3d05f6316862f164901060be804104a61a4c34f88050e9a200c3ab875f0a722aec8028a5682fb010412986930d3e20143a6867704da0cdc95c811d02fa008418f86b10d5e36048889122863f0104129817d0d261a7c19b92b9023a20143a6867704da0084194831f06da40141718ab9132d0c7e020825302fa1a4c34f833725720474402874d0cee09b4010836d200a0c7c1c1804104a605f4349869f100a1d3433b826d066e4ae408e836d200a265a1c1cffd14e10c7e34980410d3e20143a6825302fa))) (q (q (ReplayFast.packedGroup 6 0x6d400988651d0e224c2c8897923420ac43238922856306d400985910b720a2c1c789790566424c8d088d484a716e41c781b50026219415a85e704a618640088f6505623a1c2c842b185163bbc014882505a20ac4324865d1c223cf47358ebb07924aea008cf89168625e466e91a11f26199c2c480111d75094e0da801310ca094c2f3c647214620ec400845f1c21094e0da91c7036a004c15a883309b616e4129880511223eac11585e6924314dc80f89c491ab3b7c42142a1a5d20a82432c38f002641041df857d112221947b1489388c6125a448cf2b26592196795934a8b8b1d343af85c490a3118c01542b5a41e1a1415a483b9fba1f7c38848339e5620ca40eccc910c9138e27190768c0f183c21b86068fbf070409781f68f2304ec976477397c2376a388c8250d8f0b4c01546518c5620044a042b588ca4d0476e90d9056917d60148e5a8b8b1d742e28f56802f071490182a5002d16461698e188a9f04ec90b43b38c6a24821b3c52f1fda439a140c63504fe3fe20dac281036a06ee1658012836b06ec2fa854f00263d5488f83670b22194411b81b50d26079c19b8b850d3e16f41d588050ff62e5c3af84f1076506d611b8b49160e32340da92c1018919464e4905313ad16465e78b1713d22d8c0da91d1258220722a7c28100260b2c2fa86c71eaa35a434f86a1100a1d7c3d8854f0f2211043ef87930b222e222fac2810376004c165846521462d3c34f88050e2e1d7c2fa84f923e248340d98221231a126c04291df16c61ff44eb45f5802606ec23290a3169e1a7c40287b10ebe0a0416584410a9e1e4c7f28c1e8a9f26ec41d4441978a153c61c43b3a5822e442208a0e8503136c34f8805101a203c3a687cf0eee194479589ed13622af4550889111262ae483082370ad646c43c981e7066e0bfc1d98281023a00f42de82730d5a40e43fd8ac315c623042c984f30af217d2328cf2b15b628044d844db8d261dca0e4c2cb0e22119440f8c6923660b2401581c90ca2136c84042a18d3e20147aa86a120862b6c5508aab05422baa1b3cdbf06ce3d5241dc9c9129e2ce23efc94f0f23275c50389c90542285a3b9cf2b15411c4604f92d08d7f119427c91f1241a088492046bd8ad63bf21f6c55f0ad626a2093c041024e306c35f8127008227dc5ea8829023a1af434886a10d3e19d4353880d0f9e0fb46bd92a91432231482a922512fa14bc5fa43ed8082049c35f89f717aa1af434886a10d520fb450e871118bd1d1e3548c5e8e23049c02089f70d7e1bac165823715e217fc8f28b5710a11afe02087110d7e0a5a388c041024e1ac45ea8a1d0d7a0fb45cf86910d3e20143a6875d023a20343e787c1143e08dc81b934318be3d345fb46bd824e010462843ed8f2230da093c3ed069e1d1c7728127131e3b94414811d242e478c3884127869e3cac3a386bd07da0b2c51c856b1052047490b81268edb1dc43b989a30fa51d1e1a7862d18421af435fc041059620fa35ec34f0d7a1afa388c6a10d22299235fcb8121be1aac7a48c0c8d7b0d3c4fe834f0d622eec31a834f1702387c11b88d711aa1a7c55c8805101a203c3a687cf0eee33941e68c0d075e0eb42ff85930af220ea093cac70d22049a1f6c34f12b10da609483570b82324a1a7c56907da0d3c3198829023a485c14082cb230a1a843ad86910eda315c1b48c48850320a408e92171e56279c140434f8c663b941a7466b824632ea1f6c56907d915c62d68e4087db18cc7728829023a0fb490b8f5512b50fb6319834f8bf60fdc53942819e562b9a0f1c63307ee17ea0ddc2810376078c59642818c663b940ddca6d131e18cc2b8822d04e60a042fd882907ee0fb408e834f0cd628fc34990010d3e1aa435588030eae22040dd466b9322262490b90010d52264a2b8c013146e26342b886331e56400451686ab059629020ddc6930d3e203c3bb88050e9a1c5c8d88ab923aa418435f86bd07660ec43a38711037642843fe45fb8bf619ac33492a2824f3cac0938d9315911b5e31986d707e61f7a51ccf2b134928d63f288ae94530fd47154a1f943a25fc7628b9e943704a441449f58ad227d20e4c0190391284e27d851482cf0d1c0b343558ade0d5212cc20104b127b655089b11f2224f24dcc215195d256e66c86a08b0b1f9c2c24873a03e170a421ca331e562a023c8c94f1439179e3e087b10faa256c2f38c5f081a2baa3c6c46b0045010674485b102860102294c3431ed20e9a216c343038204bc0b18ff10235041e1cb8f8e8083210c2d891791d8e1a7c40687cf21be27b402085d3247e16a421686a1020e30745f184070a52282c60a442d94164612083c62f090e2f6c4398a2480833b1c34f880d0f9e27b486f880f0eee202c3ee8791100a26e46108c1d1776235446b89fd17c60a0c2cd842d080e0104460906115721794083821305761e324dcc9b918e63f7c5fe4a0ba462485c4ffc8230a6d27b66068bcb17de415450749e78d522baa4f2c3211571210e7638bfb13ca45e49ba884293cb3b1c5fd917910862fec4ac894f0c5e28924f1cb870c5e2dca4f0c4ed1c51277e2788e2890871a843538261129e289215bc843056e34424eec4f9242e467437749db8d0a297428d49d98e06174a0ebc0190276075a16dc69b132a0b6480182db019a334a4e2c57d1f1a3de47c38d490852) (ReplayFast.packedGroup 6 0xae430b814313d61d341a6826d041618443e9835106ae0cd408e812908164a5c0e99217157e18dc5ef440b874e0b2c4168022869b0ae413686170c220d345b58b6f20ea0c461888804869b09b415c86170c2243543aa880f05fa2ffa188c74d061b43545b842fd8d3e1a3c5fc41d381620ae430b814308ce11bc06681d3082a4c1c93441d388ce45e423a40b18572185c0a186110162074c17e881511f60abc23780c10a8643d4026838f245e0ca44f890191bc90bf61c782df06220ae40e980b10c2e050c308922f00260d342a18c1905960bc417e830d15ea4dcc19492cb081627b415d84b7216e33ec0ee8ce8869b0c4400982b90c22030423782cb069a1a7431c43118572074c05886110c2e48bc31280c108de11cc23382df06620e3c42c8311202a0b2c1e082fd9eb23c0c7ad8d411e5e00d417e842705761d12188c6170286193465a82cb07823d647418f031ebe3d6c6e08f2f1d5a00ec02b82fd062121661368617045603dc651832905962c6c5d783c1234518960e982b90c2e150c308922f071e1894326c32917fd189615c8617096e13a2058c617028602c40e9d17919bd02c620a81d3004e075416580b10045074e23a846f0596074a20ac8151bfa254c23742b99de60ae48be847485730ae420a86670c4a173a20ac5d5082a19340e2926a8de30a1c142802a8c9b175417885d5082a19343978dfd039d193620a882d22fa008a304c237144d10562e785a711450ae68be8ef31bfd08a67748d471e163ddc7c582b9045103a60748c1887c705e4890432780b2020c25590b284630384170913704620c9a1c4c7ab082d0b6e6ee8ad685630e24009869b05620b6c1c49217230a0f8c6df862d0c663082158c38900260ac428a84fb026e04ec1cb886b0552383a158c13302760e24009851305621ccc378802b213642f2158c389002604ec09985130562193420a802905b91056289813b0de23902201c02105b10b6e1c482db09f247dc00984031c821054914440385b61bc490b42dba0260b6c8fb80070d16390419a8e3f023a41bc35242db87121a242018e87000e2f8415485a122760b6a2d0c85922310b6e922802105b5100e27d8689071213847de84dd08ee01145f080071bda0aa432b8402871316b42d0869b07120b4c1a1868b03622f84304882709c23a1a304c38905a616b42d0869b06861a2c5f082cb0362428c323901f0c0a197c74385c987c63a6c51a43e3a3e624321c4c5a121460e242e483e308da209c91445c987121a6c2d685c91f4e06c441345c98c121a6c27c85c905410e262d6864721464d0423183890b9234ec3048615128918268fb85708b9316b416485c88713428c23185ad0c8e4d044a783890b93075c80845a18b5a28f432385c9199a001c43d8cf715d2182434086670a9e17c4039886524fa0e541df90f30b422cb251ec6150c8e333491489458d022512413c61502d21a6c30444af9fb23f347938fc51ea635f425785dd104d1bce3798c5094770a2c51d921f147128ee01090da9473050c1454a3788ca428a516c26d2041287e178828a8bdf17bc9364417884a105a50cc77918f9187e30f8fbd0f690bae19082ea93ef3b0c76584271a0d27d605f917493db371465584271b85279e66390ea91fb07f40fd821511f9271609d9126860b352c75c8f0f1f2a3dec06d830490d71a0443549bf8a26111a258cf0709623c3a001c0031bd210946bb8e711aee36c46f54429885235e2290c32b187e00aa214c521085210ac7d4496d8d0a25b45f04317862e02d24ddcca10d4126e6051804b0ba926a68b588f7083a0f7c2aa49a391ee3c5424b435584ea0d52476c6a911d9264e30b921d20722e84813499188ca34224c7d0230935263638185ce9313011c0c78d6c92fb408c24f495b943a04a461b43c38d360f0a4acc72906b51f263e488ce929f1a6c69d887a928311340b8471584f61c52490c0c902d5235605d8e3e8bf317e44dc48918ace310a439c6ab0d4e252a435c6850d1242ba432c95d137e1b52421d1f7077920ee5098f6a9067407c24e41c389f6070a3efcfff21911e7e0af82d1128218aa377d2092682483469a82211a351b763cf8c748dab13e437746518ad2308a2f3c1db21d9136e2b589f48837159c56d43c39a3e042c435439b856a0082158c343012d0a8643990a284ef0b2440e42539a8a150c120c0f3093d075e04d81d6809f027c09c804e83872094231839a816b0f0c05a412f8032070c008c12f014d001e0098007059606d400380a105be07642dc83bf04821384272865f0cca36342a18ccd071e00449928dcd1eca3c4479e802d06061b72120c1b52672001a008c37f1b19001e0da8013000e1384272801104ee199432d8241072a01f46a68f3d072a16e41458eef057a210a120c825056a139426e84e10bce0904129929708361a1434392290b0614c47ed8fc71fae3ca42ee86d484ef197c003401180220efc2dc838f05163d94777934b04ee210a008c00709c216e40da84dd0cae18646668011226648a2008c0070cae004c2dc84e10c3216b49a0801084a718ac4008e110fbe3f746e7424190760904328401189b60a82003c865036a004c2dc838f04a60ac400886190c8e209416982b51066001c24f4833a14625e403e892080230e3c0da801310ca0ad400882b39d0e224c2c842b184a6)) (q (ReplayFast.packedGroup 6 0x1e9c3f9803910260b7c76b8f1304ba1c7c18a82d71e12186c9e5404d9df634740298489007601fc0378e9f0f121b4c3e388911dbe0af407c8e09009a043c08a8f070302014c7238f0d086e045c25185ef1e25045e0a88bee822b38240378e9f02e60f4c252840f1b321fc41fe86950a0a165c09f81810b1a07b472387db1ce6082425185e2821f3824029802701fa042c0868e471e1a39cc10484a31e26180478383d3094a103c6cc87f107fa1a5431f85e30b1a1f6a07cc06f1d3e05dc7868e4701f23c1c21b81150612009c08b85e9083903e61e983fd0b7233fc18440ef81de3c42078c3091c8d03be0b9808d00fa110c78640e78952129c78988c31e1d01be0b9808d00de34740738e4702ea43c470440e780de34740b9808d1e1a45fc87c8f0f01ce10fc06840e7811a01f2037c22b02e6018c0bd84931c123c3408582311e1e039c037816d02d60f0c065841f08620342037c0e700c608ac78682311e1e05ec70484930216036c0b98f0701e239cc07c806f028214146578f05259600d41e9813d017601246de81dd055a10442448f0908f20abc785406f84460e9c08580631e0a4b2c0b6902f267a14cc7398f0f045607e4282822301923c1c03180ef006a088c06580db00c6097408786d100de3b7c179872e821f00a4781877f1b3211e4237927f1e1243f477d40f980c608ac3a040f180c608ac078849281cf018c1158f0d04623c3c24980db02e61a0c34380e71b7a00bc07c837506860d14782810f096241c4219802f1e1e081c06d81dd055a3c24781802f00a601fc16a864505be3c4c04483072169043e4ae8e7303ba0ab478488f7203e191430340f980c608ac0bd8e09229a124a073c063045608c40bd8e09092605cc07390dd043a088c06480491e1e0d0c1a2879b01df3c0c16a82f305ea3bec76f83c914a615d452840e78d0e1a0c40c408d9a6a3c3c0468e9f01f203462c48f0a811b34d478787a9018202f405f8ddf1b7a023470480d10e1e039c16f83a51ce6083413482d503be04048a840e781a21b7c05e80bf0182377c6de80f91e16466c78240d1811a382405e80bf0182377c6de80ef1a3a1ea407386d30fda05dc72381151e19023605e80bf0182377c6de80ef1a3a00bc3d486830d12039c07c8f0b021e2904046825f0e4e0f4414782890b720b7c782848923361b941fe408d817a02fc0608ddf1b7a03bc68e802f01ea3bec07c8f0b01ce034476f8ed70f8e0b8436890bb146a0232520c0f51df602f405f80c11bbe36f40778d1d01ce03e4785804d1dbe3b5c78287c705c243bc8cd4115822a0c2251ec5891e1d20660b98d9d09250e963d486870d061a2405f82df074908c674f82311a391ea669a80f91e16030405e80bf1e1e129c2c48e9f1e1a03bc6ef80f51a3a36f477d87a91e0e206451e84370bde107c89985e8947b039c07c8f0b01a244044484819817a02fc06080f91e163c3c2c48e9f1bbe28d46de47a9817a02fc06080f91e163c3c2c48e9f1bbe36f451a8a3d1e1202f405f80c101f23c2c2c48e9f1bbe36f40778d1d01ea3bec2538a4105be0b8476b871f23ba3c4c30d83011032454c3d44a41817a02fc06080f91e16162474f8ddf1b7a03bc68e84a701ce034487287f2947b03e478585891d3e03d477d80bd017e03046ef8dbd01de347425380e707b211fc51e8d870dbe1b6c3c48779091628fe2ba8452947b03e4785847f01ce034405f82df05c23b5c8ee861b263d28d62448f0491234c8c3e3443392ba39ca078c17312b9039e7868f111122108c2f78f1301f23c2c25488910846034406080bd203e3c1478484190856020c23d8027003a347492580f101ce4c0c74f8efb1b7a391c219830100aa080c85a489181f23c2c78384251e09217e10082031ce6357472347d1831e391a219c039108e3b5c704819b2065106e256845481f303e432d8f12846305cc249817b21f6382207cc41b01ee3a7c10380ed1b7a03cc68e84b501a203e477d83011e1a3c140298d830da63c4421e80bd0fa24b2c1188433203e3c248d782df10291f4668e8e9f0fda1d060b9849302f642b4704423180fe347402987d10e821ba485d802f1df63b7c76b82311a59106e69a8f0e86934ccc20d82df10be0d240a184e1215616c21a4c41b11223cac1a447378c2e050a177c32104ea1ac4402880f0e721d3439b82ee85d723741d482ea92ab0284968441b88364cca44fcf4503f5106e448841b113e217c4aa89878d6208b24aac26d0e97415c6c642e78eba1d2c86283391b1a0c741cf82e7036608ac7914927872e444a44fc85f09ee0d223bac285050e255213bc2f9013609da39bd1bf06ae0cf419087770e6e43a4160817b0ace20d238ec0590106249a38dc45f2272482a38cc2370eee1c741e7889f1d410b960d1824883d70b940f587190e36374c824877506ae0b8c1e7486b872e21aa4a9c6ab128b1acc3b19164921b13e44c848a38286190e30b864290cb0f04003934c855b0f5424182ad255a022a42cc4bb1f5d206e00d8e528ed714ec2be4745860e12d43b592ee8c9b04ec5f044759c2e11d2312d21d0a6d11d653f827515dd10568548af088171ec43a68db706d315bc1b4434d824608cc4c342b9864209d440d914526d1074e15c861703a601045ff42fd850e397a0e9c2b90c2e2ffc15c86110c2e0bf4402814313e2) (q (ReplayFast.packedGroup 6 0x1b643d588bc81b3131420c83df001e022628d853080eb1314218841900e31cb42984039801e382478680711d3e01d46de81e1010a4f8c03a8dbd00e23a7c0078e0903c20214782803f1e1a00bc082847901ce3474965803880eb01d424a8f0b00e23a7c51e80d91e0e01c474f8f0d001e382480f8089084610e47398d1d0ed60dc2044c221011103660388e9f00ea125478584791e0a044473980810402045c09f80f101b2023417d80cf044e3c0c18382ff1e263bec31382f3113a0b5a09fc00f00e204440fb4117884a129402c8a2e822303640788221267503c603a84951e1601c40bb40d980ea125478580711d3e130451e407581e201d478580711d3e3c340078e0901b20444783900f203e4bac29d84391ce60dc468e41118222347465a80f100e2003c41681f6822301d478584a51e0a0f4c02c80f10ae601c474f80e3001e382401f844d005e326489091ab0d9e1e1438587f10d2a162c4168e730102040410081db0372452435a88df09e20ce42cf904e81e301c474f8075147a3c2a06ccf050846109480f8f0680e33c340388dbd01b212dc24a811681b33c3478580d91e0e044480f40d9805e3c1406c8d1d22421b643d586d301be014c0388dbd1e1a03c4723830902a2085c00c8e73010204fc1068f0f0982450209fc4a51e0a023485982fb019e130c7898301082e3bec23c927c81e3129478680f1005e3c1406c8d1d22421b3c37d86d301be014c0468cd71e1e20b405b8e7305f6020410490b281e3003c70480fd01fe03c206cc0711b7a3c340d0914e80e33c340078e0900e239cc0ef808501a60364211901f259503660078f0d1c1201c473981df010a034c68e8f05007e00bc01c8479027d034e0d08cee80e301fc786800f1c1200bc0a88e4701fe0a7c787821100e21d2417d80d91e0e12c429290a701a6035c68e8efb03420cb478840d9a7c63c32038cf0d02a2391c14f8f0f0422003c70480ff00aa01fc782803f005e0234785808501b207640ba84a71e0e12fc80f88d9084610e421b82fb210a01c20bac425094a05b666b85250e0a1e3c8b9415182260c22042c0851e190136252804c810b054478580d9001e382401b808502da3c1c21c901f1e1211fc04586db0ef205d20bbca3d1d3d05d621c901f1e123c2c0178f05093231f429d857d1e1e16242ba8e9f034225920b6cf0b001e382401b84a51e0a0136244842500990546785802f1a3a33f4782413f801e382473981df1a3a00bc7828cfd1e163c3425b8117821e42da08ac08d049903be0078e0903c200dc0178e4701fe03bc37b812d0a0a3c3421f853081df003c70486df108e120c78240e788f2113424a80ef1e0a36f436f90bb00fe035437f81151ce610d40734115801e3824266802f020209647fd81591c8e063c67740e781ce08842a8900c81cf3c1c02c800f1c1200bc0468f0f0962081c07386e9260a0bec723821d1cc1041625b808d021e13a2077c00f1c1211e424a88471b79039e29280e70a4a1f4478640a58872068403e4089898a4cea037cf1306023bea01cc7ed01a6460a007c00f00de00e2038cd1d005e01c43f69325262242e46de400f9e1a00e408a800f030e391c0cb8e9f1e16066c68e83730a4a3c3c25280e30072108c017808d19323c1401a912107a646ac36786d10db21b4c37d87ab230236f40448e7303e220b424b80a481130dcc29185270406014c0718081020a3fcc35c83410b3e1fec33e8759105e0d7a007c00f0a6501de0cd8076807322e4007cf0d00723c2c282808d1e0a03bc297808908f2003c8788d1c801f003c017803522421b443bf8d99022b044478340ef822a11e4077411580723c2c782800f0a0a00bc08b819b0229045e01c8f0b1e0a003c282802f011a01dc08acd1d006a4484368877f1b320fec78383d5203e3c22007c08d084a10ac783800f1a390226044802f0a5e25d2044cf0500723c2c282802f01de108c0888f0707a6045408b8d1d006a022489041178a5e023487841159e0a0444783852f011a1214244847b090e36f41338049014a3a7c0ec81f11ce604548498d1c822b080401791210d9e1c2c2c48f0f21f6391c29181711c89044621b8f1081df3c1401c8f0b0a0a00bc04680ef1e0e003c80f8d1d1e1210ac01a912108f60f5404440ef9e0a00e47858505011a10941e98537026e061c0cb819b014a391c74f8d1d1b7a00d41f1848901134c843684075811a12dc274806f821e3c3201cc65f1e2100be786806f1d3e05cc124811103b201d46de80ef1a3a00bc069805300fe00e4785806f1d3e05cc78886570cc63c4c77d8301022a022436d90c3102e07fc99a8f0e822b0b7c1708a391dad044601c8f0b021f10f478840f9828204f4088851480eb01bc74f807503e6382407c8d1d02ee391c78680390fde3c2a07cc0391e1605cc980843f1e1901d60378e9f02e6023412380751a3a01bc74f8173042e391c0bb91951c1100e60378e9f02e6092401c806f1d3e05cc04681f31c1203e468e8177199e391a07cc075007300e478240e792ba391a026c0d921ca022a01cc173011a00e4211842b00fa347201ccdbd007201bc74f80e70912036402682df21ca466a026c06f1d3e039c24480d9009a076487291c0809b05cc03782451d3d00e60778d1d1b7a3bec01c878101de347477d8dbd009a00e624486df0f32) (ReplayFast.packedGroup 6 0x260476389670b2e18cc898892c81c314bc89d844d08ca25d47f0897a81b74b4427c921700ea483206ccfff0025034e094850e81a30e0c37840ab8686267202dc44f1745014e34a8c58809718dc3bd40399332016c15b40318062034406d803900360d0c70d80ab01a2036c00d803100720d0c3f580e10736125c24e84e10cbe1994394804b132a177c06987a100a5034e34085310c3e2982068c46501b243643d0403980620e6c06d80930072125c86c849d0cbe092c4dc804b01a500e606d8093003a006c00980310736117401185730e46386c34380390516038c6e480d0812702fc05e809312f9038e82680ce80733dfc01c85d281c313e428a921701c2012409c814f0a6d038627c8d1901b700c41cd80db00c1037e63a8a75080e297a06dc02308ca11742308723276a37ea06cc4651b164364169865b1faa057a029d209221900e60098cf100a60e3c63a80d9053600e206cc013162a2d4454f89c7064208dc1418fba80a7004c5438a3114b21a9c318805281ab1f94540827515e1034e00980d1871e11d406b8e98815715440114031806202ac06880d50142027c0698d3f1fd1035e3048bdc81ab48dc06840d38ab60b1c280403188ba03442a8846501a619741978df50cc2089c3f393071bde0e3c666801311ee003c0188c7481a7034c23080d10aa2035412e802b013e41fc24f82c309c2197c2728859260e14c41c78f8e81ab0be404f82c70055034e068846108ba009400c93b51c69034616580230aaa13fc055809f1a5615647008e5e8157436424d82c32045029686e92810a35023e8be8020811b08f445991b481131a447328671122d02160d983a9260d01d6024810d03e204f2037c29b001d016e506840713dd0166277850680ab028444f40539356266201fc3c11ec900de26384bd088900c641b8f96805f0f04756400f9e1a003c21180371a3a00c401c8f09005e10c4785806f1e09003e018803f08320f7c00780891e1900fe78280371a3a00c401c8f09005e12e42628f0b1e1e10ac8908bef0d9e15d450c40379e1a00c401f8e9f011a0292018c03f1d3e00c410b8f0d031600fc08a8e9e80633c1c01f8e9f011a391c01880370a4a3c3c78681a10b0207648a7803f1d3e36f40698084806f00c4029800f1c12391c07f80391e123c1c1ec84ab00b200fc74f808300b6122c02a86fd0f2e42ec3fa84550a76186c03a8f0f0a8239cc05581d903de36f401b808b01ae023c35c8efb05be09448eb40ab807e3a7c10a842303a200649258f0c80eb01d401f8e9f0436023468d40759e0e00e478483d90956391c029805b0826015437e879708aa166c3fa848b084600c40078e0901fe0164041808d19323c4c2ed861d0a863b5c01e86b904aa01d429f8e7280eb016401c8f090106003c70480ff07b200f435c803f1d3e086c046824b001e382401e90bb007e3a7c0ec81ef1b7a09c4047406d87464a9a02ace47001e3824017805480b7003c704802f0f1617cc02ac15b02b245541ac8e73078e3c0a018ce471e0e00e4784800f1c1200bc68e803100aa4b2c02d848a80ab34740298e471e0e00fc74f85251e1e086c02a918d0a5901560078e09006200e47848f07095600bc02a8f0b01be4404036406fa242037c0734055807e0c2c74f4053801e382472380ff00723c2478384ab007e3a7c01780531e163c142418dbd00aa4b2c0b6830b1e1d016e3c5878f0be61b64055930480ab00fc74f804320363c32029c0391e1211ec782403f80ea034403a820700723c240078e09005e3c1401f805b1e1a014c211843f0862347478380db00da1b4c193405380a6141445c4053801e3824782803f00ea00e4784802f00a639cc08081db0a8201bc09640539e0a00e4784800f1c1200bc029821d253e391c07f80d51b7a03840078e0901fe015423c805b00723c2478283d500ea12b41038083005e429c3748797147d014e786805301b214c2070c0db09e903660078d650a35014e7868075045600e4007805301b2485c28d868503fa32e432d87130c56004c34b405380b6003c7048f05007e00e47848075095a081c041802f011a347406d8d2d00a64b2c788915b0cc6457c66288151dbd03667868f0500723c2401780d909ba35146de848301de063c4b140d9807202342748d45093901be422826a80b73c44331865700dd014e01c8f0900ea12b40078e09005e0234029803101b601b436787850ef2016c17d80cf097a12e47898f0707b2122c6c285750c7a116206ac483106901d67868f0f00ea036406a80e101c603c429640e181aa3c3c06c80391e1201d478384ab00b2020c0078e09011a12ec27484792596217c78886630cae3bec78980e106021ba485d884701e335146de40d581aa3c3a071c00f1c12078404240d581b2038c06a80db09ea36f2071c0e3097600e478480751e0e12ac1ec80d91e0a03c439086fd0da2003c704803f00b2020c017808d00da347442f86e905f6041472380ff02ae033c42c82211e0639cc1d890ca820b089497040e380723c2403a8f0709560f6406c8f0501e21e9478580e3117903c63cb80391e1202340788f0b097613a423c876b08a503c63cb876b18f903660878f0500723c2403a8f07005e3c2c071847b1e22110c68e912107121b6203ac0391e12003c0178f0500ea3c2c07180d9084610e468e912101cf))))) (q (q (q (ReplayFast.packedGroup 6 0x3494104420d847a083413682410442020c04087c1239609b43af8739117e01fc174832110da21dc6928031042d090639c88bf00fe2224174832110e108f639c88bf00fe23e411e8889259a21c211ec8f90e7201fc3b28221910a020c04087c12396222c3af8717044601fc692881110fe0ad4425420d8e2e242c040807f0082083439c88bf00fe08849b888708443020c04087c12396242c02082230b4e1c5c45f830f042200c48ea8856843b203c3bb890b08f2088411e821d0482010447c4241810602043e091cb0ebe1d3439c8717117e01fc1368231111619dc692881106ae21f443f8db91095087623c875f043a09b4120421d8446242c020821c84831d7c3a68223048219dc69282cb112d0906485823d01021d7c3a68717044601fc6928fc110220d4419a8241043b0b2c10e424184460a1c165894d042a213c6978903028508f623c875f0e72088c48588db008209b411888890467349416588a6846301fc95b42218f3a088447242258ac6152a111c2231216241411291da844724144858223044b231c3f14223844623fc7bf88f88447242c45f80830d1e166c34f862311f22014317871711ae13dc8ea88668443020c03f8633244108463af8717010201fc6928210843b349445542158f821d7c0408083043a349410a421d8ebe3494453421b88ce03ba10bc87f0f821d3439c8081010601fc13682ed06a21ac431886370cf622b4452854b257a11944544215a39622a2108c811109d0836444881109ee212a104c2cb1149075e3b78362836f3d7475983c91e6906167498e790bba3a2a0bfcda70bba23dc6d6412d836a004c03c812d02fe06147958079158615a436b41859e56001c56881b5025a01e4009817fa452052e27e84f909f60b2416581d7005504b60a584b300f2001c5f1814b0d4a201409683490ebe28a400380131e562b1c5908fe502a70b2c5c0414b800e052c58f8feb100a2c7c0bf8a628297052c03c80131e5616e41ce82cb157d052e1a486d6825b0d2403c8007002604b45d98b0d175618cc1eb869309a6052c3518bc1100a1e74404848e825b001c2598ba914522ed203cc12d030a0d240a98b0f000e3cac8f48805036e2abc03c8ab0836f001c00981b717662c2c2768e2b05962d6421085bf0b7640820dbc0130c6601e495082cb16b506160968007177604b48f488030f7606d40a9812d00263cac0c2820103762a3c55a91d1191a411c0d9822b20be24ca0c2c63302a604b40c286ab16c5054e0968b0f000e004c7958ab3176a18cc2b482cb036e2d72096c0131e56054c104812d05962a5a096c209000e06d4009812d02a608048ec81b5000e471c1068b23128608ec646420d8c661c347a442098026054c16582091fde20143a681b5002604b40a98201000e3cac10681b323a22baa106c20d0ec2029a106c13b23ee1a248e39212841308247958ae2841306ec0a9c1531722054c5a086ab041218cc2b486b30ec63f920a9c2090c66054c355818482a70824319812d036a3cac2b48fef101a203c3e7877702a6225c44a91c7127e08ec8fd85ff099e13547729065079e15ec7c04153841215a431981b5025a471c1ca894d1506054c64a8f48841306d40968007041a165c83a88050e9a08441048afd238e0e54541894702a6325474a4209a0ea20140038209165908360968007036a0834108cb2116ea471c1d592e512c908360968007036a0ac45bd8b27238e0cfc4b340798d2241ec03c412d8692004c0da8f2b041a18cc2fd88af0eda0fdc2df82150d5219a433a869f100620343ab87cf042244c4414811d05962a54443888915a62b5409693190456405c2ff8593079e0ec42bc84d5210d084631985fb07ee3b941084215869236fa108c6ab1485083600386a5100a004c7958ad105961d7c0038b2d1fca2e02104c75f1fc9081e2dc828a84072004811420189f21e5403991f71c0907fe24b849f013a21420fbc9fb046e2ee20f9c25d05f100be1df802e83e30e3c63a8dc714d601bc59541ef84ba00aa0f6c27d0df227d430941e194b208dc4cc41dd907a1c1a0edc597076506e63da865f0165065e78a8914831f28840948c3c831718544ac41878aea285a0c0ccc30c820af415d8e0282f705ec4878237126505ee11d8233134105de7ab81db0eb905b67a58d3c82c345f4009415f8bce233a0aecc93023a367c13685c682b700c446a814901de21bc973806081f303e428e41598c6615a421d415788ca3fa490440ef81de40a20aac34722c50546260878c80a71a3c02940058c9e001209fc6ab1b1104b634c8154809b00ec02641178ad60b841718fb0822b2ffc4f88a0117d504465008b66821f114468741058d2a389a080d04101da4b4207fd2bd08ce11bc066926881e32e84290407da602090403e40e7872e0582071c4e712450386297898501c216c4136921d0d0a3172070c52f12fe14bc35288050e9a0384071913b01ce23540778873120203c490b811d1976252c489862d125103c622686a5100a1f0407f91bb01e103fe48d8fe1123903c635288050f8215ac49485450c5a25da077c03111cd039e07184e101c21a94402852f05624ce4010840d1272154c49840e381c21a942978983100a1a9c3dc896681c31a9440287c10a5e0384071812704da057449289670c6624a2071c6a5100a1f04070852f0562) (ReplayFast.packedGroup 6 0x2a1a01cc6170c22197c32a866102860be494b8d450082276463a8039047a037c76f82b705ca096c1148407046e2eba114c2371791037e9bc81e101be08a41728ec8847b134411e41e598ea0a6c58a8237138d06de52c836d036d046e5d08285050e07945f08e070de2208c923816302360c646d0838083cb19540f2872b072d07960f282cb04be3dfc896425f8caa0e5c32d84c704be131c22481a5006d097e2988d750011079632a83970e5609b40f282598d4a20143a6821683cb019c6218ba7144e035c0f2417b82f616ba0ebc4f703ad0956354917a84a307041b14247848e20143528c42848f0b2c1308c410692301c31787d282eb03942538174815f09fc05742458c5a4a82037c38f00dd090600981f0847b037c9bc8fbe846713ec8a54105820a02ca118c38f1081005e7bf80170e7e081200bc2251efe08c410283b907761854851864709ce054433393b520a2005a102c031040908c60188f7f040a0ee4201422580623dfc352880f0eee20143d8874d0516049c11282230922047406a8356844b0a2c09388dd07521a9440787771e562fdc1128bb724a229a2112c6a5100a1ec48b8863705b62efc1758a6e84472abc5588ab316262ab2110ca010a160fc44e5421d96e628044e64217a1aa31e2108ccb30de1083635288050fa61aa40334209876e1da40ba42058516049a0c2ca49148a3cac515417fa0924992000c001212105ee000878282f300043734015800200520bac00121ad051600086ba827f000484341239ee2463c7be411983ba045e0bd8f2b123d01be0378c74820b067419440dd8556485a057c63507c1023e34f88050e9a023c1ab891100f5023e34f88050e9a43544e88a01170501ee34f88050e9a43544e88b93245a2dda02ac0550d9a27ca033cc6700bf017c57580671e56317a033c07b142e019c5f98a011862023c091899312f5023e04783570eaa203c057408f80be45bc575407b8d4a201403d8c5f114630c40338bf30c2e017c6248fe709da04fc0478b9680f7017c7958aea80bf017c62f807b1862037427b8a01142d037602f8c5f008209b406e9277172d037602f8c5f008209b403d8ec1182a0b2c8c286c518c901ee02f8c5f00ce2fcc6248fe71fde201406e8c15008209b40b78b9700f6190c50b407ba45a01ea06ec06717e646dc4b684f70a2a038406e8bce80bf046402f8bce815f3f9c34f405f80ce2fcc0578c31235a30547f384e10d3e4ce4402860d01ba017a033ca7d18ce1a9440287d50e9a019c62f827b21aa10340848b9715d601ee1658c6480cf319c35288050e9a019c49b806718ce1a94402874d008213dc50b8a01256a30c40be897a80cf319c211806700f6285c5008c31017305f465b406794fa319c136811718c21a3c2118bcf1f96019c08e832115d6050c50b8a010c7630c2033c00114fa319c352880b0e6a0afc14c82c100ce20143a690d50d1e200c3dd87dd11de3afc4b581450cf219ec10283b70ece312405c8105096a41a208bcb490c22169434d8a7d18ce1a944058735084617441368bcf1d7e0cd49238117186213f427d8c330de20a549b68aea822f319c2118a010286285a06ec23b142e447c0918cb10d4a22ec407826d022e1c6457540af94fa09ec2828c67015e3b9431a863315d630540508ebf0cf63d02057cc31142e04a46168c6681470f741f2860e810714cc70a406f967e01bc53a405f823a017a040c11d00a901fe26c802080bf038428e40458d2e3cb463a400987fe15f47eb400192160004402800880030004485800980121a7a006c14b0a29002634888e8800300043af83a0800308243e0874d0e720204041807f042e0004004826d06ae0d4408e867b242e003411882ed04222342006c08101062214112888a8013000410b890b0412201c3e0874d0e7201fc0208127120200241068765110a365c44540098402088a000c2090e9a22fc000826d06ae04741a8867b042e1ce403f921700120034445936f10ed00363e087390102020c03f854b0d621594176884a8013228c14540018412088c10b874d0002006c8bc8901001a1194004883b027602743c889c5034223f2004c7c10e720204041807f001100363a689010f821ce4040808300fe011424e8049242e0026006876511160024425400d8102020c475885b001315942a540018e9a082410a8223000200a401384fb1426209423185b307ce1dcc24b85fd0862268a000c74d0412085c40587dd04460874169806504460b4c0158be1066e0024057808101060474099810d02160d5c906817f213a017c051872901d6433c06080011cde363c6768e7f02f20372000c10b021a088c00680010102189c31485d32256088434d858711ee23fc11e818502ea08cc7478e371d1a33cc7408525057a0a9a0bac66f0cf205d42f2423d917e02041b7837b1cd23a0c1e48e7a82eb002404081851c6239d46738e771cce05e40ba42338bba33ac7368e330fee39f20bfc22305a600ac0868823010201fc6b98da90c4e18a41ca8db3202244ac47f836f02fd08864858007114108761048223043a0b4c5f0421d84121d3479242178596088a10ac689066a3c92106c0810106234c11288ea84131d7c111821d041a082411942118d62152a104c21d041a088c104821504460b2c2328cc5042108263af8208842b0b2c10a42098446)) (q (ReplayFast.packedGroup 6 0x3c2e8826d05960c32069c27514c103462b780d2806f003c8be8036817f411469d8d6e81631a9440283490fa61ab493740ab8a6a041a047c6a903d101ee354884880df1a4c3478b351402270a036ce430b1d01ae4ea8631133d017664182e51909016e0c38a0e809b1a544f0404580121a94020880504da0114026896124dd01363a690d4808b00fc020826d00123dfc763816f1dea2e0201fc07b223600240078ba7204200ee13685d480730d2485886a500822014136874d0fa643541ab89090c5e087201bc009071e004c00783bf007d00be0ee802e801300242be8031001e484401b81510ab6073401c86870cfe1dd42ea4039839a003c2e88ba10de100de9088e551fd1002600785cf00461a14343867f0b52169400483a7058600dc01c8c4f039a071c11a80ab09ce00ec02282f512fa07c2022c5b1007300dc3438009058616942d4867f0d0a08d401c803b802602ac01882fd008100e6007832b187e31d420e805d1cbe0e2c34b838f00de395c5ff40378d0e002412883a6801300e45a180cb01821a140118555001212f401b81430496003c01d80450a62046c0be4045801e0b3201dc537129100de5a1800f0baa131c25e80c1019a16942d4867f2512112401b9129034a2622004c6850046155401c8b4301960ea434385a50cfe003c1958009131a12e424b8c4f0cce0c742d8826d13ce044c0e0810d01ce40e4123803b053a418a01dc4db230a2f7403d900a80131a142aa8b430182003c19584cb09be01b42ea800f0a86002201cc6870b4a19fc3428023001e0cac8968fad0aaa00ec6fa866700720ee47ff84e701da03cc17c806d001305cc3da80088073004c01c403ba25a02f41dd80d900733f8c022400f84be00e413686110e6e00ec0268cf1071e004c11e800e809b00ec39b825f028200e413686170c22013402d911b216201ac3aa86b300f7308c3178c7680d743545d3405ba45e1134858826d188e20143a687b10f820d441ab90d50cf619bc08e89610d42016c03d84730a96030480c830d13ae06cc60c85430ca5016e0d589e304420872026c04d007200ec12f82850c2e18441a380b101a1013639b80390076097c0a0826d0c2e184402684db0afa01ac0478f6f1f0a016c05f8c230902408205fcec702dd016e858805b1b7e12045c0408f8d2e3b1c047817f02de1f3412d857516b901ae01c803b04be0a1430b861100d602c620f80cd05b901c645d869680d700ec12f8039050a09b430b865f00e214c403580b30a8602fc16e407180720e5c14282870466208c032404d80761cdc0a080390b9a0a14143826d0c2e18442808d5b009a1c94505853100d601c494f918d190101c60388543016501ae5f78bff06223fba026c41d22d6107c01389b28077097c01c85cd050a0a1c30b8611009a00ec1a18d5b01be01ac1b58e5f13521c92035c03904be013401d83430b9a0a1c14280df0c22185c280806b1ab61cdc0a080b101d245ac2c28725203212ec17e8a0b06520df41a482470a6206bc4af40e980720a1c142850104be050430b86111a1a15742988b61039a38543788daf032e1c92058c65f0161037e0a88585004502c60388c191b8d01c669a855480d7150c69a910c807718440a080390e6e4a5c12f8617071e004c00781e1007640546a285431946090475a89791d5e48bc0e984251d6100ee01c825f002618440a082850e6e4a5c1c7800f03c234cc026828705be01ac161803b078a089c01181ca80d70b7c17b80e91d4e33ec757803500d500ee1c786170c2200ec0d68241245e0ca40e9403b802618441c7800f03c2185c6da8cfb1d5e00ec0358ea70cc607b40e9824080d714f415d842b01be266411f8a58809b18440a080390e6e4a5c12f861700d602fc05e80c1066211cc026838f00260f1400781e105ea090480a90b700e1013601c82f5016201ac06086110c2e00e420f814104be11cc81683310caa1cdc94b826d074605cc0db82470cbe06e465181d11fa23a446eb8fb5009a3f120dcc1b907fe12ba0dbc0390b9a0a1c1428611252e0b7c4b682331ac20df43058249125d05ce14285310a6e25b41198361042102c632f80390c2205041428737252e4c1c76c8381072e05cc03580bd05260a1c17a80c10c2e107c1ac825f08e640b413682df00ca14c412380b1194606dc0e8c3ff0d2e37443c389fc836f38b47698dd72372398a058c0b30ad901ae308814100721cdc94b825f0c2e306403580cb253e11cc12083bb0fbe02ac44d86f080d7050401c87370586185c2a18611252e097c125806b071e004c1e2800f01620784178807199f63a9c15d81b680d700e4178865f0072097c2e683430afa008c0a0873718320b0c06783590496185c2a186550c224a5c13684cb04ca1074340868d004e0744983806b06fa371c79d8c2307fe3f2c48a811d00e1097e1658141007209b430b873704be2e9c5ee90d50ea61f3c6118a2720aa2ffa12fc7370c2200e40a0826d0c2e311c40687cf100a1d3486a8b6304b72dc45c0905513ad0506705803881070e5c0a08082847b31d40f0823d162a2c1419c83c10e9d08f614d833714b21b8c52441e5806203bc011845b0fce15fa0f0c1e503c100e650186170c22174c38180390c2e3514308823d092a198411480b314c24a5c268423d9ec200e2114c53702fa14c206fca6b0c5e) (q (ReplayFast.packedGroup 6 0x38424b93391036485c40d802511aa027c8a7839704921c040b580cb08ee0b244284035806a007424f809f092e4ce405a88d5033601c42d682c9202101c607c914f206211dc22480cb098605fc038851b16620192038c513072e347c2f58e40806b007424f8099013e125c99c80b5242e13e48c5845d0e6600ac3ef839702de059a00ec01d242e053c05a8031208201d436a80c905b1007605a8423006a02b405f801d029e44ec818847712a211244ab80c101c20a2c07580490a26420c099807081d702d401a913b003a11dc065817f0a3603bc1cb8316803b38fc0a78a1301c213ec00e8027017e02b401a80b5084644ec4819031051a1124038c3972062427408e813d004219842be807106ee3b7c182818519761a5a038c57d07221bcc3f28070815b195405640bf816a02fa056c0b5015a02fe8a7814e815b00d42249031227500d601a851b09fa1a0424b845f016a03ac032873101fa02fc1cb80ac817f0b5449080be81fb3ffc82240eb84c621aa01ac4970c52189c24f84630336117c05a914f009203ac28a85710d16065c224818b016a433c0bf804901c242748a7850508f2108c87b813d0ba603f41cb81191a8600d4758418b8afa1a3494b909d023a02d48a7842309c6045487b85d30cc20e5c76f8185060a1d0c34b40eb893e02d48a7851306b6185422540b58a5e471c81c81310a2a04e43408689016a1dcc270849f092e0b3c31382c90e52433c07580e306b5060e35e8a1523e6284205ac4e1016a471c297814f0316293a05ac52f238e145450990391cb20d840d384e1092e0d6c23b81990306033406580b4834f14bc72c8ff50a2a1a2434286810552168489d419b8d1237c470341978862416201accfb006a38e41ac8d990efa1bec0d3857d072105be27c906702de32bc85281ce81df03bc89d417fa15a05ac27e851a820b00ec24b901f020905865038f73171103ee009806f82b60584308917901f6050c136806f0d3e20143a6817f0cee28044e4417f8cee2ce20b0d17d02b503ee0ad803b02fe058430880130b4e174c40a866d01f6065c40a921721ea011c0c3838f0651061e32b82af241503ee0ad801302c218440bf85a70ba62054336826d169e050c01d806904a6019c0c3819b0a3a146c275869f100a1d343e090f7093e1274266844d0342016c07d41a180ce15942a581b306ae194c0ef81a313d9066e2d38197a5ce43d20c3c03b072614dc12b416182c2056a0bfc03702b505f6007917c82ef3514194415b825a00f65ea803d02ee2d34578805f002643340f38805101e201c3a6877720a62e7c100806704aa20fc171821502b60f2a0bbcb4d00260b2c844403d807a00ea0a2caf124a22a0201ec03d00be27045008b32807b2f54009817702f2433440288030eae2d343e087b10732186c34983370f26079c440803d186e2bc4090917104e2306c15a80670e8e13bc2ec856107d21f4c0a282e30e1e1e644b591492396106c2a34179a1122d320bbc1bb02e74d3486688050ebe45945cf416fa76a087c2ab415d83ca0284161834315e6263c0f981bd0776115a0adc3a901d10546050814f058a067c07685370019046e1658008822b0d0c7ff83a705a206f4067405580aa0b9a089c63510c104461fa803a820f002410d815b029204e403040f3a1c63602073c6170b62138490e92c50b4e2d1c24f407b852e306c0848c2080bf0d640da8bd500be3244093405f8d2647f41ac81b500be287400986930e9a1d7c165934d173e05dc465405f86b206d450e8af101ce017c7f58805101e1d3403d87770cee0b8c51140e786b206d40738031173e1b2c54040e786b206d400980e7143a03cc851846500be08dc6468c5081e70d640da8a1d002603cc1ac82cb269a2e7c70e8fe481e7049c1368359036a287460d8af1107e03cc39d90490ced03ce04382ec81cf0d640da8c6a81bf039411c859281a7066c0d08d451bc9022627c807280ab047402a4059823a2d1201dc08917ee050c5ff805901122fdc01d834901a627ac0a491b7023a25b445d80df0a29034e02c808917ee00ec1a48bff0d4a2014403874d01ce27ac2508149023a034c1ab40e786921ac4010825513b6174c13690d503562da201dcbff00b200ec10586a5100a1f4c5fe86311585037e136822880772ffc0448bf700b2082c00486a5100a1d343e9803b0c5e037c0208cf516c9037e00784f7022a036691a872b0a6d00ee004800f16da00ec86a408980b22ffc10586a5100e02243bd862d17f902265ff91f314c1016602c89f10ad602245ff820b00b227c45fb86a51762203c3bb880d0f9e201c3bd863317de1a44466823720c2230455c8593042615e417f80e502f101665ff808901b22fdc06f80e7158601644aa80f280b30d245ff86a5100a1f043d8805917d503ce1a486a5100a1ec43a687d517ca30b4495850902b9039e56180a1033e0b1407680a10a6e039c41d866503e5039e29b924508ca039a076c13720f103a61d382b3037a080a073c3970a31037e5ff808917ee1a94402820b0f722f8a06ccf2b17ed02265ff820b0d4a203c403877701b2050c530808913d6012c4f88b191751022616f8bff0d4a20143a68a6126d245e46fe8143011200c448680de811327c45ff86a5101a1f3c5f783ff011223045d640df8222272a06ccac317fe1a94402874d0b4e) (ReplayFast.packedGroup 6 0x33203ec07d005a42c203ec02d0d4a201403e87d30c5a2e9203ec6a5100a091435288050e9a435413d802d1511013e01686a5100a1d3440180671c92013c86a807d010602942de8f488107013c35288050e9a435413d8a7680fb157c033404f810609ec02780370d4a2014016807d1c920304523862d1b7d030603385651315020e3528805005a1f540848ba480fb028403e8e3f1f7101f6050811d0c1a09b47a180291f71013e35288050f62020401d806725aa2e22016c0370b7200b467f86a5100a09b4306811d009e0b2c2fa8081007601f44868253019614c4202407d806e16e40168cff0d4a2014136860d023a013c16581d505ea0dfc02389190b7200b401b86a5100a09b4306811d009e0b2c04085f50192020401d89870d4a2014306811d0e9a43546658e4b0456194c4eb404f858a2d12016c037005a013c3a58082809f00b41cb80810182235403e804f0192034c33185371f1d034e01d85370a71032620e901f2145013e29b8249136a2382016c0370d4a2014040802d018216e43e0874d05923fd4064844d08ca118c033818310462404032854b0a8a013c0d9805b034a034a064c5b90592428c30c89a30076127404f8d4517c219cc09140718cca1f0c01b402d806e00b482b82cb00e1031e22f864909ba132a038c349010200ec18e80070d4a203c3bb88050f621d3401b85b9018e019c10692d5178a0f3c06d823721aa01c2063c4650592428c064809f15e500b604080070d4a200c23c80371b1a0b2c1a480cb018e039429d881f08ca0b2406486b71d8e14c400c802d1376328477b8fc71f9e264413985bd0e3a13ac19e86c281cb0d2401b8d8d0596083412c80db8d4a20143d8827b0b824d8a063cd8d2146191c2328667018e0be2065c08100761a9440287b10ebe16e430c90a308ca019c96a81608103020401b80db003a032c16582588197001c01b814f01020b2c04f80db01ca032c03340e5803a09ec0728a72810303bc06d801d0d4a20143a687d50212435430689090062007406d86a5101a1f3c40287b1010211044608a248103036c00e86a5100a1ec43a6805b01023102077c0db003a1a94402880704f641b4075862d06921dea075ca710816265a065c2c90195039635486a501b620142dc840b2351036e79b8036810725c404140cd84f6291a065c1c90193040c280920d24121bbc0ab91a520ce19fc0668235071503060a88036817f155403340b3995e019a052c69113bd00de795803715563aa4795874d19ca28ca01bc0371e56029405983490ad2157c2b580670402036c4d240b3806e04b479580b3017e019c319803115a102fe352880f0eee20343e7870906b20e6455e893d23f64b9482e823b01ca0bfc03683b5042615dc10440b3814a04b435288050b723cac01b87d3115e1aa413680670166237449e8e9d157902ce3548067022e092409392d10202420c90b8935191d029609686a5101e1ddc40687cf100a0d642dc8f2b006e029441c8021022e0e644d6893b157622341e683cf0dc247ec17f8213228605d2052c0211e5602941f64037806e081c09380311e561a9440687cf015b4cb44d888c1157902962dc8204806f029401b8f2b15b5029609b812d0042485c1a1857d02ca172471f80e90772408c74389bc806f029401b408186d215bc50d40378a0a3cac25980ad010200da056ca01134902960968f2b00421a944078777014a02b4033812f0f2a0b4c015813509222af2056c505069214ec74d820c814b04b435288050f620ad403392d50076138474388930b220eec1d182d300560554216868504861e7a006c0e10019020635288050f623cac4d88adb025221e203cc34916222edc8468ab680e300ec4e792d513a5018602e8c8a80bf1f2481b40378062019a01ac0b3088e00ea017c0810eb9007600e8061015a029401a802f258a0c7c34e80e1072a092400985a722fa110c38092e71c9d00be00e803500f24414030802f142202b4033805f0d4601c44024035815a26140308037005e019c89d844d006a0d2c6af40ad815a40e42978061003a053c394909d219e08c2056c4e1015902d619c8ba6815b0d9c1648497003a00bc1b391b700be15f481c852f0a2a284c01b847720620c944df819900260f047b140618c86018203ac55f0fd22b142c74061805e00dc00e91c70afa017c1df806080bf017c34b4061872a21947b1405f80f21bca01bc02f006e018471f807500be019203ac4e3238e027497681fb037a0932030c037005e04cc09d806110761934015814f0142008423188931b9e431a030c02900bf017c1698fb880bf02841698020806f00bc2be80670d52007402f8a150d2e00dc03a852f207204e41b38515058e13ac030844d0a8a1f143fc82d318d901d61ca81dd04923ae201bc01d006e039a02fc01d00f200bc033913b089a004c169921f06ce017c48f8d5f167901c63e0903f099a125c226854511be19ec50488c512e500be35f8e59003a01c4018802f0bf22772038cf37242e1afc72c814f00ea1b540648402805f004c1ca802e803b138400e4035941a0d345c7401d803a127c05a9339229e00d41ad81970892038404f8497028201c403290ff023a01d408583970492350c056845d00621b540b780c9032502b60c1857d07221a5c379805b11e2498a038c0b5003a127c8a7803506b6)))) (q (q (ReplayFast.packedGroup 6 0xd9443d80a30cc215c404d82f880831a6c0208044809b09b41a840458012428c3238015068e0d1409382f9012a026c703885507ba11a441384e902ee00ea020c0091efe287c33082f3024e3cfc0b481f9037e37d201cc87b0c1e185480f40179efe01da00ac039002a3dfc004869b0b5a1a2c851844d09d61a9440287c1000e005c0d880670b6e010200bc69b0b5a1a2c27586a50692013400b8615044a0a8200bc017129d00e600485ad0d361a2c27586a5100a1f047bf8007008a007401c4045801200142d680150d361a2c35288050f823dfc003831b00ca06c4022806709fa0014275869b0c8e428c2e1844d0e22151404981151421019600485ad0d361a2c27586a5100a1f047bf800700730d2432390a319c211340208066802b00247bf803900ca0d2416580090b5a1a6c34584eb0d4a20147bf80070dd61ec43a685d70012186c02c88f5186e306c5cf8c510a1a142c19c82790d22048486a83eb0ff609bc2d18014809b20143e08007009a019a032c5ad0d361a2c27586a5100a1f0400381b100ce16dc026d0a3089a01063798544807300242d6869b0d1613ac35288050f823dfc0038005058a00e427e81b100ce010450882c90ee6011404f8acd093901167bf80070de5010600e869b014203b429b883b05520e5c85740398b5a1a6c34584eb0d4a20343e788050f82001c03880a1116e28dc03386f30a0601d2017c01d0027003c06c4009805e0204020800900720164022800f012e0104004801313ae28045c44013805e01640408041001200e4022800f00261a944078777100a1d3486a875d04da3a242e886870cfe01346028bc510620ea44b880f102c641aa026c02f00b2020402080090072011400786a5100a1d3486a826d0ba21654744875d1006063c503804d141d011635288050e9a039c022806526d226c4402874d180a2b6a032c06b14022a943188b86808b1a94402874d029204741ab826d017100e635288050e9a011408f8065007100260208081005e00240418099185a04a44db86310c6e27e204cc0090d4a20143d8803100ce21e409489b10c622892041c02f0012010404086a5101e1ddc02c8083020e2f1404c823721d22b6a04cc9a70c622812041c02f001234e40404041805e01040048020808300bc04086a5100a1d3404184f71146010467a89e2810700bc39b814301021a94402874d010642fc0208cf5023d020e01785050e6e050c00986a5100a1f0427b81d7189e019c32c89270a0a05540d990ed1856315a040c02f00b2020404c86a5100a1d3410687d303ae020a04cc8a3069102060178081008209b4058926f0356136a040c6a5100a020410687d3006242c2040c6a5100e0d2412a808100cd025e00e80d8810719d435391bf15ed0206017807d803a13e428a851b00db08a429b82530e56197c082402f800e00bc50e856b00da1a9440380071e8e10543bd406d805e01640038a1d00e201b411b8bd480db001c6288f471252401c00e803b18de1a9440687cf100a1d7c3a687170c5e15ac47a82df00da164c2b986f30af215ec26b8d0d195e2e7c0d98bd504f20ce43fe932f104101c60038868805f004c038802f0106001c1a180810d4a01f4402408380260d0c0ae4081869202242db402f810201c40038b9f0d4a20143af874d005d020603b86a5100a001c03ecf47200e1f4a03bc00721a101c601086a5100a001c02c807708f201c403e8b9b0c622a9a03ec6a5100a1d34003807ba6d22bc2038c805000e3d1c02c87d300e201ec5ea4071800e01c4553407b800e31bc15c8af080ef001c7a3848d21a21f4a038c8050e9a001c177936916bd016603b805900e200845448a3313360a0c754407180f600ec03885a70c3601641cc814301f6266c1ac86a50ba6202c406880f14b609b47bf8a770fba1f3c3bb8ebf20c22a1476388c10cf2101c3a285e080f7487c038407780ee0b2c02c407780b20024038c007150101660038a8100b21a94402874d1496019686a826d01e5016602c899b140229ca02cc4f7008209b435288050e9a43545254007869e001a01bd2490ae100b690b8066800f01640038b81000e00b42dc8037181a04b41a186910d3e20143ea880700ca019c044812721be09b445782cb00f501960038037059625a412a4059800e3034348818914d9013e35288050e9a435410e402d8692001c0168ee514e6078c536402d806e001c35288050e9a18b43198c2114da33940a940078d4a20143d88081007600b40278071000e00c403392d500b218b46204059a5a609843e94007806e334402786a5100a00dc0038d8d04da0b0c02c860c800f00dc01686a5100a001c136860d023a38fc90b851b1f7213f404f81ee800f00dc02780070686020417c809f01320b1c5f080650a2a01dc4ff803b017649240ce89a30246197c1944071809e00dc01686b1045a09b403e80711b1a00c4712407d8692001c35288050fc200dc0278343010200ec03e80c1093a027c1638be100ca145410785370262067404b8f150cbe048a03ec0c1092d013e35288050fc200dc027807d0d62020c2cc8add014a0374060c44d1ecd02961a4807c810701f4358822d0d4a20148f986af005a1d7c3a68037010603ac35288050e9a02943ae811d242e013a052c0370d4a20143a6875f005a01f4358822d010615ac4ea4083805e) (ReplayFast.packedGroup 6 0x2d5200bc001188500560008a2680230004570400d800231da005c00114b100260008a0c800f3324033400389f2019a000c009002a000c00b80090022000405089552672199417c837f19fe368a000c001000e00440058c6b173e306c34790750672201440692b90f821f3c08e86f300ce158c1bc803b000e2f5403380170006002400c8c37001a314411d85fe8033000c27780748003001c00886eb0006005c005800900b231ac47a8b9f183643445ea868f20ea0ce435088051016200c40792b90e9a1eec3bb811d04f24354136826f18a200642b985ff207e08ac11784cf0b8a0eb4000401984ee0c741e782c90456207404d81fc800315a444c903f08fa121c26a800109e6167420483da802f000c00484d90d4a20143a68059000e01ec0038b9f00230024008801589b2000a008c017002a0044005805900320a2c1c792971dbe39ac2218c7e803300240018015002e1cbc1688333275a28ec6668059071e198498840178596002200ac003068600241658017002a1cfa00bc0170016001c004800300221a9440287c105964a5c1a1803507520e9c0d981bd007247dc6b791c702fd005e00380090016000c00886a5100a1f04165801705a64a5c1a1803507520e9c0d981bd007220ac63140178d4a203c3bb80070012000c00c80270b220ea400b4015875200d2008c009059600540ad83430016186402c828b002219fc94b801b003e0e2c2949383031a40aa00dc01502b6002c0018009002216d494b85b30d0a0a2c30c80592486006c6e783bd02aa02aa008c003001200540ad800b0022006494b803d0c96192401a8115075202f40488c63026a41e201ec01502b60d0c005800300224a5c004828b0d4a20143e0861900b2001c315844d245e006c39f83a700ce160c37981b31e5a1534625401b8036490c15286c12312177a008c003001200540ad86a5100a1f041a1800b0c32001c01e862b089a0b4c0219243008a26f401580ab00820042022c01502b60d0c005861900060024003879508d218e466e86f306d63e4a021c73f0b220e9c03386f3104a06cc2db8548807b000c004801502b60a2c1a1800b0c32001c3248115006a0ea439f902d0de6035477c40358d4a203c3bb8007002f05145ea40158286000e00a800710d21a94402874d0006002c0038c6b143a2e7c5ea8c510eba4354335811d04da25fc093801d1c7e00ec30c841d080e3df47e381a3046e3b3a001c0090596000a00ac00902fa000e00a800300e100560018015000e2bc200ac0030516049c00e86a5100a1d340058619000e016413a936906ae005401886f30afa3be200ac11d1c7e007401d824f17323bc42038b8a8007005402c8275002e1a94402874d00060d5c86a8217101a1f3c40287c100fa275c5c8815f00cd005e0018009024e03fc00b907f21e9005e0018059002a09d41a486a5100a201c3a683510cea012c027400380b2005413a86a5100a202c403874d0e6a0d4433a803d00060d240258127102a0024005805917760c841608063002e487c01d4017884619b4298917d02da198c01a4003802a016413a86a5100a1d341ab811d242e00f409388150012002c90f866d0076169c00b929711f6005402c82750d4a20143a68357023a0d4433d86750f821ce440383590732136c2be90f504ba012c2e78047030e0ca401a838d08520e5c0c881a300ae016c1c380030ffe06840a69243095a05ec174403d8012005402c8275002e1a94402874d06ae04741a185a7001600c40738067007600f42e9851d0a364a5c3128681270643d487b825d01261c6c07e403d80b209d435288050e9a0d443378357007a04a44f28bc4807b0d2402c82750d4a20143a6835106760cf4337867906ae203c3bb880d0f9e202c3ee87350f62002c4f4818f10c6281c190925121d204ac2ec808d26d60b04181822f07d2000421388e30bc1005e00485a7243a03ea00ac0150012002c623880d0f9e01a40564015824e09b40058c47100a1d343d88357002a005c90f8008802f24d408e8127102a0024005803b00de19b4298822321ea011c01a89f5032a06b40b681a913ee0f2437a401584da002c0048815243e19b40d5921f007620542d3932d0afa43d42e78047030e10a2005c0431efe001c00a803d00120164022800b024e0e3c4138615199a153c2f8896e8017005c0054045802e3dfc1458f7f000e005c0218015007a00240938647104e1854666887b19ee1a0403986eb02f201e2021cf7f000e005401e8009003a433440287c1214601061a4844d08ca019c37988528073019c1a486f30a8e495c426401780120b2c7bf800702e600567bf86a5100a1d3400a801700720cd4344804105e20d4c003811d1b3e146c4ad4041802e00541a38009068a428c4288039013e0cd435288050e9a013417c4039802e00243238015068e0d148518851104a0d0c7bf828b129e34ec9c48347068a002402c865f03fe001c24f819b0092010c4ad8180802f00541a186a5100a3dfc003801700721bac41f87d28073002400a804100720d0c1628cbd0c8e0cd434486a5100a1d7c34d83590c36011479f81691f2e3d948a085571f2606cc1cf8744808b005401c83350d4a20143a68661009a011201cc0092146191c00a869b0b5a0d9401c4041801200548518647066a1a2435288050e9a1a6c02681270082)) (q (ReplayFast.packedGroup 6 0x1f5c01b809100020e1401c405780ae00de007801d0d52012c01b806480af01cc007801d012200040578011016201ac03b805701aa0f8203bc011214611347fd80a480e7003c00e8001011600d40328015007a33943d18753001a1f3c02380b91181018e03e8112808f0014019c003014a3fa4017c0a5000602fa015c02b013600ba014c0030051005e08e86ab01262b14884400f8066003c00b834900c61aac3fc87b72076006a019c0330042007a019c00f00c6005c0688014801f00d400b80330042018c023834900e6009c1fb8001001e1754516801e80e713dc79b80c0808f00cc0318021009e159c02380752591011e13688c901a900ce0318091008e005c01c803300e6188403b88b080e719d400d803d06aa0052023c0170046013c04880630ef61ecc0398c1f1a9e011a039c063012200cc770406380e6018c31b803880c7018c013407380c6009c319862f000205f40064063811a023c0408063000218b400686b10672005c088908b0a22005408e812501420b14039819f20f1023e03180010c6a022c01c408d80c6000431a80388103018c00086350072008c040801e8117008c00f40818036005c6448f370029018e27b80630036005c00a81290186007a031c063001a18c4011803880c7487c29884d902fa2174064808b010a3dfc035806301620202045d17d014a4d52042c0b90ed63f12040c6b10d5a00440048bcb025201da014c029005d01fe8e3807280cf06cc2b980b2805f02ac7d9806680470b2c01a8023010200bc08d800105960034316804b012201fa040c035005e005408d800105960034316804b010101fe019807e810300cc042407f96520062022c0a5015500de05290a2806702ec00b4029821a0d742388146804b15a482d811d21a6145c038803e804300bc03f800781160004019808d0042001c01286350276495405c86a90ff21f3c04781b3054a08ac2c74025805e001c3548033011a022c0008635004a020435486790225009600b803300020fdc0228042804300bc0108029004a00dc34183431c0a16b4851864710020f743d74037805e022c0008635004200cc0468029000e0094148876b017203548518eed089a0e3c0b884eb006d00a60358033011a022c00080070d52076c01e4025804a00a43634033800e02e404a801709de0d2401780210116000431a80331282428a019c06b012a005c1a480070d52000404581db0066002a04ac01d000e00bc010876b012e268c063802f00420b4c00e802f0042025c04a883b10860ef429b8689013a03a418980ec812f00740178021000a0b4485182d308c620ec1de85371c221e42046c349005e00842af800323ee026404b82d31ea2029a045c02f0071011601785b9107e001c3548561006601141fb806981aa4092019c0070ac2022c03483a900660062045c27f0c6a2b2c354800680d309fc31a80070d52158456580190c6a001c35485610f5a1cf413f803322121884115811d074607d43b240338686001c2b086a9005e07641d381b300d2000431a827f204a0a043ad87ad00660fdc1fc83ef06461efc39e91cb0eca0084256808b0c364bca034c02f00fd001e04c802f0042200400380a3015a02ac2648cf8800f00bc010809705a601a4152800680d301a48a080ac80d300bc01080cb1c22025c16980a5013e03d407b8069000f38140158585000d01a605e8349005e008436082a322f2000441f862700d201ac2cb839701aa0232034c0e3072e0354034409f819e02dc10c887500cd025e04b809f0155032e04c800301560b4c8fb809f077902b604c80ac8183044400040bb8252005205cc575003500ee212803a816b135c01d40b1880e00ea033c55700cd02b62ac80668157156c03340a588ca019a051c46b00cd027e2368066813707340334099838a019a04bc4ff00cd02562d981c281271aac301408591e602145ec40918ad60052046cc970dd902261f9803a8103035488e40698076199c774810f00d217dc76f40598062000201fc4d3007500c63198026805f0b2c08d800d00f20d2400087150079008e017800d0d4e000431680790046016401f8031007501662b98d0d00b100fe006802f000218b403c80230d4e437c0389231007d01c690080e0807f016400d8067007e0032018d0df0ff21f3c961837900e1008e017800d000218b403c8031223e01642be8023092e133400686a721a501e603c8081006215f40118cc4810301e4017800d0002020401a4083801a020600f8055803a18b402a826d204201f62af8b9d00cd01e6006802f000218b403c807d009a007c02d895280fb009c0408b9d00fa006a040c035005e0004006862d003615a400686a700fa342c2f88573240201ca03ec00d00ce01648924079801a00bc000862d00f21a9c03a805b259201ee13d803c80f3003400d83430112019c02c803f89e24024013402f805e228c01f4077846e07aa000c00118e101d600080b4807f000401f407380022612038c00103ed01be00080d680d7000463a406980024de2032c0010db9018e000888e80b70004328405980021a5a02bc00118d9013e0008d54809b00041e0404b800234ca024c001120d011e0008b8e808b0004567404380022ee2020c001135d00f60008a8a8073000457c403580022f72013c0011845007e0008ba68037000462c40198002) (q (ReplayFast.packedGroup 5 0x2004c0050002003c001851b0a2a00740364005800a001c000800f003a3dfc451876b017201bc4d180651d9a3dec1728084800f00e431b8026800b001435480b90042001c4d58008800f001401088ed00290016000800f003e006c05c88a309e217b400a4001800e005404880010016009c319800f0036001401a800d0072008c027801f0eb61efc81b8003005a145408e807100ce23ca006c2df000e002c01d4007806a001c00f804f001e000400580270c66006c02485690f721acc3b887cb0eaa00341d783ad00220f3c00b91fb01be233c267800319ca456409f4017801e01fc0024011806a003c002823b00fd0036003804f0002007c00580270c6615a44a240058022003405c855f0d52001400080170eb64a8c3dd928f0035005e00580588023002c0008089004d00360058001001e000c0068023000e20fc0488027011201a4048800f0cea01bc06a8883007e1f342c9400d809e002c000803d02b2009a005c035002e002c006800900320102006c017001a02e43548001002200e400cc00b001a02e43548091000a000431a877b2092410c3de827f268e0d42008c0110c6a26aa00bc00b00360054011800d0016007c037805e801b002c007800d0046000c04880010072035403791591d56012c3e68051005d0036027800f0006002c0008035002a007c037801717b2031431681b3008a003200bc00f00360074005806f003e00540248035002e0b7c027809100020ebc1d68019001a18b481088b51f8608fc13d8579016a04fa00cc00b00de003c00e8005014a428c01989a3203218647674017809e002c000800f000602448ac8038801700d4003804f001e0074000801f00ea002c006805500c600e2005c00f003a001c03a801f009e001400580a1058a20cc0cf803301da14dc042400b801e000401c80d50c6a044c86a855f0ea2011c3ec80570001001601a8037000e017400580a1001e0074000808300ca0014162804701da1dac05c8537072e3e32005c0270ad200dc003800b009a01cc00080270c663b8401a80170031002e01b805d001e100403c814b00161a6c2d686470c0a1854914400b801e00dc02e80790036009401b8007009e00040218159001500960008031001e01ac02980010b2e017401b814b00e60ce4003804f004e016c28f802480e700dc003801e80bb00dc003801f006a000401c827f21aa1d4439e91470079015e91d806a806f00dc04880570002009c319807b2041015e04580370077005401c8027010e035401a806f007614ac190803c8077003c35480030152017428a403780e6003c00e8057007600dc01c80010c6a03542e5403780e6) (ReplayFast.packedGroup 2 0x400788a3000600040078005003a46dc011801512da007c28a80e1069a0032002c0010006004c0074003806a003c00280090006002c054800d004e001c01c806f002a00fc0438061047d003600780030002487490f85b10b5616a421786c9005600a2005c00f1146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34359 : (runProg 6 (evenMask 217) (s34359,get4 s34359 0) p34359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h48 h52 h63 h64 h84 h85 h90 h98 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34359 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z5015,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z5711,Z1765,Z1765⟩,⟨Z2658,(R Z7080 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4201 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u26 Z884 26),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1930,Z6039,Z1930,Z1930⟩,⟨(R u121 Z2956 121),Z7352,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4714 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),Z5423,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6786,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,(R Z7586 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z573,(R (R Z4897 u63 63) u127 127),Z573,Z573⟩,⟨Z1388,(R (R Z5541 u63 63) u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6880 u44 44),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3635,(R Z7754 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z746 71),(R (R Z5050 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),(R (R Z5749 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2743 u21 21),Z7152,(R Z2743 u21 21),(R Z2743 u21 21)⟩⟩,⟨⟨Z293,Z4347,Z293,Z293⟩,⟨Z938,(R (R Z5221 u63 63) u127 127),Z938,Z938⟩,⟨Z1977,(R (R Z6695 u44 44) u52 52),Z1977,Z1977⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7415 u98 98),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),Z4747,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1193,(R Z5455 u107 107),Z1193,Z1193⟩,⟨Z2202,(R Z6810 u98 98),Z2202,Z2202⟩,⟨Z3470,(R Z7616 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z590,(R Z4924 u96 96),Z590,Z590⟩,⟨(R u85 Z1484 85),(R (R Z5580 u63 63) u127 127),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u57 Z2524 57),Z6898,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3677,Z7777,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z785,(R (R Z5102 u84 84) u96 96),Z785,Z785⟩,⟨Z1863,(R (R Z5785 u63 63) u127 127),Z1863,Z1863⟩,⟨(R (R Z2849 u56 56) u63 63),Z7199,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4474,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z5254,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z6735,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,(R Z7463 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R Z489 u90 90),(R Z4800 u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u57 Z1250 57),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,(R Z6839 u28 28),Z2310,Z2310⟩,⟨Z3545,(R Z7707 u98 98),Z3545,Z3545⟩⟩,⟨⟨Z631,Z4960,Z631,Z631⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5612 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2579,(R Z6992 u28 28),Z2579,Z2579⟩,⟨Z3735,Z7824,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4107,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z847 65),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,(R (R Z5831 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u128 (R u120 Z2922 120) 128),(R Z7283 u44 44),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4575,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R (R Z5283 u107 107) u124 124),Z1088,Z1088⟩,⟨(R u120 Z2068 120),Z6761,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3376,Z7515,Z3376,Z3376⟩⟩,⟨⟨Z520,(R (R Z4848 u63 63) u127 127),Z520,Z520⟩,⟨(R Z1364 u28 28),(R Z5517 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),(R (R Z6859 u44 44) u98 98),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3595,(R (R Z7737 u28 28) u44 44),Z3595,Z3595⟩⟩,⟨⟨Z663,(R Z4985 u96 96),Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5661 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),Z7046,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R Z5023 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,(R Z5719 u107 107),Z1779,Z1779⟩,⟨Z2662,(R Z7097 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z268,Z4215,Z268,Z268⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5189 u63 63) u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,Z6075,Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z7378,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4730 u63 63) u124 124) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5431 u96 96),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2145,Z6790,Z2145,Z2145⟩,⟨Z3437,(R Z7591 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z578,(R Z4906 u84 84),Z578,Z578⟩,⟨Z1392,(R (R Z5550 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u48 Z2463 48),Z6885,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3645,(R (R Z7761 u28 28) u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3903 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z754,(R Z5058 u84 84),Z754,Z754⟩,⟨Z1825,(R (R Z5759 u107 107) u124 124),Z1825,Z1825⟩,⟨(R u85 Z2764 85),Z7157,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R Z298 u69 69),Z4391,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z958,Z5231,Z958,Z958⟩,⟨(R u7 Z1987 7),Z6720,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7436 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4755 u84 84) u96 96),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1205 u56 56),Z5460,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2210 u44 44),(R Z6814 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3498,(R (R Z7628 u44 44) u52 52),Z3498,Z3498⟩⟩,⟨⟨Z594,Z4929,Z594,Z594⟩,⟨Z1553,(R Z5587 u96 96),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z6922 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3694,(R Z7800 u98 98),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4046 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5113 u84 84) u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R Z1867 u98 98),(R (R (R Z5795 u63 63) u107 107) u127 127),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2854 120),(R (R Z7249 u28 28) u98 98),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4498,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u85 Z1056 85),Z5260,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u71 Z2023 71),Z6741,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3337,Z7469,Z3337,Z3337⟩⟩,⟨⟨Z493,Z4820,Z493,Z493⟩,⟨(R u121 Z1279 121),(R (R Z5487 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,(R (R Z6844 u28 28) u44 44),Z2319,Z2319⟩,⟨Z3551,Z7713,Z3551,Z3551⟩⟩,⟨⟨Z638,(R (R Z4965 u63 63) u127 127),Z638,Z638⟩,⟨Z1614,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1614,Z1614⟩,⟨(R Z2585 u58 58),(R Z6996 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3758,(R Z7830 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z161,(R Z4131 u84 84),Z161,Z161⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z5142 u84 84),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1909,(R Z5855 u124 124),Z1909,Z1909⟩,⟨(R u57 Z2938 57),(R Z7297 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1097 u21 21) u30 30),(R Z5290 u124 124),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R Z2078 u112 112),(R Z6769 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3384,(R Z7526 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z540,(R Z4859 u107 107),Z540,Z540⟩,⟨Z1373,Z5524,Z1373,Z1373⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6865 u44 44),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3611,(R (R Z7742 u28 28) u98 98),Z3611,Z3611⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4990 u63 63) u96 96) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1714,(R Z5670 u124 124),Z1714,Z1714⟩,⟨Z2642,Z7061,Z2642,Z2642⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z5030,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,Z5728,Z1790,Z1790⟩,⟨(R u120 Z2693 120),(R Z7130 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z284,(R (R Z4249 u63 63) u127 127),Z284,Z284⟩,⟨(R Z915 u90 90),Z5210,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1949,Z6151,Z1949,Z1949⟩,⟨(R u57 Z3021 57),(R Z7392 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4736,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5437 u96 96),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6799,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3446,(R (R Z7595 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨Z582,(R Z4911 u84 84),Z582,Z582⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z5558 u63 63) u107 107) u127 127),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6890,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3656,(R (R Z7765 u28 28) u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3935,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z770,(R (R Z5071 u84 84) u124 124),Z770,Z770⟩,⟨Z1849,(R (R Z5767 u63 63) u127 127),Z1849,Z1849⟩,⟨(R u62 Z2781 62),Z7175,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4419 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z967 u84 84),(R Z5237 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6726,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3191 62),(R Z7446 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z470,Z4770,Z470,Z470⟩,⟨(R u120 Z1224 120),Z5465,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z6829 u28 28),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3505,(R (R Z7689 u28 28) u98 98),Z3505,Z3505⟩⟩,⟨⟨Z598,(R (R Z4936 u63 63) u127 127),Z598,Z598⟩,⟨Z1558,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1558,Z1558⟩,⟨(R u121 Z2548 121),Z6927,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,(R Z7809 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,⟨Z811,(R (R (R Z5118 u84 84) u96 96) u107 107),Z811,Z811⟩,⟨Z1888,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1888,Z1888⟩,⟨Z2864,(R (R Z7255 u28 28) u52 52),Z2864,Z2864⟩⟩,⟨⟨Z334,Z4523,Z334,Z334⟩,⟨(R u85 Z1064 85),(R (R Z5267 u63 63) u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u48 Z2035 48),(R Z6746 u52 52),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3352,(R Z7479 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z500,(R Z4828 u96 96),Z500,Z500⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5504 u124 124),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z6848 u98 98),Z2336,Z2336⟩,⟨Z3568,(R Z7723 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R Z647 u69 69),Z4971,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1659,(R Z5638 u96 96),Z1659,Z1659⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7012 u44 44) u98 98),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3763,(R Z7843 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z165,(R Z4151 u84 84),Z165,Z165⟩,⟨(R u26 Z869 26),(R Z5153 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1920 u69 69),(R (R (R Z5862 u63 63) u124 124) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2942 57),Z7302,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4646 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u85 Z1103 85),(R (R Z5302 u63 63) u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u57 Z2095 57),(R Z6775 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,(R Z7550 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4867 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1377,(R (R Z5531 u63 63) u127 127),Z1377,Z1377⟩,⟨(R u62 Z2368 62),(R Z6870 u44 44),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3615,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3615,Z3615⟩⟩,⟨⟨Z683,(R (R Z5001 u63 63) u127 127),Z683,Z683⟩,⟨Z1723,Z5683,Z1723,Z1723⟩,⟨Z2646,Z7071,Z2646,Z2646⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),Z5043,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u107 107),(R Z5741 u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R Z7135 u28 28) u52 52),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨Z289,(R Z4318 u96 96),Z289,Z289⟩,⟨Z924,Z5216,Z924,Z924⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6411 u28 28),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u57 Z3034 57),(R Z7401 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4741,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),Z5450,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6804 u52 52),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3454,(R Z7607 u98 98),Z3454,Z3454⟩⟩,⟨⟨Z586,(R (R Z4919 u84 84) u124 124),Z586,Z586⟩,⟨Z1447,Z5572,Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z6894,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,(R Z7769 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3974,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u48 Z776 48),(R Z5091 u84 84),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1853,Z5779,Z1853,Z1853⟩,⟨Z2825,(R Z7192 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4446 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z973,(R Z5242 u96 96),Z973,Z973⟩,⟨(R u71 Z2010 71),Z6731,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3319,(R Z7450 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z481,Z4779,Z481,Z481⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5472 u63 63) u127 127),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6833,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3528,(R (R Z7693 u28 28) u44 44),Z3528,Z3528⟩⟩,⟨⟨Z621,Z4955,Z621,Z621⟩,⟨Z1590,(R (R Z5606 u96 96) u124 124),Z1590,Z1590⟩,⟨Z2560,Z6939,Z2560,Z2560⟩,⟨Z3715,(R (R Z7814 u44 44) u98 98),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z827 1),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1897,(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),Z1897,Z1897⟩,⟨(R u120 Z2911 120),(R (R Z7268 u44 44) u98 98),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4566,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5273,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z2053 u56 56),(R Z6756 u98 98),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3359,Z7494,Z3359,Z3359⟩⟩,⟨⟨Z515,(R Z4834 u96 96),Z515,Z515⟩,⟨Z1341,(R Z5510 u96 96),Z1341,Z1341⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6852 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3574,(R (R Z7733 u28 28) u98 98),Z3574,Z3574⟩⟩,⟨⟨Z652,(R Z4979 u96 96),Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5648 u96 96) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R (R Z7032 u44 44) u52 52),Z2629,Z2629⟩,⟨Z3780,(R Z7850 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4182 u84 84) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u26 Z878 26),(R Z5168 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1924,Z5971,Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z7329,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4691 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5312 u63 63) u124 124) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z6782,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3417,(R Z7564 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z551,(R Z4881 u124 124),Z551,Z551⟩,⟨Z1384,Z5536,Z1384,Z1384⟩,⟨(R u48 Z2406 48),Z6875,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3620,(R (R Z7750 u28 28) u44 44),Z3620,Z3620⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5008,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1732,(R (R Z5701 u63 63) u127 127),Z1732,Z1732⟩,⟨Z2652,Z7075,Z2652,Z2652⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z5016,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,Z5713,Z1770,Z1770⟩,⟨Z2659,Z7082,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4202 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z887,(R (R Z5185 u84 84) u124 124),Z887,Z887⟩,⟨Z1931,Z6043,Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z7353 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4718 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1146 7),Z5425,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),Z6787,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3428,(R Z7588 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z574,(R (R Z4900 u63 63) u127 127),Z574,Z574⟩,⟨Z1389,Z5543,Z1389,Z1389⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6881 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3641,(R (R Z7755 u28 28) u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z748 71),(R Z5052 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1818,Z1818⟩,⟨(R Z2744 u21 21),Z7153,(R Z2744 u21 21),(R Z2744 u21 21)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4366 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z940,Z5224,Z940,Z940⟩,⟨(R u7 Z1981 7),Z6713,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7416,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4749 u124 124),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1196,Z5456,Z1196,Z1196⟩,⟨Z2204,Z6811,Z2204,Z2204⟩,⟨Z3471,(R Z7619 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z591,Z4925,Z591,Z591⟩,⟨(R u85 Z1487 85),(R Z5582 u124 124),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2530,(R Z6899 u52 52),Z2530,Z2530⟩,⟨Z3689,(R Z7778 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4014 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z795,(R Z5105 u84 84),Z795,Z795⟩,⟨Z1864,(R (R (R Z5788 u63 63) u124 124) u127 127),Z1864,Z1864⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7200 u52 52),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4478 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u85 Z1051 85),(R (R Z5257 u63 63) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u71 Z2019 71),Z6737,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3327,(R (R Z7464 u44 44) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R Z490 u90 90),Z4802,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 Z1274 121),Z5482,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2313,(R (R Z6840 u28 28) u98 98),Z2313,Z2313⟩,⟨Z3546,(R (R Z7708 u44 44) u98 98),Z3546,Z3546⟩⟩,⟨⟨Z632,Z4961,Z632,Z632⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5613 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z6993 u28 28) u98 98),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3737,(R Z7825 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4117 u63 63) u127 127),Z141,Z141⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5138 u84 84),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1903,(R Z5833 u124 124),Z1903,Z1903⟩,⟨(R u120 Z2923 120),(R Z7287 u44 44),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4586 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1089,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1089,Z1089⟩,⟨Z2069,(R Z6762 u52 52),Z2069,Z2069⟩,⟨Z3378,(R Z7518 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z522,Z4849,Z522,Z522⟩,⟨(R Z1365 u28 28),(R (R (R Z5520 u63 63) u96 96) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2356 62),(R Z6860 u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3596,(R Z7738 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z667,(R Z4986 u96 96),Z667,Z667⟩,⟨(R u65 Z1703 65),(R (R Z5662 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),(R Z7049 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),(R Z5025 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1782,(R Z5721 u107 107),Z1782,Z1782⟩,⟨Z2663,Z7100,Z2663,Z2663⟩⟩,⟨⟨Z269,Z4223,Z269,Z269⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1940,(R Z6087 u44 44),Z1940,Z1940⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7380,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R Z5432 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z6791 u52 52),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3441,(R Z7592 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z579,(R Z4907 u84 84),Z579,Z579⟩,⟨Z1393,(R Z5553 u107 107),Z1393,Z1393⟩,⟨(R u48 Z2469 48),Z6886,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3647,(R Z7762 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z758,(R Z5059 u84 84),Z758,Z758⟩,⟨Z1831,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1831,Z1831⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7163 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4399,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z961,(R (R Z5234 u63 63) u127 127),Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z6721 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7437,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4762 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1206 u56 56),(R Z5462 u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2212 u44 44),Z6815,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3500,(R Z7629 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z595,Z4931,Z595,Z595⟩,⟨Z1554,(R Z5588 u96 96),Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R Z6924 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,(R (R Z7801 u52 52) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1870 u98 98),(R Z5802 u107 107),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2855 120),(R Z7250 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4506 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1058 85),Z5262,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z2024,Z6743,Z2024,Z2024⟩,⟨Z3339,(R Z7470 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z496,Z4822,Z496,Z496⟩,⟨(R u121 Z1280 121),Z5495,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,(R Z6845 u28 28),Z2320,Z2320⟩,⟨Z3563,(R Z7714 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z641,Z4967,Z641,Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R Z6997 u28 28) u44 44),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3759,(R Z7832 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z162,(R Z4142 u84 84),Z162,Z162⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z5146 u84 84) u124 124),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1911,(R (R Z5856 u63 63) u127 127),Z1911,Z1911⟩,⟨(R u57 Z2939 57),(R Z7299 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4627,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1098 u21 21) u30 30),(R (R Z5291 u63 63) u127 127),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨Z2083,Z6772,Z2083,Z2083⟩,⟨Z3385,(R (R Z7527 u28 28) u44 44),Z3385,Z3385⟩⟩,⟨⟨(R Z541 u107 107),Z4860,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1374,Z5527,Z1374,Z1374⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6866,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3612,(R (R Z7743 u28 28) u98 98),Z3612,Z3612⟩⟩,⟨⟨(R Z678 u30 30),Z4991,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1717,(R (R Z5671 u63 63) u127 127),Z1717,Z1717⟩,⟨Z2643,Z7063,Z2643,Z2643⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z5032,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z5730 u124 124),Z1791,Z1791⟩,⟨Z2695,(R Z7132 u28 28),Z2695,Z2695⟩⟩,⟨⟨Z286,(R (R Z4251 u63 63) u127 127),Z286,Z286⟩,⟨(R (R Z916 u84 84) u90 90),Z5211,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1950,Z6159,Z1950,Z1950⟩,⟨(R u57 Z3022 57),Z7396,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4737,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5439 u96 96),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2166,Z6800,Z2166,Z2166⟩,⟨Z3449,(R Z7596 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z583,(R Z4913 u84 84),Z583,Z583⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z5562,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z6891 u28 28),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,⟨Z3658,(R (R Z7766 u28 28) u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3939 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u48 Z771 48),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1850,Z5774,Z1850,Z1850⟩,⟨(R u62 Z2789 62),Z7181,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4422 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z968 u84 84),(R (R Z5238 u96 96) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6727 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7447 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z473,(R Z4771 u96 96),Z473,Z473⟩,⟨(R (R Z1229 u84 84) u96 96),Z5467,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z6830,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3508,(R Z7690 u28 28),Z3508,Z3508⟩⟩,⟨⟨Z599,Z4952,Z599,Z599⟩,⟨Z1559,(R Z5598 u96 96),Z1559,Z1559⟩,⟨(R u121 Z2550 121),Z6931,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3710,(R (R Z7810 u52 52) u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),(R (R Z5119 u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1893,Z1893⟩,⟨(R Z2877 u127 127),Z7262,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4531,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u85 Z1067 85),(R Z5268 u107 107),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u48 Z2041 48),Z6747,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3353,(R Z7483 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z503,(R (R Z4829 u96 96) u107 107),Z503,Z503⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5505 u63 63) u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6849,Z2339,Z2339⟩,⟨Z3569,(R Z7727 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R Z649 u69 69),Z4973,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u1 Z1663 1),(R Z5639 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7017,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3774,(R (R Z7844 u44 44) u52 52),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4154 u84 84) u107 107),Z166,Z166⟩,⟨(R u26 Z873 26),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1921 u69 69),(R (R Z5865 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2943 57),(R Z7322 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4678,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u85 Z1105 85),(R (R Z5306 u63 63) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u57 Z2097 57),Z6778,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3412,(R Z7557 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z546,(R Z4870 u107 107),Z546,Z546⟩,⟨Z1378,Z5532,Z1378,Z1378⟩,⟨Z2401,(R Z6872 u52 52),Z2401,Z2401⟩,⟨Z3616,(R (R Z7747 u28 28) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z689,Z5002,Z689,Z689⟩,⟨Z1724,(R (R Z5686 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2647,(R Z7072 u28 28),Z2647,Z2647⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),(R Z5045 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,(R (R Z5742 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2719,(R Z7145 u98 98),Z2719,Z2719⟩⟩,⟨⟨Z290,Z4325,Z290,Z290⟩,⟨Z926,Z5217,Z926,Z926⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6551 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3059 121),Z7404,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,(R Z4742 u107 107),Z436,Z436⟩,⟨(R u71 Z1175 71),(R Z5452 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6807,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3456,(R (R Z7608 u44 44) u98 98),Z3456,Z3456⟩⟩,⟨⟨Z587,(R (R (R Z4920 u63 63) u84 84) u127 127),Z587,Z587⟩,⟨(R (R Z1469 u21 21) u30 30),Z5573,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u57 Z2518 57),Z6895,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,(R Z7771 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3978 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u48 Z777 48),(R Z5092 u84 84),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1854,(R Z5781 u124 124),Z1854,Z1854⟩,⟨Z2837,Z7195,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z319 71),(R Z4454 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z976,(R Z5243 u96 96),Z976,Z976⟩,⟨(R u71 Z2012 71),Z6732,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3321,(R (R Z7451 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨Z484,Z4780,Z484,Z484⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5473 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2295,Z6834,Z2295,Z2295⟩,⟨Z3530,(R Z7694 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z625,Z4956,Z625,Z625⟩,⟨Z1591,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1591,Z1591⟩,⟨Z2566,Z6941,Z2566,Z2566⟩,⟨Z3716,(R Z7821 u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4099,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,Z5824,Z1898,Z1898⟩,⟨(R u128 (R u120 Z2912 120) 128),(R (R Z7270 u52 52) u98 98),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4567,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5276 u63 63) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z2057,Z6757,Z2057,Z2057⟩,⟨Z3372,(R Z7497 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z517,(R (R Z4836 u96 96) u124 124),Z517,Z517⟩,⟨Z1355,(R Z5511 u96 96),Z1355,Z1355⟩,⟨(R (R Z2346 u110 110) u125 125),Z6853,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3579,(R Z7734 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z653,(R Z4980 u96 96),Z653,Z653⟩,⟨Z1680,(R (R (R Z5649 u63 63) u96 96) u127 127),Z1680,Z1680⟩,⟨Z2630,(R Z7033 u44 44),Z2630,Z2630⟩,⟨Z3786,(R (R Z7851 u44 44) u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u26 Z879 26),(R (R Z5170 u84 84) u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1925,(R Z5991 u28 28),Z1925,Z1925⟩,⟨(R u57 Z2947 57),(R Z7343 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,(R Z4702 u124 124),Z386,Z386⟩,⟨Z1129,(R Z5418 u96 96),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R Z6783 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z557,(R (R Z4882 u63 63) u127 127),Z557,Z557⟩,⟨Z1385,Z5537,Z1385,Z1385⟩,⟨(R u48 Z2408 48),(R Z6876 u52 52),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3627,(R Z7751 u28 28),Z3627,Z3627⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5010 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1734,(R Z5703 u124 124),Z1734,Z1734⟩,⟨Z2655,Z7077,Z2655,Z2655⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z5017,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1771,(R Z5715 u124 124),Z1771,Z1771⟩,⟨Z2660,Z7084,Z2660,Z2660⟩⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨Z897,(R (R (R Z5186 u63 63) u84 84) u127 127),Z897,Z897⟩,⟨Z1935,(R Z6063 u28 28),Z1935,Z1935⟩,⟨(R u121 Z2961 121),(R (R Z7358 u28 28) u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4719 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5429 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6788,Z2136,Z2136⟩,⟨Z3430,(R (R Z7589 u28 28) u98 98),Z3430,Z3430⟩⟩,⟨⟨Z575,(R (R (R Z4903 u63 63) u124 124) u127 127),Z575,Z575⟩,⟨Z1390,Z5545,Z1390,Z1390⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6883 u52 52),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3642,(R Z7756 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3895,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z749 71),(R (R Z5053 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R Z5755 u107 107),Z1819,Z1819⟩,⟨Z2757,(R Z7154 u44 44),Z2757,Z2757⟩⟩,⟨⟨(R Z295 u69 69),Z4379,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z942,Z5225,Z942,Z942⟩,⟨(R u7 Z1984 7),Z6715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7420,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4750 u63 63) u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1199,Z5458,Z1199,Z1199⟩,⟨Z2207,Z6812,Z2207,Z2207⟩,⟨Z3488,(R Z7623 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z592,Z4926,Z592,Z592⟩,⟨(R u85 Z1490 85),(R (R Z5583 u63 63) u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u121 Z2535 121),Z6900,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3690,(R Z7787 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z805 u96 96),(R Z5109 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1865 u98 98),(R Z5792 u107 107),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2851 u63 63),(R Z7205 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4482,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 Z1053 85),Z5258,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u71 Z2021 71),(R Z6738 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3331,(R (R Z7466 u52 52) u98 98),Z3331,Z3331⟩⟩,⟨⟨(R Z491 u90 90),Z4807,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1276 121),Z5484,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2316,(R Z6841 u28 28),Z2316,Z2316⟩,⟨Z3547,(R (R Z7710 u52 52) u98 98),Z3547,Z3547⟩⟩,⟨⟨Z635,Z4962,Z635,Z635⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5616 u63 63) u96 96) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6994 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3739,(R Z7827 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4118 u63 63) u127 127),Z155,Z155⟩,⟨(R u65 Z851 65),(R (R Z5139 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,(R (R Z5834 u63 63) u127 127),Z1905,Z1905⟩,⟨(R u128 (R u120 Z2924 120) 128),(R (R Z7288 u44 44) u52 52),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4587 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1092,Z5286,Z1092,Z1092⟩,⟨(R u120 Z2072 120),Z6764,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3380,(R Z7520 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z525,(R Z4850 u107 107),Z525,Z525⟩,⟨Z1369,Z5521,Z1369,Z1369⟩,⟨(R u62 Z2358 62),(R (R Z6861 u52 52) u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3609,(R (R Z7739 u28 28) u52 52),Z3609,Z3609⟩⟩,⟨⟨(R Z675 u30 30),(R Z4987 u96 96),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1704 65),Z5664,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u52 52),(R Z7058 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),(R (R Z5027 u107 107) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1787,Z1787⟩,⟨Z2664,Z7106,Z2664,Z2664⟩⟩,⟨⟨Z270,Z4237,Z270,Z270⟩,⟨(R Z913 u84 84),Z5208,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1942,Z6099,Z1942,Z1942⟩,⟨Z3018,Z7382,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4733 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R Z5433 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6795,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3443,(R (R Z7593 u28 28) u44 44),Z3443,Z3443⟩⟩,⟨⟨Z580,(R (R Z4908 u84 84) u96 96),Z580,Z580⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5555 u107 107),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),Z6887,(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,⟨Z3649,(R (R Z7763 u28 28) u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,(R Z3923 u96 96),Z35,Z35⟩,⟨(R u48 Z762 48),(R (R Z5060 u84 84) u96 96),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5762,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u62 Z2777 62),(R Z7167 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4407,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z964 u84 84),(R Z5235 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6723 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3181 62),(R Z7444 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z462,(R (R (R Z4767 u63 63) u84 84) u127 127),Z462,Z462⟩,⟨(R Z1207 u56 56),(R (R Z5463 u63 63) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2213 u44 44),(R Z6816 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3501,(R Z7630 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z596,Z4933,Z596,Z596⟩,⟨Z1555,(R Z5590 u96 96),Z1555,Z1555⟩,⟨(R u121 Z2544 121),Z6925,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3703,(R (R Z7804 u44 44) u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5116 u84 84) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1871,(R Z5803 u107 107),Z1871,Z1871⟩,⟨(R u120 Z2858 120),(R (R Z7253 u28 28) u44 44),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4509 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 Z1060 85),Z5264,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z2030,(R Z6744 u44 44),Z2030,Z2030⟩,⟨Z3341,Z7471,Z3341,Z3341⟩⟩,⟨⟨Z497,(R (R Z4825 u63 63) u127 127),Z497,Z497⟩,⟨(R Z1282 u90 90),(R (R Z5498 u63 63) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2321,(R (R Z6846 u28 28) u52 52),Z2321,Z2321⟩,⟨Z3564,(R Z7716 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z644,Z4968,Z644,Z644⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5626 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2590,(R (R Z6999 u28 28) u52 52),Z2590,Z2590⟩,⟨Z3760,(R Z7837 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,(R Z4147 u84 84),Z163,Z163⟩,⟨Z864,(R (R (R Z5147 u63 63) u84 84) u127 127),Z864,Z864⟩,⟨Z1914,(R Z5858 u124 124),Z1914,Z1914⟩,⟨(R u57 Z2940 57),Z7300,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4635,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1101 u21 21) u30 30),Z5299,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u57 Z2086 57),Z6773,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,(R Z7528 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z543 u107 107),Z4863,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1375,Z5528,Z1375,Z1375⟩,⟨(R u62 Z2365 62),(R Z6867 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3613,(R (R (R Z7744 u28 28) u44 44) u98 98),Z3613,Z3613⟩⟩,⟨⟨Z679,Z4998,Z679,Z679⟩,⟨Z1718,(R Z5676 u107 107),Z1718,Z1718⟩,⟨Z2644,Z7068,Z2644,Z2644⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),(R Z5034 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1794,(R (R Z5731 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u120 Z2698 120),(R (R Z7133 u28 28) u44 44),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z287,Z4313,Z287,Z287⟩,⟨Z917,Z5212,Z917,Z917⟩,⟨Z1954,(R Z6195 u28 28),Z1954,Z1954⟩,⟨(R u57 Z3032 57),Z7398,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4738 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5441 u96 96) u124 124),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z6801,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3451,Z7602,Z3451,Z3451⟩⟩,⟨⟨Z584,(R Z4915 u84 84),Z584,Z584⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5564 u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2507,Z6892,Z2507,Z2507⟩,⟨Z3661,(R Z7767 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3955,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u48 Z773 48),(R Z5088 u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1851,Z5775,Z1851,Z1851⟩,⟨(R u62 Z2790 62),Z7182,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4430 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z969,(R Z5239 u96 96),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z6729 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,(R Z7448 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z477,Z4774,Z477,Z477⟩,⟨Z1235,Z5468,Z1235,Z1235⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z6831 u98 98),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3512,(R Z7691 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z609,(R Z4953 u96 96),Z609,Z609⟩,⟨Z1574,(R (R Z5599 u96 96) u107 107),Z1574,Z1574⟩,⟨(R u121 Z2551 121),(R Z6936 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3712,(R (R Z7812 u44 44) u98 98),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4083,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z819 1),(R (R Z5121 u84 84) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1894,(R (R Z5812 u107 107) u124 124),Z1894,Z1894⟩,⟨(R u128 (R u120 Z2909 120) 128),(R Z7265 u98 98),(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4549 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5269,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u48 Z2045 48),Z6749,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3355,(R (R Z7484 u44 44) u52 52),Z3355,Z3355⟩⟩,⟨⟨Z512,(R Z4832 u96 96),Z512,Z512⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5508 u63 63) u124 124) u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6850,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3570,(R (R Z7728 u44 44) u52 52),Z3570,Z3570⟩⟩,⟨⟨(R Z650 u69 69),Z4975,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1666 1),(R (R (R Z5642 u63 63) u96 96) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7020 u52 52),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3776,(R Z7845 u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4158 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u26 Z875 26),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1922 u69 69),(R (R (R Z5868 u63 63) u124 124) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2944 57),(R Z7324 u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4689 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u85 Z1108 85),(R Z5308 u124 124),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u57 Z2099 57),Z6779,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3413,(R Z7561 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z547,(R (R (R Z4875 u63 63) u107 107) u127 127),Z547,Z547⟩,⟨Z1379,(R Z5533 u107 107),Z1379,Z1379⟩,⟨(R u48 Z2402 48),Z6873,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3618,(R Z7748 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R Z700 u110 110),Z5004,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1726,Z5694,Z1726,Z1726⟩,⟨Z2648,Z7073,Z2648,Z2648⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),(R (R Z5046 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),(R (R Z5746 u63 63) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2722,(R Z7147 u98 98),Z2722,Z2722⟩⟩,⟨⟨Z291,Z4327,Z291,Z291⟩,⟨Z928,Z5218,Z928,Z928⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z6555 u28 28) u44 44),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7412,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z440,Z4743,Z440,Z440⟩,⟨Z1182,(R (R Z5453 u63 63) u127 127),Z1182,Z1182⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z6808 u28 28),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3458,(R (R Z7610 u52 52) u98 98),Z3458,Z3458⟩⟩,⟨⟨Z588,Z4922,Z588,Z588⟩,⟨(R Z1470 u30 30),(R Z5575 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2521 57),Z6896,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3672,(R (R Z7772 u44 44) u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u48 Z778 48),(R Z5096 u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1861,(R (R Z5782 u63 63) u127 127),Z1861,Z1861⟩,⟨Z2838,Z7197,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4466 u63 63) u96 96) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z982,(R (R (R Z5246 u63 63) u96 96) u127 127),Z982,Z982⟩,⟨(R u71 Z2013 71),Z6733,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3323,Z7454,Z3323,Z3323⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4783 u63 63) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5475 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2300,(R Z6835 u44 44),Z2300,Z2300⟩,⟨Z3531,(R (R Z7695 u28 28) u52 52),Z3531,Z3531⟩⟩,⟨⟨Z628,(R Z4957 u107 107),Z628,Z628⟩,⟨(R Z1600 u96 96),(R (R Z5608 u96 96) u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2567,(R Z6961 u28 28),Z2567,Z2567⟩,⟨Z3718,Z7822,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R u65 Z843 65) 85),(R Z5128 u84 84),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1899,(R Z5826 u124 124),Z1899,Z1899⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7273,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4570,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5277 u107 107),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u120 Z2059 120),Z6759,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3373,(R Z7499 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z518,(R (R (R Z4837 u63 63) u96 96) u127 127),Z518,Z518⟩,⟨Z1358,(R (R Z5512 u96 96) u107 107),Z1358,Z1358⟩,⟨(R Z2347 u125 125),(R Z6857 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3589,(R Z7735 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z654,(R Z4981 u96 96),Z654,Z654⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z7038,Z2632,Z2632⟩,⟨Z3789,(R Z7852 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4195,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u26 Z881 26),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1927,Z6011,Z1927,Z1927⟩,⟨(R (R u57 Z2948 57) u58 58),Z7346,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z387,(R (R Z4706 u63 63) u127 127),Z387,Z387⟩,⟨(R u7 Z1135 7),Z5420,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6784,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3424,Z7581,Z3424,Z3424⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4890,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1386,Z5538,Z1386,Z1386⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6878 u44 44),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3632,(R (R Z7752 u28 28) u52 52),Z3632,Z3632⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5011 u63 63) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1735,(R (R Z5704 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2656,(R Z7078 u44 44),Z2656,Z2656⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),(R (R Z5020 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,(R (R Z5716 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2661,Z7096,Z2661,Z2661⟩⟩,⟨⟨Z267,Z4213,Z267,Z267⟩,⟨Z909,(R (R Z5188 u84 84) u124 124),Z909,Z909⟩,⟨Z1936,Z6067,Z1936,Z1936⟩,⟨(R u121 Z2962 121),(R Z7370 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4729 u63 63) u124 124) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1149 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2141,(R Z6789 u44 44),Z2141,Z2141⟩,⟨Z3434,(R Z7590 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z576,(R Z4904 u84 84),Z576,Z576⟩,⟨Z1391,Z5547,Z1391,Z1391⟩,⟨(R (R Z2453 u107 107) u127 127),Z6884,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3644,(R (R Z7759 u28 28) u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z751 71),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z5757 u107 107),Z1822,Z1822⟩,⟨(R u85 Z2761 85),(R Z7156 u52 52),(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R Z296 u69 69),Z4383,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z943,Z5229,Z943,Z943⟩,⟨(R u7 Z1986 7),Z6716,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7434 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4753 u84 84),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1203,Z5459,Z1203,Z1203⟩,⟨Z2209,Z6813,Z2209,Z2209⟩,⟨Z3495,(R Z7627 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z593,Z4927,Z593,Z593⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5586 u63 63) u124 124) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z6919,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3691,(R (R Z7799 u44 44) u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4042 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z806 u112 112),(R Z5111 u84 84),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1866 u98 98),(R (R Z5794 u107 107) u124 124),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2852 120),(R Z7217 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4490,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 Z1054 85),(R Z5259 u107 107),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u71 Z2022 71),(R Z6740 u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,Z7468,Z3333,Z3333⟩⟩,⟨⟨(R Z492 u90 90),Z4815,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1277 121),(R Z5486 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2318,(R Z6843 u28 28),Z2318,Z2318⟩,⟨Z3550,Z7712,Z3550,Z3550⟩⟩,⟨⟨Z637,(R Z4964 u124 124),Z637,Z637⟩,⟨(R Z1605 u127 127),(R (R Z5619 u96 96) u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6995 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3756,(R (R Z7828 u44 44) u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4119 u63 63) u127 127),Z160,Z160⟩,⟨(R u65 Z853 65),(R Z5140 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,(R (R (R Z5837 u63 63) u124 124) u127 127),Z1908,Z1908⟩,⟨(R u120 (R Z2927 u118 118) 120),Z7294,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1095,Z5288,Z1095,Z1095⟩,⟨(R u120 Z2075 120),Z6766,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3382,(R Z7524 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z531,(R (R Z4858 u63 63) u127 127),Z531,Z531⟩,⟨Z1372,Z5522,Z1372,Z1372⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6864,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3610,(R (R Z7741 u28 28) u98 98),Z3610,Z3610⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4989 u96 96) u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1706 u98 98),Z5668,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2640,(R Z7060 u98 98),Z2640,Z2640⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z5726,Z1788,Z1788⟩,⟨Z2665,Z7121,Z2665,Z2665⟩⟩,⟨⟨Z272,Z4239,Z272,Z272⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5209 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1945,Z6111,Z1945,Z1945⟩,⟨(R u57 Z3020 57),Z7391,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4734,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R (R Z5434 u96 96) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u58 58),(R Z6796 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3445,(R Z7594 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z581,(R Z4910 u84 84),Z581,Z581⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5557 u107 107) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),Z6888,(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,⟨Z3651,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3931,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u48 Z768 48),(R Z5065 u84 84),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5764,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u62 Z2780 62),(R Z7170 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4418 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z966 u84 84),(R Z5236 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z6725,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3182 62),(R (R Z7445 u28 28) u98 98),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z467,Z4769,Z467,Z467⟩,⟨(R u120 Z1212 120),(R Z5464 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2283,Z6817,Z2283,Z2283⟩,⟨Z3503,(R Z7688 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z597,(R Z4935 u124 124),Z597,Z597⟩,⟨Z1556,(R (R Z5596 u96 96) u124 124),Z1556,Z1556⟩,⟨(R u121 Z2547 121),Z6926,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,(R (R Z7808 u44 44) u98 98),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4067,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5117 u84 84) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1879,(R (R Z5805 u107 107) u124 124),Z1879,Z1879⟩,⟨Z2863,(R Z7254 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4510 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u85 Z1062 85),(R Z5266 u124 124),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u48 Z2032 48),Z6745,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3351,(R Z7472 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z499,(R Z4826 u96 96),Z499,Z499⟩,⟨(R u26 Z1296 26),(R (R Z5502 u63 63) u127 127),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2334,(R Z6847 u28 28),Z2334,Z2334⟩,⟨Z3566,(R Z7719 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R Z646 u69 69),Z4969,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5631 u63 63) u96 96) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7002,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3762,(R (R Z7838 u44 44) u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z164,(R Z4150 u84 84),Z164,Z164⟩,⟨(R u26 Z866 26),(R Z5151 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1919 u69 69),(R (R Z5859 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2941 57),Z7301,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4645 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1102 u30 30),(R Z5301 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),Z6774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,(R (R Z7529 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z544 u107 107),Z4864,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1376,(R Z5530 u124 124),Z1376,Z1376⟩,⟨(R u62 Z2367 62),Z6869,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3614,(R (R Z7745 u28 28) u98 98),Z3614,Z3614⟩⟩,⟨⟨Z680,(R Z5000 u124 124),Z680,Z680⟩,⟨Z1720,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1720,Z1720⟩,⟨Z2645,Z7069,Z2645,Z2645⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),(R (R Z5035 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1797,Z5739,Z1797,Z1797⟩,⟨(R u120 Z2704 120),(R Z7134 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z288,Z4315,Z288,Z288⟩,⟨Z921,(R Z5213 u107 107),Z921,Z921⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z6363 u28 28),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z3033 57),Z7400,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4739,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6802 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3452,(R Z7605 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z585,(R Z4917 u84 84),Z585,Z585⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R Z5565 u63 63) u127 127),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2509 57),(R Z6893 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R (R Z7768 u28 28) u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3971 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 Z774 48),(R (R Z5089 u84 84) u96 96),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1852,(R (R Z5778 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u62 Z2792 62),Z7187,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4431 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z971,(R Z5241 u96 96),Z971,Z971⟩,⟨(R u71 Z2007 71),Z6730,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3318,(R (R Z7449 u28 28) u44 44),Z3318,Z3318⟩⟩,⟨⟨Z479,Z4778,Z479,Z479⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5469,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6832,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3515,(R Z7692 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z620,Z4954,Z620,Z620⟩,⟨(R Z1579 u63 63),(R Z5602 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2556,(R Z6938 u98 98),Z2556,Z2556⟩,⟨Z3713,(R (R (R Z7813 u44 44) u52 52) u98 98),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z825 1),(R (R Z5123 u84 84) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1895,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1895,Z1895⟩,⟨(R u120 Z2910 120),(R Z7267 u98 98),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4551 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5271,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u48 Z2048 48),(R Z6754 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3357,(R Z7491 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z514,(R Z4833 u96 96),Z514,Z514⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5509 u96 96),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6851,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3572,(R Z7729 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4978 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1668 1),(R (R (R Z5646 u63 63) u96 96) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,(R Z7031 u44 44),Z2613,Z2613⟩,⟨Z3778,(R (R Z7849 u44 44) u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z189,(R Z4159 u84 84),Z189,Z189⟩,⟨Z877,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z877,Z877⟩,⟨(R Z1923 u69 69),(R (R (R Z5871 u63 63) u124 124) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2945 57),Z7327,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4690 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,(R (R Z5309 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2105,Z6780,Z2105,Z2105⟩,⟨Z3415,(R (R Z7562 u44 44) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z548,Z4879,Z548,Z548⟩,⟨Z1381,Z5534,Z1381,Z1381⟩,⟨(R u48 Z2403 48),(R Z6874 u44 44),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3619,(R Z7749 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5006,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1729,(R (R Z5697 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2649,(R Z7074 u98 98),Z2649,Z2649⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z745 71),Z5047,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),(R Z5748 u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2725,(R (R Z7150 u52 52) u98 98),Z2725,Z2725⟩⟩,⟨⟨Z292,Z4345,Z292,Z292⟩,⟨Z935,(R Z5220 u124 124),Z935,Z935⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z6615 u44 44) u98 98),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7413 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),Z4745,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1187,Z5454,Z1187,Z1187⟩,⟨Z2200,Z6809,Z2200,Z2200⟩,⟨Z3469,Z7613,Z3469,Z3469⟩⟩,⟨⟨Z589,Z4923,Z589,Z589⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R Z5576 u63 63) u127 127),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u57 Z2522 57),(R Z6897 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3675,Z7776,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z779,(R (R (R Z5101 u63 63) u84 84) u127 127),Z779,Z779⟩,⟨Z1862,(R Z5784 u124 124),Z1862,Z1862⟩,⟨(R Z2848 u56 56),(R Z7198 u44 44),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4467 u63 63) u96 96) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z5248,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z6734,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3325,(R Z7461 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z488,Z4799,Z488,Z488⟩,⟨(R u57 Z1248 57),(R (R Z5479 u107 107) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2304,(R Z6837 u52 52),Z2304,Z2304⟩,⟨Z3534,Z7698,Z3534,Z3534⟩⟩,⟨⟨Z629,Z4958,Z629,Z629⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5611 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2570,Z6985,Z2570,Z2570⟩,⟨Z3733,(R Z7823 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4106,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z845 65),(R (R Z5136 u84 84) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1900,(R (R Z5827 u63 63) u127 127),Z1900,Z1900⟩,⟨(R u128 (R u120 Z2921 120) 128),(R Z7276 u52 52),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4574,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R Z5279 u107 107),Z1076,Z1076⟩,⟨(R u120 Z2062 120),(R Z6760 u44 44),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3375,(R Z7512 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z519,Z4838,Z519,Z519⟩,⟨(R Z1363 u28 28),(R Z5515 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6858 u98 98),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3591,(R Z7736 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z657,(R (R Z4982 u96 96) u107 107),Z657,Z657⟩,⟨(R u65 Z1700 65),Z5653,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,(R Z7043 u28 28),Z2633,Z2633⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4199,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u26 Z882 26),(R (R Z5181 u84 84) u124 124),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1928,Z6031,Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z7347,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4707 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),Z5421,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z6785 u98 98),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7584 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4893 u63 63) u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1387,(R Z5540 u124 124),Z1387,Z1387⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z6879 u44 44) u52 52),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3633,(R Z7753 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z705,Z5013,Z705,Z705⟩,⟨Z1737,(R (R (R Z5707 u63 63) u124 124) u127 127),Z1737,Z1737⟩,⟨Z2657,Z7079,Z2657,Z2657⟩,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34359 ok34359)
