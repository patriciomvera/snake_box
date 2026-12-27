import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31764 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 1105960) (lf 548899) (lf 548899)) (node (lf 1333122667527872548) (lf 100067101294636) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 62128917192777) (lf 1080983764853276744) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 7969732111551181389844) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980775231620) (lf 1008922873824018516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 16442818572) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 1071947978161913894) (lf 8121147447) (lf 8121147447))) (node (node (lf 819742003734659206) (lf 1117009263874179096) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592305) (lf 139652339056726) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701915) (lf 10335617050) (lf 69825498701915) (lf 69825498701915)) (lf 3277079)) (node (node (lf 53330676293661) (lf 1116987273641295912) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259987013) (lf 1035933474257109050) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099008066820260004) (lf 13288407110) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 1144008871808172039) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 7527091331768779194412) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 8486457149184428113996) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735727) (lf 101165136936982) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600842271574581133446) (lf 10469212184) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 15435874362) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 16443179112) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577650871) (lf 999903583229689918) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407194837147) (lf 1080990361923141656) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 131956831289446) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612319) (lf 104464611000356) (lf 140202699612319) (lf 140202699612319)) (lf 3309863)) (node (node (lf 8265006124671624773776) (lf 864791188308672552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12175256455500754599946) (lf 1144037459110920250) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726941383) (lf 6124994649384040972300) (lf 135805726941383) (lf 135805726941383)) (lf 3309935))) (node (node (node (lf 581639) (lf 14630469643) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 954857684640268332) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 9150548947436481200212) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792661942320) (lf 6493992588950267789338) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10134659219) (lf 12214255640) (lf 10134659219) (lf 10134659219)) (node (lf 4228341787) (lf 14227767368) (lf 4228341787) (lf 4228341787)) (node (lf 52232909840411) (lf 108861046964236) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563640414) (lf 122058139566174) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 86322065875085) (lf 119857237147676) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412128261) (lf 8265006136212335362102) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457250336) (lf 108863060230186) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195205)) (node (node (lf 15235113123) (lf 116553870278696) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 8855392024062220468288) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454243881) (lf 738667311682322444) (lf 62129454243881) (lf 62129454243881)) (lf 3473785))) (node (node (node (lf 81000833945388945089052676) (lf 1008906381149601846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 9371900847131911159852) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441748119) (lf 8486511200076538052698) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 101166076461092) (lf 2007251) (lf 2007251))) (node (node (lf 85771907383428) (lf 4832313368) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576148527) (lf 136353133035596) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253801626) (lf 87970996813846) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 1071965570347958342) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 963856087936204828) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 8265105215404137693238) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789603) (lf 14899675230) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 88858040197222780681601030) (lf 1080980466318344232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 981901273039798344) (lf 6376005711) (lf 6376005711)) (node (lf 16040960171) (lf 7231817312605183361044) (lf 16040960171) (lf 16040960171)) (lf 1105944)))) (node (node (node (node (lf 1204357) (lf 100059182333963) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 112161729380396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 1035951066443415624) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 81370840432660) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 1035945571099918422) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 126456051843126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 16443113520) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 882798992432857130) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551422750854) (lf 1035945568885194776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691389105) (lf 131956025983066) (lf 106115691389105) (lf 106115691389105)) (node (lf 105784551419033653416149022) (lf 12349341728) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424537)) (node (node (lf 87046200935750735069642768) (lf 589864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852101) (lf 117653516124218) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 14496235600) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 475147) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693907620) (lf 9371765739143089799212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522516036) (lf 8265123241897275113548) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114718415) (lf 891795196571336726) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 1008892084880637976) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 12885491776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 134703731245130) (lf 66526426767385) (lf 66526426767385)) (node (lf 206716307161176) (lf 107764488405060) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 981871590655615114) (lf 1035913683047612444) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13624729795) (lf 139654083887216) (lf 13624729795) (lf 13624729795)) (node (lf 8265145767599913156766) (lf 118758262374436) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457321)) (node (node (lf 2617548835) (lf 1144014369366392872) (lf 2617548835) (lf 2617548835)) (node (lf 14698520779) (lf 954868679756546112) (lf 14698520779) (lf 14698520779)) (node (lf 1108016365720846534) (lf 7231817308207136849932) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457393))) (node (node (node (lf 1138699) (lf 15301959780) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 1026915279751938092) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 9150593983432754987092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175186156) (lf 8191327230915257237530) (lf 16175186156) (lf 16175186156))) (node (node (lf 10403111059) (lf 13690830872) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 15301640264) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 82473304375316) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140204310388959) (lf 8781541996272953114686) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 720662262378037388) (lf 131951865233436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182403) (lf 954863182198407222) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025179297) (lf 107763951239216) (lf 123710025179297) (lf 123710025179297)) (lf 3293511)) (node (node (lf 125905692565667) (lf 131948912115752) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 8855473088855513284672) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642341) (lf 792710507210866700) (lf 66528037642341) (lf 66528037642341)) (lf 3219847))) (node (node (node (lf 95117487743109) (lf 139646432919563) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607917) (lf 9371954890327439704108) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415303) (lf 8486529217773582450784) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 891813892429758502) (lf 2023603) (lf 2023603))) (node (node (lf 116558702747780) (lf 116553870278680) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117047) (lf 123159530176596) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832853205) (lf 12349259798) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 1071975465952673872) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 1035913683047874588) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 8265123229802647207990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 122058542137406) (lf 1859779) (lf 1859779)) (lf 3473749)) (node (node (lf 100617059360931) (lf 1117010363385823272) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449862223) (lf 1080980466318344264) (lf 7449862223) (lf 7449862223)) (node (lf 16040681643) (lf 6051252713483388846100) (lf 16040681643) (lf 16040681643)) (lf 112159246352408)))) (node (node (node (node (lf 1335431) (lf 123154362794024) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1035953265466703944) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574799) (lf 6272631657866327261206) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433739) (lf 1035951068658057312) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 12885426234) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 2007120) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 972878686393663536) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233365) (lf 1144034160575987736) (lf 48930482233365) (lf 48930482233365)) (node (lf 869299194036617376) (lf 126458870415456) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025195679) (lf 10738073632) (lf 123710025195679) (lf 123710025195679)) (lf 3244315)) (node (node (lf 123708011454623) (lf 14630469672) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877828) (lf 126450682888250) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 65428391780423) (lf 14496366680) (lf 65428391780423) (lf 65428391780423)) (lf 3424613))) (node (node (node (lf 13221601413) (lf 1105992) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 1080958476085575724) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237843) (lf 8486529206778466173004) (lf 121510599237843) (lf 121510599237843)) (node (lf 9372026984762097385646) (lf 6051252716781923729434) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805715085) (lf 327704) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 119859653066816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930389) (lf 84671790792716) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905708437688) (lf 1071965575314260038) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236565) (lf 9150359765465805717532) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 954863182198292534) (lf 15235375299) (lf 15235375299)) (node (lf 9371950412022486253726) (lf 96768163708966) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309873)) (node (node (lf 11208532131) (lf 136347495383080) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 1116998268757803072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108016365720617126) (lf 6051252709085342334988) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391859))) (node (node (node (lf 614411) (lf 16643981319) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 7896125292435443646508) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8412724221582542372950) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175169712) (lf 6272640672762163413028) (lf 16175169712) (lf 16175169712))) (node (node (lf 14161240211) (lf 15033171992) (lf 14161240211) (lf 14161240211)) (node (lf 483357) (lf 17046683720) (lf 483357) (lf 483357)) (node (lf 122610379350171) (lf 91269397528596) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204243271902) (lf 7969885260326791331908) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 990879889489035404) (lf 85766739279900) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182341) (lf 1116992771199664182) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709958095008) (lf 11812012080) (lf 123709958095008) (lf 123709958095008)) (lf 3457353)) (node (node (lf 1026915284114751620) (lf 1026932871938015272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 981896874993221704) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66527500738601) (lf 101164465848332) (lf 66527500738601) (lf 66527500738601)) (lf 3408255))) (node (node (node (lf 95118293049477) (lf 1035933476472012864) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080969475564880044) (lf 9150666019036560490540) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 118211661586583) (lf 9371981940512506298464) (lf 118211661586583) (lf 118211661586583)) (node (lf 1108019663920054450) (lf 7305766428382346068006) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47830836387863) (lf 126450682888216) (lf 47830836387863) (lf 47830836387863)) (node (lf 140200551833759) (lf 136353669906516) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 118757322850326) (lf 15101305037) (lf 15101305037)) (lf 3211535)) (node (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 127008023109831) (lf 8855446061760190873654) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603338648727339076) (lf 13153992772) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424599)) (node (node (lf 1035927981061849222) (lf 1080987063388209192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 1008923970718318664) (lf 14966972615) (lf 14966972615)) (node (lf 130857723052202) (lf 7231844334202947633172) (lf 130857723052202) (lf 130857723052202)) (lf 125353386082328)))) (node (node (node (node (lf 1597579) (lf 11543085067) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 1080990361923141704) (lf 14698602707) (lf 14698602707)) (node (lf 16175194319) (lf 747680006884605974) (lf 16175194319) (lf 16175194319))) (node (node (lf 1695879) (lf 1080990363466727526) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 14362001466) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 134702523777060) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783959) (lf 96764003221552) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 1117015860944044056) (lf 1269787) (lf 1269787)) (node (lf 106115221553312) (lf 126459138850916) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610245099727) (lf 91270471270436) (lf 122610245099727) (lf 122610245099727)) (lf 3195173)) (node (node (lf 123708011454609) (lf 16107044904) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 1144026463994478650) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 828743704692031500) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359079))) (node (node (node (lf 882795696851353733) (lf 13691347020) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 4228243495) (lf 8043645201829859950636) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 9150666036628746534988) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856716849) (lf 7305631313796454940698) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 11543085080) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 131954281152576) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006221012) (lf 93467883945996) (lf 136354006221012) (lf 136354006221012)) (node (lf 2007261) (lf 12348883024) (lf 2007261) (lf 2007261))) (node (node (lf 2214830093) (lf 10469572636) (lf 2214830093) (lf 2214830093)) (node (lf 46734412161093) (lf 1116992771199549494) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 118758396592166) (lf 53332689952801) (lf 53332689952801)) (lf 3309887)) (node (node (lf 11476983971) (lf 1008911876090232872) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 8412634137495366893632) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 7305631306099873546252) (lf 57731273498697) (lf 57731273498697)) (lf 3375481))) (node (node (node (lf 1663115) (lf 17046683659) (lf 1663115) (lf 1663115)) (node (lf 62126769446953) (lf 9150503889449974857772) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151174) (lf 9371972927815693402198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811059) (lf 765702103586127908) (lf 811059) (lf 811059))) (node (node (lf 10182728842672787832836) (lf 16643981336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 108861583835156) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148553160883421374) (lf 972885278631592004) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2080595991) (lf 8855301932278463594524) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 9371864823832450269238) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6913040483) (lf 13289062470) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 1368103) (lf 981901273039798312) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 1080976068271767624) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129453998121) (lf 6051225691885624573972) (lf 62129453998121) (lf 62129453998121)) (lf 123154362793995))) (node (node (node (lf 6346382602072256233604) (lf 126452897726536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564863632) (lf 105565330604086) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002144061571222) (lf 9371981942711529554020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 891803991053746214) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 1008918473160097816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019871287591070) (lf 125358687682646) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832738461) (lf 12349292570) (lf 14832738461) (lf 14832738461)) (lf 3178773)) (node (node (lf 8191210140627843104918) (lf 11543085096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575865442438) (lf 8855473083357955145782) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130307497681061) (lf 111063962566726) (lf 130307497681061) (lf 130307497681061)) (lf 3391835)) (node (node (lf 57727112241189) (lf 1117018059967332392) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434569) (lf 1144031961552699464) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941733) (lf 6125057704176870785044) (lf 1941733) (lf 1941733)) (lf 139647037456408))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 327691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 11543199788) (lf 11745468587) (lf 11745468587)) (node (lf 53331750363153) (lf 1117012562409111624) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177901) (lf 972878684514615316) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370723245044590002182) (lf 1117009264881107028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100067571941522) (lf 119858981978166) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287348821) (lf 16442982432) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 972868785957175334) (lf 8523800679) (lf 8523800679))) (node (node (lf 963857191810515078) (lf 981902372551442456) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592289) (lf 123159932829786) (lf 4362592289) (lf 4362592289)) (node (lf 69825498701911) (lf 90170691190816) (lf 69825498701911) (lf 69825498701911)) (lf 3293463)) (node (node (lf 53328528744465) (lf 12214255656) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933703852103) (lf 1080969471201902650) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099004218327990436) (lf 130855172161606) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 12214919222) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 8264961094718503436332) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 8855392030659290234956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114718439) (lf 7969876227838769135638) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 819740897712504856) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 16107044922) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 134702925938750) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 104465953521726) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 10469310492) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579599) (lf 107763145932836) (lf 140202699579599) (lf 140202699579599)) (lf 3375401)) (node (node (lf 1008911880453079184) (lf 1008906378532012072) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 120410416455883) (lf 1035953265466703930) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941351) (lf 6051225687487578062860) (lf 135805726941351) (lf 135805726941351)) (lf 3375473))) (node (node (node (lf 1237127) (lf 14630871130) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 963864884029227052) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 8412697198885266473044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488242360368) (lf 972878684917268506) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403094675) (lf 475160) (lf 10403094675) (lf 10403094675)) (node (lf 3959840795) (lf 14362001480) (lf 3959840795) (lf 3959840795)) (node (lf 50033349713947) (lf 111060070252556) (lf 50033349713947) (lf 50033349713947)) (node (lf 1720444884563640382) (lf 130854232637544) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223348365) (lf 123155772080156) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 8486367065097252634678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401054597152) (lf 11409162282) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211591)) (node (node (lf 1351717) (lf 119852807815208) (lf 1351717) (lf 1351717)) (node (lf 1495239061920055308) (lf 9150539929242110165056) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 66527500755017) (lf 828755799320117260) (lf 66527500755017) (lf 66527500755017)) (lf 3506553))) (node (node (node (lf 81000834017446539126980612) (lf 1116992772206690358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 8486511174787770613804) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 9371972930014716657754) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 882795693897973796) (lf 2007219) (lf 2007219))) (node (node (lf 954848892909928580) (lf 963875879145439256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 139651667968076) (lf 69823216705591) (lf 69823216705591)) (node (lf 990912328639266970) (lf 90170020102166) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 972886378143219782) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 981870486714122268) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 8412679167994082541622) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892579) (lf 1507432) (lf 1892579) (lf 1892579)) (lf 3375445)) (node (node (lf 88859811084653856798556166) (lf 1117009263874179112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 1008922871206674504) (lf 7449747535) (lf 7449747535)) (node (lf 15906463915) (lf 7305604288900155785236) (lf 15906463915) (lf 15906463915)) (lf 1138712)))) (node (node (node (node (lf 1335429) (lf 105562176487464) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1080987063388209224) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 8191327227616722354196) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1080981567373705302) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 131953610063926) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 2007224) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798647) (lf 93465468338218) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768341) (lf 1117010363385823256) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389089) (lf 136354072559706) (lf 106115691389089) (lf 106115691389089)) (node (lf 105785658228184424395685918) (lf 104464342564896) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473689)) (node (node (lf 87046201075363972919820304) (lf 13690830888) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874309) (lf 119852807815226) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 14898937936) (lf 61029942616135) (lf 61029942616135)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 1138746) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 864785690750566444) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522515988) (lf 8486511192379956658252) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114718383) (lf 82470352060438) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 1026906483658555416) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 112163071557696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 134704670769240) (lf 123709622509781) (lf 123709622509781)) (node (lf 206716307046488) (lf 972886383511928902) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 981870491076804746) (lf 1116978477548240924) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161600707) (lf 139654620758136) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161194654) (lf 122056797306916) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3522857)) (node (node (lf 2886000675) (lf 105557411708968) (lf 2886000675) (lf 2886000675)) (node (lf 13893198019) (lf 1008911876090298432) (lf 13893198019) (lf 13893198019)) (node (lf 1108016365720846502) (lf 7305604284502109274124) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023))) (node (node (node (lf 106507) (lf 15436144742) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1035922479140896812) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834291348) (lf 8855473099850629562452) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507124990128) (lf 101165808025632) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12013723795) (lf 14227767320) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 15435874376) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558295504352788506) (lf 84672327663636) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140204310388927) (lf 972881979022901310) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 990879889489084564) (lf 136349911810076) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377247941) (lf 963870381587365942) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890961569) (lf 108863462883376) (lf 123709890961569) (lf 123709890961569)) (lf 3342663)) (node (node (lf 125905692565637) (lf 136347495497768) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793800333) (lf 9371981922920320254016) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454227529) (lf 882806691430170636) (lf 62129454227529) (lf 62129454227529)) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 105562176553024) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 9371972904725949218860) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 9371972933313251541088) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 999900283486847014) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 117653516124184) (lf 1237015) (lf 1237015)) (node (lf 140200686117039) (lf 125358553464916) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853197) (lf 107762206408726) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 130849266532432) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 1080949679992668188) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 8412697182392592056374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859747) (lf 12751536190) (lf 1859747) (lf 1859747)) (lf 3490133)) (node (node (lf 127005875298467) (lf 1008926169741606952) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 1117009263874179144) (lf 13893198023) (lf 13893198023)) (node (lf 15235375275) (lf 6125039689778361270292) (lf 15235375275) (lf 15235375275)) (lf 116557292929048)))) (node (node (node (node (lf 1597575) (lf 123151745089547) (lf 1597575) (lf 1597575)) (node (lf 3288703013) (lf 125355869110316) (lf 3288703013) (lf 3288703013)) (node (lf 14698586323) (lf 1080989262411497544) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538181550126) (lf 6493992586751244533782) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 1080987064931844192) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 589882) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 2007144) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712130775) (lf 101166881767472) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573015638421454868) (lf 1026943867054456856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115624272048) (lf 131956428636256) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202833862871) (lf 118757993938976) (lf 140202833862871) (lf 140202833862871)) (lf 3178785)) (node (node (lf 106113677893777) (lf 15033172008) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101460473106039095364) (lf 131948912115770) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61029808136231) (lf 14899019870) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 589835) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1144008871808286764) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 9150611993433217990732) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 828750302701420570) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 105557411561496) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 123158187999296) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454570708) (lf 87970325725196) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1121531563521802424) (lf 111063023091786) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888236557) (lf 100066027552796) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 1008906378532044854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 12349390886) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 11476967587) (lf 139646432919592) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1144019866924679232) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 828750301761896460) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627))) (node (node (node (lf 1155211) (lf 16643981323) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 8265060173910305767468) (lf 35737416605737) (lf 35737416605737)) (node (lf 47834326425623) (lf 8486511197877514797142) (lf 47834326425623) (lf 47834326425623)) (node (lf 974947) (lf 747687705076613156) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 15301640216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532525) (lf 116561923440716) (lf 532525) (lf 532525)) (node (lf 121510733439179) (lf 96766955749396) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204243271870) (lf 891820485338775620) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846491) (lf 1080949679992553500) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276964839618) (lf 1144014369366540342) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123709958062240) (lf 130853695766576) (lf 123709958062240) (lf 123709958062240)) (lf 3490121)) (node (node (lf 125355399856260) (lf 1080976068271767592) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062962225558880396) (lf 1008918473160097864) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 57731139051561) (lf 891789699013197836) (lf 57731139051561) (lf 57731139051561)) (lf 3441023))) (node (node (node (lf 112710479093893) (lf 116557292929096) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080961229026328720) (lf 9372026947921477763116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068487) (lf 9150666047623862812768) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040053) (lf 855775195645329446) (lf 2040053) (lf 2040053))) (node (node (lf 47832447000599) (lf 131948912115736) (lf 47832447000599) (lf 47832447000599)) (node (lf 864796144030826654) (lf 139652204838996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101304989) (lf 122055857782806) (lf 15101304989) (lf 15101304989)) (lf 3244303)) (node (node (lf 12819095703) (lf 8486529180390187106332) (lf 12819095703) (lf 12819095703)) (node (lf 963883583311200390) (lf 9150593966940080570422) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1603338648727339044) (lf 118760409858116) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490135)) (node (node (lf 1035927981531652230) (lf 1117015860944044072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 1026938369496236104) (lf 16040714439) (lf 16040714439)) (node (lf 129757540335786) (lf 7305631310497920057364) (lf 129757540335786) (lf 129757540335786)) (lf 126452897726488)))) (node (node (node (node (lf 1335443) (lf 11543863340) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 139649520484396) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1117019159478976584) (lf 14430134467) (lf 14430134467)) (node (lf 16175194287) (lf 7969741119849947774998) (lf 16175194287) (lf 16175194287))) (node (node (lf 1433759) (lf 1117019160485757030) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 14630469690) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 16443179088) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783927) (lf 972874283515314224) (lf 17114783927) (lf 17114783927))) (node (node (lf 50031738724379) (lf 1144037459110920216) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 131956697071716) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 93469494558756) (lf 140202699612375) (lf 140202699612375)) (lf 3211559)) (node (node (lf 864779649745649808) (lf 16643981352) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 50033081294923) (lf 1008922871206674490) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143526599) (lf 7010429357724455305228) (lf 131407143526599) (lf 131407143526599)) (lf 3424615))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 8265006130714777223212) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 8043744303011894837332) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129454063665) (lf 720660608143589402) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 94562832187416) (lf 1543675923) (lf 1543675923)) (node (lf 16644513974) (lf 136352327729216) (lf 16644513974) (lf 16644513974)) (node (lf 136354476007638) (lf 96766418878476) (lf 136354476007638) (lf 136354476007638)) (node (lf 1941725) (lf 999917876880851032) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397525) (lf 112160655638556) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 7527136373262611120182) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 122056931524646) (lf 53332287299617) (lf 53332287299617)) (lf 3350935)) (node (node (lf 12013854883) (lf 1035933474257109032) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 9371864829330008408128) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498665) (lf 720652911562194956) (lf 57731273498665) (lf 57731273498665)) (lf 3408249))) (node (node (node (lf 1155085) (lf 100064618299446) (lf 1155085) (lf 1155085)) (node (lf 62125695639569) (lf 9371864818334892130348) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151126) (lf 8855473100950141190230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1666396739890462770) (lf 828759099465662500) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83418980732527781374738436) (lf 17046683672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356244535) (lf 125358016593996) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 9932767252) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 999906876395864132) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 9150449837458353291292) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 7896161326730020814902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 13557497930) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 30239321546787) (lf 1008922871206674472) (lf 30239321546787) (lf 30239321546787)) (node (lf 1695823) (lf 1117004865827602504) (lf 1695823) (lf 1695823)) (node (lf 66527500509225) (lf 6125012668180596998164) (lf 66527500509225) (lf 66527500509225)) (lf 85770966892568))) (node (node (node (lf 7526974222789667537028) (lf 139646433034251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 12214403126) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 9150666049822886068324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 8191246172719034187814) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985488019) (lf 1080976068271767576) (lf 100615985488019) (lf 100615985488019)) (node (lf 9371810785588483047582) (lf 126458199326806) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8265136760400524181660) (lf 107762474844186) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227925)) (node (node (lf 1318945) (lf 94561892663336) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 9371981917422762115126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 13288210502) (lf 125909316706469) (lf 125909316706469)) (lf 3440987)) (node (node (lf 57727649128487) (lf 1080990361923141672) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750395977) (lf 1008926169741606984) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941709) (lf 7231862348601457147924) (lf 1941709) (lf 1941709)) (lf 10470088732))))) (node (node (node (node (node (lf 1106053) (lf 1138728) (lf 1106053) (lf 1106053)) (node (lf 11611234467) (lf 105564659515436) (lf 11611234467) (lf 11611234467)) (node (lf 101553310987325458780586000) (lf 1144034160575987784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 101165002719252) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187979) (lf 1008923973335646294) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 16443015204) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800663) (lf 828759099868315690) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870385950048390) (lf 1008923970718318616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362477601) (lf 125358956118106) (lf 4362477601) (lf 4362477601)) (node (lf 69825498701903) (lf 91270202834976) (lf 69825498701903) (lf 69825498701903)) (lf 3326231)) (node (node (lf 53330676293657) (lf 475176) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 112155286896698) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074083391570215076) (lf 13556645962) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 12214255627) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 8486322023603420708908) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 8265105227498765598796) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 882787997316579350) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 85766739034136) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 16643981370) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287234073) (lf 1103500669115629636) (lf 53332287234073) (lf 53332287234073)) (node (lf 1693419988264484952) (lf 909834889216999492) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 711654513434574986) (lf 864776894657396764) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161584323) (lf 139653412798566) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579551) (lf 108862657576996) (lf 140202699579551) (lf 140202699579551)) (lf 3408169)) (node (node (lf 1008911880453062800) (lf 1026920777309929512) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13893214411) (lf 1144040757645852730) (lf 13893214411) (lf 13893214411)) (node (lf 131407143297191) (lf 828747003226963980) (lf 131407143297191) (lf 131407143297191)) (lf 3408241))) (node (node (node (lf 1368199) (lf 15033524320) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 981879282807144492) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 8855419056655101018196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792259289136) (lf 882790196339834906) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12013707411) (lf 12885426200) (lf 12013707411) (lf 12013707411)) (node (lf 3959775259) (lf 14630469704) (lf 3959775259) (lf 3959775259)) (node (lf 1558297154224275530) (lf 9395896332) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563509310) (lf 882809987549134910) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 121506840682645) (lf 125354795368476) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289283) (lf 9371810780636921724982) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212121) (lf 11409358890) (lf 123710025212121) (lf 123710025212121)) (lf 3227975)) (node (node (lf 55528357437477) (lf 125351037042728) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849541) (lf 9150593972437638709312) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500754985) (lf 765688909446594572) (lf 66527500754985) (lf 66527500754985)) (lf 3539321))) (node (node (node (lf 81000834017453136398098442) (lf 1144014369970962486) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132504104607919) (lf 8855446056262632734764) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653084887) (lf 9150621008329054142554) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 90166933454884) (lf 2023651) (lf 2023651))) (node (node (lf 116558702747794) (lf 1116998268757737496) (lf 116558702747794) (lf 116558702747794)) (node (lf 96114251527134608588390430) (lf 117661971955796) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999919527894007962) (lf 91269531746326) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 111057654382666) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 1008892084880998428) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 8486466144289054965814) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 108864402407486) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 88859811120685952419553286) (lf 1008923970718318632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 1026937269984591944) (lf 5302214727) (lf 5302214727)) (node (lf 16040878283) (lf 693635711844433940) (lf 16040878283) (lf 16040878283)) (lf 105562176487448)))) (node (node (node (node (lf 1597573) (lf 9060286504) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 117659287601196) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1117015860944044104) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574823) (lf 972858890352525332) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695889) (lf 1117010364392734806) (lf 1695889) (lf 1695889)) (node (lf 105015777091763) (lf 136351656640566) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769431) (lf 16443277380) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 972870984980430890) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 1144031961552699416) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691323553) (lf 139652607492186) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195735) (lf 107762877497376) (lf 123710025195735) (lf 123710025195735)) (lf 3522841)) (node (node (lf 106113677910173) (lf 14227767336) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745221) (lf 123151745351738) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616103) (lf 852048) (lf 61029942616103) (lf 61029942616103)) (lf 3375461))) (node (node (node (lf 10000375941) (lf 12885426183) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 918828887084318764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531270608053633044) (lf 9150593979034708475980) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203773452495) (lf 8191327228716233981974) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436088337) (lf 1035913683047514136) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 116561118134336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043093) (lf 134705073422430) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775325369) (lf 999907981276201030) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 981871590588432522) (lf 94568469331996) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 100060390441014) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161129118) (lf 11006705700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391789)) (node (node (lf 3422871587) (lf 117653516009512) (lf 3422871587) (lf 3422871587)) (node (lf 14698537163) (lf 1026926274868215872) (lf 14698537163) (lf 14698537163)) (node (lf 1071983720075411622) (lf 693631313797922828) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506545))) (node (node (node (lf 221195) (lf 15435874315) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 1080958476085690412) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 8412697199984778100822) (lf 1761367) (lf 1761367)) (node (lf 132507124990128) (lf 87967910199328) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161207443) (lf 14362001432) (lf 14161207443) (lf 14161207443)) (node (lf 532539) (lf 16107044936) (lf 532539) (lf 532539)) (node (lf 122610379350227) (lf 87970862596116) (lf 122610379350227) (lf 122610379350227)) (node (lf 140204310257855) (lf 104460584615998) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 990879889489084556) (lf 139648446742556) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 1008906378532159542) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958095064) (lf 11811815472) (lf 123709958095064) (lf 123709958095064)) (lf 3408201)) (node (node (lf 94569074278532) (lf 954875276826345512) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886822541) (lf 954875276826345544) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227497) (lf 909828289194442764) (lf 62129454227497) (lf 62129454227497)) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 963875882433953856) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607889) (lf 8855473077860397006892) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804250415255) (lf 8855473106447699329120) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 101166210678822) (lf 1859763) (lf 1859763))) (node (node (lf 30238247673875) (lf 119852807815192) (lf 30238247673875) (lf 30238247673875)) (node (lf 140200686117023) (lf 126458065109076) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853149) (lf 108861718052886) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 999917871512141912) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1144000075715379228) (lf 10671579287) (lf 10671579287)) (node (lf 118211393151171) (lf 9150566945342316298294) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 108864805060676) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 819750800901554310) (lf 1117012562409111592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 1144030862041055304) (lf 14966972619) (lf 14966972619)) (node (lf 130857723248842) (lf 828750302298767380) (lf 130857723248842) (lf 130857723248842)) (lf 117656804573208)))) (node (node (node (node (lf 1204363) (lf 126452897726504) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1117018059967332424) (lf 14295916739) (lf 14295916739)) (node (lf 16175194343) (lf 7231871356900223533078) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302663) (lf 1117015861950873696) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 13690830906) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 134700510019610) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130743) (lf 7305766433879904206896) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261056276323049494) (lf 1035951066443415576) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 106115624272032) (lf 136354475212896) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202833862863) (lf 122056528871456) (lf 140202833862863) (lf 140202833862863)) (lf 3211553)) (node (node (lf 123705863938193) (lf 15301640232) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101532535098123534404) (lf 136347495497786) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 108203214782563847118798918) (lf 15972810856) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533))) (node (node (node (lf 13221666949) (lf 1138760) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 864785691287486508) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 9371972922318135263308) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913489) (lf 7010483408616565243930) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879587985) (lf 123151745089560) (lf 11879587985) (lf 11879587985)) (node (lf 12886417590) (lf 125357211287616) (lf 12886417590) (lf 12886417590)) (node (lf 123159866687700) (lf 90169349013516) (lf 123159866687700) (lf 123159866687700)) (node (lf 136905573990584) (lf 111063023288394) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 15944730714125) (lf 10469457948) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1035927976698921014) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 108862791794726) (lf 53332690018385) (lf 53332690018385)) (lf 3424567)) (node (node (lf 12013838499) (lf 954868679756480552) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 7822338327135587500096) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243941) (lf 7010483400919983849484) (lf 62129454243941) (lf 62129454243941)) (lf 3506547))) (node (node (node (lf 1269899) (lf 16644137080) (lf 1269899) (lf 1269899)) (node (lf 62125695672361) (lf 8486421102795223040044) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 9150593984532266614870) (lf 52232641372183) (lf 52232641372183)) (node (lf 974931) (lf 828755800930730020) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 15435874328) (lf 1220629) (lf 1220629)) (node (lf 532509) (lf 117661435084876) (lf 532509) (lf 532509)) (node (lf 122610245066955) (lf 12349243412) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204243140798) (lf 909834883848290372) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214846487) (lf 1116978477548388380) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 8265060179407863906358) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709823844512) (lf 12752191550) (lf 123709823844512) (lf 123709823844512)) (lf 3162443)) (node (node (lf 1026915284114751620) (lf 1117004865827602472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464460) (lf 1026932871938015304) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 66528037642313) (lf 6124994653782087483412) (lf 66528037642313) (lf 66528037642313)) (lf 3473791))) (node (node (node (lf 112711552835717) (lf 117656804573256) (lf 112711552835717) (lf 112711552835717)) (node (lf 8855301943827497320592) (lf 9372062976718496792620) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798002144061571270) (lf 8855473108646722584676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007269) (lf 8781505954281794551846) (lf 2007269) (lf 2007269))) (node (node (lf 84022336846697872777953286) (lf 136347495497752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019871287656622) (lf 119861129461846) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14832804045) (lf 10067181590) (lf 14832804045) (lf 14832804045)) (lf 3260687)) (node (node (lf 14966579351) (lf 8855464061865049227292) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 9371954895824997842998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603338648727093284) (lf 122058944790596) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539287)) (node (node (lf 8486322024707295297670) (lf 1035953265466703912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 1080981565829988424) (lf 16040845519) (lf 16040845519)) (node (lf 130857051963562) (lf 720657309608706068) (lf 130857051963562) (lf 130857051963562)) (lf 131950455947288)))) (node (node (node (node (lf 1597587) (lf 1026915279751708683) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 819749694074175532) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1144040757645852744) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 972878684648833046) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695903) (lf 1117024658043895920) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 15033172026) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865737) (lf 134704671424600) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 8781623053369664536624) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 1035953265466703896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 96768029491236) (lf 122610245099679) (lf 122610245099679)) (lf 3227943)) (node (node (lf 1008894837821505680) (lf 17046683688) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 50032947060803) (lf 1035944469373550650) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567)) (lf 3457383))) (node (node (node (lf 188423) (lf 14227767307) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 9371810775139363586092) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237781) (lf 8265105231896812109908) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792662138960) (lf 7969714100451206758426) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1812111379) (lf 954857684640038936) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 139650862661696) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007636) (lf 12349177868) (lf 136354476007636) (lf 136354476007636)) (node (lf 16376496348) (lf 118759604682840) (lf 16376496348) (lf 16376496348))) (node (node (lf 88521223397517) (lf 116558702215196) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 7822284278442500816950) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315920) (lf 11140923430) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506497)) (node (node (lf 15235080355) (lf 1144019866924613672) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104516) (lf 8265096213702441074752) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66528037642343) (lf 7969714092754625363980) (lf 66528037642343) (lf 66528037642343)) (lf 3424633))) (node (node (node (lf 42334217805837) (lf 864791193073483830) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 8486457131592242069548) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110882003) (lf 9371981935014948159574) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 7305703376888051138596) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670547) (lf 100060390408216) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956091) (lf 126457528238156) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253867210) (lf 118757188632596) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 1071964470836527172) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 918820090991411228) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839556) (lf 8043735279319965663286) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876195) (lf 1507408) (lf 1876195) (lf 1876195)) (lf 3490125)) (node (node (lf 30239724216359) (lf 1026937269984591912) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465227) (lf 1144026463994478664) (lf 5436465227) (lf 5436465227)) (node (lf 16040960227) (lf 828747003763834900) (lf 16040960227) (lf 16040960227)) (lf 9060024344))) (node (node (node (lf 7527046280383705464964) (lf 963882479503720524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 9372026978707803340900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 891803992664358950) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782145171) (lf 963886874261880856) (lf 118209782145171) (lf 118209782145171)) (node (lf 1144019320927797406) (lf 131955757547606) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826911) (lf 108861986488346) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 35736342732825) (lf 954857684640038952) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453701) (lf 918839882200645690) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 118760544075846) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 57727649128485) (lf 1117019159478976552) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843418185) (lf 1026940568519524424) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941677) (lf 7305649324896429572116) (lf 1941677) (lf 1941677)) (lf 10469212171))))) (node (node (node (node (node (lf 1138821) (lf 100064618266664) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 11543314476) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 1026943867054456904) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 972858889278717972) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 1026938371845161046) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 125356540198966) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 16443031590) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 792726999885283370) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870386419851398) (lf 1026938369496236056) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1441187619047604256) (lf 126458467762266) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825364451415) (lf 96767761055776) (lf 69825364451415) (lf 69825364451415)) (lf 3408153)) (node (node (lf 87045020344130017658339344) (lf 12885426216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745223) (lf 116553870278714) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099008066820014244) (lf 13556842570) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 12214951990) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 8855256905078282829868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 9371909871923351961676) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 7969885235038023893014) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 954848888546885656) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 17046683706) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 134703328591940) (lf 66526963769369) (lf 66526963769369)) (node (lf 206716307161192) (lf 107764488208452) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8043492070650799079562) (lf 1008892084880736284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 136355548954736) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161194702) (lf 11006509092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3424553)) (node (node (lf 1335331) (lf 1035927976698888232) (lf 1335331) (lf 1335331)) (node (lf 13758980291) (lf 918839882200711232) (lf 13758980291) (lf 13758980291)) (node (lf 135805189808295) (lf 7010456379322219577356) (lf 135805189808295) (lf 135805189808295)) (lf 3441009))) (node (node (node (lf 1630343) (lf 15301640203) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 1008900880974020652) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 8412724220483030745172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107185) (lf 84669375315994) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 589848) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115739) (lf 15033172040) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275482) (lf 9396092940) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884026638398) (lf 891817186803892286) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 121506840682637) (lf 126454307012636) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 918834384642572342) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212065) (lf 12349472816) (lf 123710025212065) (lf 123710025212065)) (lf 3260743)) (node (node (lf 10773096719422698307588) (lf 126450682888232) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 130305886871749) (lf 9371954901322555981888) (lf 130305886871749) (lf 130305886871749)) (node (lf 57731273269289) (lf 828759097855049740) (lf 57731273269289) (lf 57731273269289)) (lf 3187075))) (node (node (node (lf 86321394720901) (lf 119852807700491) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881943) (lf 9371981937213971415130) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 972867686445547556) (lf 2023635) (lf 2023635))) (node (node (lf 116558232961156) (lf 112155286896664) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372703) (lf 119860995244116) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305051) (lf 96767089967126) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 118754235842640) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 1026906483658915868) (lf 10805829783) (lf 10805829783)) (node (lf 98530627489893313900199942) (lf 9150548930943806783542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 12751339582) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 1035945568885194792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 1035944469373550664) (lf 6375989319) (lf 6375989319)) (node (lf 16040878251) (lf 7969687075554907602964) (lf 16040878251) (lf 16040878251)) (lf 9060286488)))) (node (node (node (node (lf 1204359) (lf 117656804573224) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 119858310889516) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 1144037459110920264) (lf 5839151123) (lf 5839151123)) (node (lf 62129856897103) (lf 7969714098252183502870) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1302667) (lf 1026943869403299936) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 139650191573046) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 16443293766) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114800375) (lf 101166881570864) (lf 17114800375) (lf 17114800375))) (node (node (lf 48930482233367) (lf 1008926169741606936) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288670369) (lf 125359358771296) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862875) (lf 108862389141536) (lf 140202833862875) (lf 140202833862875)) (lf 3162395)) (node (node (lf 123705863954589) (lf 14362001448) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333810761) (lf 125351037042746) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273252903) (lf 122060286967896) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 12885426187) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 1035922479140782124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522401300) (lf 9371954907919625748556) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140203773452463) (lf 972859989864153110) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219409) (lf 1116978477548142616) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 117660629778496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930391) (lf 81373255860236) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905708437720) (lf 108864000032838) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 918834384642457654) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918370892693662) (lf 130852890460196) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3440941)) (node (node (lf 6644097059) (lf 126450682773544) (lf 6644097059) (lf 6644097059)) (node (lf 14698504387) (lf 1035933474257174592) (lf 14698504387) (lf 14698504387)) (node (lf 1108012517094375590) (lf 7969687071156861091852) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359091))) (node (node (node (lf 352267) (lf 16107044875) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 1144008871808401452) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 8486484176279750525014) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175186096) (lf 8191327234213792120864) (lf 16175186096) (lf 16175186096))) (node (node (lf 12013756563) (lf 14630469656) (lf 12013756563) (lf 12013756563)) (node (lf 483373) (lf 16643981384) (lf 483373) (lf 483373)) (node (lf 122610379350219) (lf 90169885884436) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203773386943) (lf 1071961172301643838) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990878240020267148) (lf 9150404801462079504412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 1035927976699035702) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976714764448) (lf 118759067680816) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424585)) (node (node (lf 125355869642914) (lf 1008918473160097832) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472097464516) (lf 963882476215304264) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66527500738633) (lf 101164465651724) (lf 66527500738633) (lf 66527500738633)) (lf 3383707))) (node (node (node (lf 112711552868493) (lf 1026926277217255488) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 9371981911925203976236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631495) (lf 9150621011627589025888) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 1071957877524906022) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 123151745351704) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200551833775) (lf 131955623329876) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305045) (lf 10066984982) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 1071975465952804952) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 8265096193911231774748) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 8486511180285328752694) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139264581) (lf 111063828348996) (lf 57731139264581) (lf 57731139264581)) (lf 3359063)) (node (node (lf 1035923583015338118) (lf 1035951066443415592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 981902372551442504) (lf 16040714443) (lf 16040714443)) (node (lf 130857723248810) (lf 7010483405318030360596) (lf 130857723248810) (lf 130857723248810)) (lf 123154362794008)))) (node (node (node (node (lf 1335435) (lf 139646432772107) (lf 1335435) (lf 1335435)) (node (lf 11068262641749675245580) (lf 131952938975276) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 1144039658134208584) (lf 14295916691) (lf 14295916691)) (node (lf 17114734831) (lf 7305658333195195957270) (lf 17114734831) (lf 17114734831))) (node (node (lf 1433735) (lf 1144037459110920203) (lf 1433735) (lf 1433735)) (node (lf 135802505339063) (lf 14227767354) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 134702523744288) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783975) (lf 972874282441506864) (lf 17114783975) (lf 17114783975))) (node (node (lf 1261056276323049492) (lf 1080987063388209176) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115624206496) (lf 139653010145376) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202833862815) (lf 10738270240) (lf 140202833862815) (lf 140202833862815)) (lf 3244321)) (node (node (lf 123708011454621) (lf 15435874344) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101532535098593321028) (lf 1035940071326974010) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 108203214782563847118798886) (lf 6051198665889813790732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301))) (node (node (node (lf 13221798021) (lf 13690830859) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 7822284272944942678060) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785941) (lf 8855473095452583051340) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856913457) (lf 7231844337501482516506) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96767761850508) (lf 136347495235608) (lf 96767761850508) (lf 96767761850508)) (node (lf 136352328261814) (lf 126456722931776) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570708) (lf 91268860657676) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2007277) (lf 118759604551760) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412128323) (lf 1080963973643714614) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690018337) (lf 11140726822) (lf 53332690018337) (lf 53332690018337)) (lf 3522871)) (node (node (lf 15235063971) (lf 981890277923356712) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 8265060184905422045248) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 7231844329804901122060) (lf 66527500755045) (lf 66527500755045)) (lf 3252619))) (node (node (node (lf 1400971) (lf 17046683655) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 8855355984270085161004) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 8486529212276024311894) (lf 65426780905495) (lf 65426780905495)) (node (lf 811091) (lf 7010528450110397169700) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 16107044888) (lf 46731190542357) (lf 46731190542357)) (node (lf 368669) (lf 119860458373196) (lf 368669) (lf 368669)) (node (lf 122610245066907) (lf 107762072190996) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203706269886) (lf 107759119499332) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375612447) (lf 864776895194464284) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 8855355989767643299894) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 13154844740) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 125355869642884) (lf 963886874261880872) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854107422429315212) (lf 1035940071326974024) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642281) (lf 7969669061156398088212) (lf 66528037642281) (lf 66528037642281)) (lf 3506559))) (node (node (node (lf 112711552966797) (lf 123154362794056) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564880016) (lf 12214288438) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8191327264458147414166) (lf 9150621013826612281444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007253) (lf 882796793409601574) (lf 2007253) (lf 2007253))) (node (node (lf 84023517438318590189256710) (lf 139646433034264) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1144019871287656606) (lf 123159664394326) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832803997) (lf 87971265249306) (lf 14832803997) (lf 14832803997)) (lf 3293455)) (node (node (lf 14966841503) (lf 8855473069064303984668) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575395639430) (lf 8486529194683838267446) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497681093) (lf 13154189380) (lf 130307497681093) (lf 130307497681093)) (lf 3359067)) (node (node (lf 26940786663461) (lf 1080989262411497512) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 1117010363385823304) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974509) (lf 7969714097152671875092) (lf 1974509) (lf 1974509)) (lf 136348502523928)))) (node (node (node (node (lf 1597603) (lf 1035922479140667399) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 7084369473998944649260) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1117024657037197384) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735759) (lf 999900282413105174) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695919) (lf 85764591550488) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 15301640250) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972287513) (lf 134705074077790) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577781943) (lf 891817192172601406) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 1080989262411497496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 139653278580836) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612367) (lf 12349374500) (lf 140202699612367) (lf 140202699612367)) (lf 3260711)) (node (node (lf 1008911880453079196) (lf 100059450884136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12175202411205714526218) (lf 1080980466318344250) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 127008828350631) (lf 7969660049559096819724) (lf 127008828350631) (lf 127008828350631)) (lf 3285391))) (node (node (node (lf 319495) (lf 14362001419) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 918828887084433452) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 8412679184486756958292) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662138928) (lf 6272631660065350516762) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1812127763) (lf 963864884028997656) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 13690830920) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 107761535320076) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 1071975470918910040) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682651) (lf 117658213859356) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 7896071254737473241142) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315872) (lf 96768432144426) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3547567)) (node (node (lf 12013887651) (lf 112155286896680) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 8486457142587358347328) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454243913) (lf 828752500785184780) (lf 62129454243913) (lf 62129454243913)) (lf 3449251))) (node (node (node (lf 80999653353768227677749252) (lf 963870384875814966) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 8855392013067104190508) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311441748167) (lf 8412724223781565628506) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 792723701350400036) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670533) (lf 1008906378532012056) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956087) (lf 131955086458956) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253867162) (lf 9932963860) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 108858631127110) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 954848888547246108) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 8265096208204882935862) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 14497022040) (lf 15369789635) (lf 15369789635)) (lf 3211601)) (node (node (lf 56628540153895) (lf 1035944469373550632) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 963886874261880904) (lf 5436465223) (lf 5436465223)) (node (lf 16040960203) (lf 7010456383720266088468) (lf 16040960203) (lf 16040960203)) (lf 196615))) (node (node (node (lf 7527046286980976582794) (lf 963886877550231636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 116560447045686) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 9150666050922397696102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 91266445082662) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782210711) (lf 1008922871206674456) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 136353804124246) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 10335420442) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 53328528777241) (lf 1008900880973791272) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964805) (lf 1008911876090232890) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099008066820260036) (lf 122059079008326) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342687)) (node (node (lf 10920940892388331929636) (lf 1117024657037197352) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 62128917192781) (lf 1035947767908483144) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177957) (lf 738671708118220820) (lf 16175177957) (lf 16175177957)) (lf 10470121500))))))
set_option maxRecDepth 524288 in
private def p31764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7a1b3c04106cd0dae020836a83cf00fc0f341e3807e078a07cc03d01f103de01e80f680c3012c0304065809601923cdc3ff07790e8602883a08f231efc3d947898f7e1e6a3b8c7bf0ee11d3e3df874e8e6b1efc39a47278f7e1c9a384c7bf0e111d663df87908eab1f2c3ac472d8f961cb237dc7b70df51bbe3e386ee8e7f1f1c3aa472b8e7e1caa386c73f0e191e1e3c487868ee71e243b9476b8f121daa3aec7890eb91d4e3c487528f3b1eac3ce475b8f561d6a3a8c7ab0ea11e4e3d587928f331f3c3d7477f8f9e1e6239dc73b0efd1df63be87a08e831f243a047198f921c6232dc7b50cb51ebe3d7865a9f2b00fc7ca4fbd808a3ef27c2c6931f093d1e02b8f46876301641d8408180a6020203ec05300f9160633a858083db01140f641f5808a07d20f8c04503e107be02281ee83e701140f9420980ae0822785c0571e15111633b844486eb011c1ba410180860402083c043020d0426021810880f7014c03d407980a601e203fc05300fd041602181048207010c081457f8cea15fa2c3c6750b0d160e33a85828b0b19d42c2444b8cee112a223c677088d110e33b8442889319dc22446b18ce61ac2359c6730d653be602a8ef8824f0154093412580aa0492095c05502550dde023837686f3011c1bc4373808e0dca7fac6910d5d3c9e1948f269deb011477a4ff38e2e061a7f8c56900413fbe2fb865083a307447f6c6050d793fae30482289fd318241e74fe782d615240ce437b808e0dea7f2c52d0a5e3f8e20c84e29fc317f41154fdf8c2e1b5a39cc77d0e711c3e37487c70e1d03d605d810b01e93f760d881d29e870fc42d946f58b7e3d0a041c6f501053e767ce806283cb07940414f95846a3e523abc7430f921d5a7edc26b01413e6e0418f9b01ed3f66255835482b7056c02680bf050e3e8a7ccc08d04ed267e21f84bc8ddf1bbc04147b18f961ec432d473185ba267a388c03301c1079639881e48db71bfc38840038006020c7cc86da9faf010c0ba846702053f560d9822a83af03040eb474b8e761d2a7cecf9d01053f4e017821d1fa306cc0e646f18de2020a7e7c2430c913e960198fa49f9b1a8c15d4fcb881a13fc2634fc989fe31aa7e3c40b08513f167dc8fc383fe1ca43e04fc1818605427dfc26903993ef611f81ec8e531eac39446e38dc61daa7ddcf3d0a7d3ee633d86a69f6f1f443bcc7cb0ef13ed630585aa9f6714fc7d8cf3d0d511ef63df87bc8def1bdc0414faf8ee61e243eb47658f961d927d6c197062d3eae34285030d893ea60b782fc9f2316dc7844f7981623e423e6c7cf0f9a3de27d3c3f50a593e960d881cc83af010c0b981d68e3b1edc38e4fa3807a020c7cd80f89f43027417e46eb8f921baa7cbc65b1f2e1e32398c7310e393e7e0cb83189f3b1bbc3e386e88de71bcc04147458f6e1d1212fc25f01051bfe3db86fe9f371bfc398c7b70de5097e37b825f0dbb1b743984f9180a6050c7c846fd8f8e1bf27ccc7c90de13e4e055818701063e4c389412980aa04a23cfc2fd04820c6238fc08904dd1c06380879f0e3d3e5e3e787ae8e431b7439041d7852a04020e7c1cf0016075a096c05502593e560d581e0825b03240964f938f8e1bba7c8c02d00f13e3e044808b05f93e36022824b036207b27c5c43f01cd1ea63ea863f0dc31b843d44efd8cf61b0c77e86a49f13003400f81cc9e03015409642f78cf63c0217ac2f701360bd27c3c09d05f11cde25184010baa3d02372c6e50e6d3e1633b84ad0d6506f60dd81bd0ce13d3e27c8f4e9f071dac35486e38dc61f0a7c0cf6d0dcf1b9c3e64f7f82fe14fa7bec06d07b13dee33e85c30d493de633d86c48dcf1b9c3dc86a88d131a241b284589eef027c2974f758d2a19cc15986b28d5f19cc3574f738cf61aa27b8cf2900413dbe3b3842a9edb1a1c36247338f9e1cca7b5c53d1ed31d943e587829ecf102c2154f6589d61af27b1c0f305151ece3d9865a8ecf1efc3b34f618d1e1b4a7afc49319e13d763b187778f9e1dda7adc0b504dd3d660cb85548dbf1b7c39a828a9eaf11647aac7630edf1f3c3b74f53862e3d46136826501413d3e0c9806d02993d36346848f1e9703cc22d4f498cbe3c327a3c24704113d162fd84eb07520f3a7a1c6c10c7a1f343e787a29e831a9479fc53d1e7b1ef43df87849e7719d42bf86bb08853ce62428f37881210a279ac009003a0d5278ac3291e290e1e1c38d89070a35f21c3cf2f1b1a0e1c6bd4f3381c2006c0e94f31811a02740ce4f2f871e0e0c6c04f2d8f3e1c02795c09301320082794c1b5036e19c223bc69d08ee011c1f583749e4f011c1f583729e4b1a3c34985269e47192432882431e430fd40504f1f818e108a78ec4f107a93c6e332866b08f115060b58528834b14042a0419f834a02240cf4f198c121af235ac6730d693c5e339868f0d653c5602c83eb076111f623e866708ed3c4e0b5819d0a8e1af2295c04706420dd2293c52b013a149a788c6091e1f1984786c4f90d793c2e0dc82089e131a9c2b98f078f761e3e3e5878e9e0b19843048f0389e21af2780c6a71dff1b0c77ec7b91df71f3c3e64ef981a2049a5c1c5db09461aaa4acc6810d51254e4ac82cd05aa254a4acc95905a22e0a77bc415082e008277ac1b9048a07d2779c4ff081a1312778c48b07f63bc2616c3fd080230b2778c3650721) (ReplayFast.packedGroup 6 0x1af26f6c4f907a937762f985f50bee18c26cccded1bba04cc6cc4d2189ce34823ffc7ff057544f61ac83d6a26b014c0038057002e074c11650dd80a6015c11582270c0e36d271ac05300ae09a471a4e578d7608aa402c05300aa2012728c4ef0956426a6cbcde90266365a71fc2e305ed384602c805307a9348602c80550a1e1382413c5d70d4d2016279819702991ffe89a809100b2001c02b80170ce607b43ff87b5061e0c2c413882b100a38440e6881b1a42071480688489a43015c6904e11861e015c86e8007002e44f430381d29a4338fc70882c91a41384672b8e11050e39428a0c49b1ecd44fe02c805509d244fa3ffc7ff05a220aa7b1c68d1ec5390634680f30912035c22d8f5508551ed60298015000e01543da81489c7f014c02b80551b4638fc1078e40a27f104c271513d80a6015c02a8227045a0c3c89dc6bb029944e6029800700ae005c35e905d045938d6301822a9bdf024404282769b6b001c00b81d285170a2c37286a69b4f106428d84e49b37369c6cd8def026a36d236fc6df0fa5369e6d38e348f8b0a2c372c6e50f8944de28084c6a26b00540478100a2671b8c21551318d261aca6d6c137026236b23c8c7910fa544be048808504e5377e30b864c9b4f377c09b8da69b3704c40998d9a9b7b04d46de512d848a06e40f74757847e1d5a4eec03100f927364ee89cd067627020e0c1bf038219c2895c7790f0614fa3abc1b103dd0e861f2831f06d61d5c1d051298a9214ba893c23902c61bca29bc5370a76362a285c5350a15449634186c2a24702d4890c1690141447e27883c70d79447605a911b82d6028288cc3f306f1445e11e8219222b06cc104511382d2090418682f29d2b0c3c1858e94a22337440118e048f9b1f343dc510f8816131a886c5c90aea442e78386a6a1ff010c87f5109806e403a883c6810d49441631f91038dc21f02880c5f50bf60ec287fc04708f9166e1f986d0865b118c19686d10b360dd287dc69321f543f601980e6a1f712bc2898478823b056405f811ca1f3090417950f7848209ba87ac057048e0282879c5fb0bdd43c612581eca1df033c7804f9b807a3e6a876c037004143ae2b290e98d3e19c2873c16d01920422872c46321c70fc41bc50b787d642da870c16f048e0bca86fc22304f302cc03e427184f2022c13850dd845208ac0a382249f030b8c7c050db89f201dc0a850d9a1b2436c4cd85cd1639436e2eb85c91329436659389990ba22c6a86bc24105f943561da853ca1a716fc1b28edea1a315642b950cf8812120c21550cd8efe1e32865c5031f56432629f90c78f0e1f5a862c7670fa5430e27786bca18313bc22150bf8d2a1ac285ec41909bd03a6061812481cb03a400480e4a177104c22150b98bee1af285bc32906e90d762ff865086a70d4c006835ca16b0c8c1aa50b38d5e19942c050b18a0214fa857c4e908261112856c3a9209542ae3b2878f0ae2195c21450a9867e0f02853c6750d7942962098448a13f13ac33d855d0752137484f85eca147128c35450a18822111a84fc60b09fa1b0284ec66b0b0215fc01b832506a9426e2088444a1330d2c2c250978aba17b284ac1970629424e27583a909b942463b28503211f1e0c29e508d8ac20082845c50109913dbe026805120de102c7b7877aa113091c17c475f8e821d7a843c4eb0cea3fb2842c1850a85420e06f8448a10315842af8020a0ff1264214833507b13f6e20984dc84c7098c7ed507d8c4202820c7c195031e028283dc5f90d7941e62ef86bca0ef09a418b50758aba1602839c2690c9941c6028804b077f0ffc1df506f8816132a7d4c2471f5141b602980b1014141ae00481cca0d313e47a780a100a60532833c4eb09c51c561908372830f061c38a805ea0cb00c403d50638066074a830c023007a029482f80f50dfb1bf4374505f826e017a82ec67503a5416e2b185eca0b313cc0a8505789ce13c4093800900f5146628c841909b941560b680c90249414e30483d6a0a3135c77c504f8d321b4a826c16d0201412e20c84e70a1a1372824c0c302ca04ec092500d8bf24032823c1250252034426e50458a961af27f8c56b1fe1410e3238274a08313d481fc6770d7940f6029814ea07713dc35e50398d361b4281bc5130a9940d60b4819aa0670cb41958670a0631f1c1aa502f8c3e1b42816c71d03c140ae12186d2a0531a6428986d4a04f05d408050258bf617ca811c6290da140862ae857ea03f180435e501d8c0608b2790c1771e41406e31890198ac617ca80bc6190141405601b8354a027040c00e8372a023062403087158dd61c52807c7c706b13c861278f20a01b15742f9500b8ac616ba804c5f70be5401e1f88372a00b0eec030500389ea1112800c357003e074a7ffc32106a93ff600f83568e2719cc35e46f981ee1bf437c418b8e26062a7cecf9d05e53fee190837a844b089435e4ff989ea1af27fbc3f30a553e7612786d09e671a6436847cf8bfa08a23e5c5fb0d791f260a386bc8f8f0c9c19286708f7f1a6428986d08f6f1e1c29e47b581ce1ece27b814c855f102c19c8428854f0a9c33482ae8f5f012c7ce41e5807e079223bc47708f1056e11c815a8f5700cc79940f582aa03d23d0c03303990476026811c83c300fc0f040638096018a08fc04d023d0da6020836880bf012c02f439f80a2)) (q (ReplayFast.packedGroup 6 0x173c1a587f0913b182403b83d88fbb1acc2008cb1113a0e141c186ab0f861e1c1be8d91102235dc4cf87dd19bd32c61c283830d66364425e8385070636441be8d77087621c464986bc90e3004c00286010bfe0d5a40ac697102921be7dd86aa90db02540078f0d024d208e34c8872901b13a435e47e58fc23334657813319951f863f08cb3026a33da3f0c137026232c23eed1d3021614fa359c7e1101a1acc3f287dd095a208a430c0471ab20e146b147fb808e1fea411c095010e068c023800f000a039c418880b1022042c3fdccdf070a33623eec831012a1f8404387e503461acc04c8047008a010c8eb87dd0a5e202c437881101e621843fd85af0b6219b436782b09023011c0218cf5070a33b23fdc095010e068c3fd88231022202a411c095010e068c405818510de1f9c448480b808e345c1c28d0e8fcf011c3f347fb808e202c43688710fcf171c1b28d808fcb203435987e70fc219cc04a80870fde068c8e991db07f619443f487e51ff212d23f2c4ad0fca025c043826f001e001407390db001e001407387db0ff6060466647e190461f828f0c5ff0afd477e2ac8570a3bb09a418c51db8fde474c1fd86010fd1476666c837d19ad03b607780ed0005208e41191c78d2a0acc3584823901a1acc41891c71002010c7df838519ea0df46bb80451a7a1ab400980050022208c8d981d306b234b421f81f719be3544085830f1a2d208e7df8385008a208c69e4fbf8d5a011c0228005002234d46c088010bb2171c0fc81fb1a4a352c0e98fbf236622628ebc04723aa35fa8e3c6b30d621f748e391d5870a364a679c6070d7920364068cf31b1d474e3f784010fe92036406869310e9208e41181df1095472e0fb8d4ea393339c0868cd290ef1564868868b1f2d2036406887310eb472443b8885094a21d243bc48f092621da8e4c7ef0fce122c3f64873808e010c208847a901b20343f787eb092e1f9a406c80d093e126c43b480d9102129443947dd81320254349880c8d671acc3ee8cf399e644c634986ae99e7026404a852f10bf1a3c35746b38fba1acc02380431b1e33cc2288d7e8d67010c3ee804708fa1acc44291c91b1e217c43687ed012a021c0c281a31a29217e0218cf305661fb442f810f23960c2c68a46b38fba44c4021804708fa011475d8ead1c3e39ac22886b30d221a54444885f03be203a898c099012a1acc898880d8d1e14ba3eec80d0fba362a8e8c10b19d121e6677810b19b521ae007800501cd1f7604c80950a5a14bc25684650ce621e46ae87dd10d6473e27587ca90d7004c0028355008e34446c68d7b1ae20e044354879813202542978465010e068c6ae87dd856621e43ee51cd887a1af28e5c04319e60a1c6b448119022061440551c9808a34ea8e3c0471d59470e36287b78f6e1f5a8dbc1f71aa12186430818510b93d967b28f4c90d721dc3f3818510d521be442818510d9205602380450c3a16c2406d1b50d1e21bc15991b70fbb203402380450086004c0028d7b1b1a33bc69b83810fba163c6b884ad102a46fe8d98358a37b1d9421751b790de1a3c43cc047008a001400891b703a607348d98d7b1b1a34dc2c781fb10f235342ec8269113121be3478801237e21bc8de91c30fcd471627b84f906a9470e02380451af6363469b858f0ba61fcc8e0d1b30fe146f60238045030a21dc6bd8d8d237a34da437c86b008e01146bd8d8d10de34da8dfc095010e068c688486f8b1e174c43891b310dd46f62c785d3112246cc44751bb843209ba3fdc7fb0fc146e627686bc9f7f00140088fbf056946de6c68d27008a07e469b48078fe61f9c1b287ec8fbb1f7440780f3100d46d634786b0a367011c02291b18ab616ba802d173211d3d963b787808e1f18247b2415d8bd217ac2d440bd8152057409a84c1200a1c3c05e51af89da05421b3c31d06fe0d9a8d6c4f7088546ae1f98374a353158c2fa51a7813a02340d151a58c4a158c2d4411f86460ec205ec0bd026a047a8d1c69b0da5135e26b8f00a34306f40f640bf82b202fc07c519f866219c28cec087010a0c8c01a8020a33708d40f35199806a0d5a8cbc15f01f12f26142828705fa359a5bccaa30d022f24166867d16f146560cc8550a327053482c80c31e01464628984ab0a99463e0c7917e979319fc57e4b798f7e40a45bc82e90c462f225bcc7bf0c462de241dc8d3128a035c57547fb8ff6035c41d518d8f761e3c2b8518b8c3a462634b86d0a30f19f435251858822460e3508670a3031a54357517f89e615428bec69b05d21b528bdc41909ba42dc23f51798676173c2b8517782d243d28bac67b0d4945ce24b85cb22e30cf4855516f8f4a19128b6c6bb029a052c016807ca2d70ea41eb51698b7215642b883bd0eba1e5285ac5810afe00dc85a51678aba080c2f751658d4211d28b1c5010989458630480770455457e0188080a033016402b9018a2bb1d643d3482b9056456e02c800700ae005c80681d29057206c02980570bfa08b240dc81b105545663b7845aa2af024c048805900ae1994348868f1bb9370e10a8dc2a2ab07142ba515387fa18f28a8c05900aa13b4270514f8d221ac28a6c2830ce1452e257913090370b3c40d51499df61b0a89ec05900ae40340298019000e17ec89e465b8cb6451e3b58428a28b014c00a800700aa039c0a751438bfe) (ReplayFast.packedGroup 6 0x86e04a8087000a067403d854b1b7106268228cb081b714cc06d409988760d5204bc4eb07a9020e02380e31ab2025c04c8d0f010635ec2998047008633b40aa80bb021603dc37f8717191e02540438005015a062409781370262330467e807b00f2415c78c4083808e010c67680e31ab2025c04c8d0f02aa02ec08580f70dfe1c5c6bd80ad01b6062409781370106330206dc5390fb9020e0568047008633b40aa80bb021603dc38186dd1e5a011469a80870076001403c825d1a82036c10d840107f2352c3ec8231010509760568047008633b40aa80bb021603dc37f8717008a34d404a800f009e08d47cd83f7031204940988cfc81b7021c0028079041601140238d3501b6086c6928d4b03ee08c4055825c80c304dc03040db810e001410e807880c302940304099808e036c6be804319da02ec2138d7b19620bfc023804319da0c2c6b2815f008a34d41878d4b04620a1c07c87030e720b9435f8275015e02647d1815b009633f409e8cc08133011c6478099012a0f841fb83dd07f235fc6bc88930a5a133c85c4427808e036c6be8cf704ea065c15f4275808a011c69a804319da0254043800f1fce066c6bf830f0616352c6b28d7b015e0f840ad812519f9036e0238095010e004c00280db084a125c2138d6d06aa1be4286827509e20672286c047008633b40868481012a003c3f387ed0fde33f423e850d024d1be606d84250026001402384271ada0d5427c827590d6011c64786bc81b7011c0218ced021a035413a80db1982323c04380050df201ec03c86090d7a011c1e588759af60e246b647e7808e010c676810d1a1e04c43ed46f9808e010c676810d090203543f587ed09ee426a06dc047008633b405d87e719fa056437c80da8fcf02540078f0084eb12040238043215e21fc23e84fd0a1a1acc44084a31105025e0238d7b012e3cbc6be40db804604d406d40f1802600142778890812f011c6bd887501c6010c6768d59191e004c00291eb01e6042c0788d0f0a9615246bf86bd012e1824303835723c9025e1f08045008e34d404b808704ea1f9c11882390476352c74a90431b051f9e7ca8045008e34d404b803b00221bcc38e87e7041235027cac047009e01446a085e31af109d604b8087008e001405480af1982352c03e8601061e09d23f3c1ab046a3e543f381e699ef011c2a58c8f096233da8f5c87523d613bc0238d7b191e1af42fd87e907fa17dc3fa51eb808e323c8f584f119ef33dc8f240bd805602f280fc4f1203d47b609b9010a3d71fac0238013000a1fa41aa83391ad947a62bf8fbf8cd6112243ac04701c635642268047008633b404a808710ea35f425d86b31af647a468781a305663efa8f4c10b0a721fba071c0e323c9479e6868d1106fa343a8f2c0471ff316c46b68d7b071636022d8cff90b61478e02380450d3a16ba8dbc37d19dd3fe61c28ff880c708540314f8b8bfe33162ad857e90471f0435546e388761b8a071c0e3001e00147c58cdb10460e1466f4823808e208c66c41e183520782411c82301c522363068594910b011c021866b0cca11fa371c7fb0d7914de337866908fd14d633f86a8835f1b8c21440e38a6a06bc44680e3110a331429b4885812a021c0a2819c81c7003c00284f309de038a29ac1af198a011c27e90ff008635ec6be8ced0a6a113c2a68884911b011c8db8cd89117115444585d5111914de27e90ff008e010c6878d7d0a6e33b42278884a3af21c435e41af835e46f602383871b02331602383871b22011c1c383831b19267e3e68fb8912313c41aa47af8c061af21b1c231035208543d7806306c61bb438e81e2911f188c36947fb8026001433b867506b106be3fd888f035e362c1be88231ae906be3fd81af111e22442a2899f06fa331267bc86b0d7933166628d77087e21aa662c00f000a40fc073499f911e1fec4488d8c912b36141dc8cc491230e141c088231ae1223e3fd80471af6475c1c588231ad921ae009800506b218141aa4823887e21aa0d7c8230ff633dc0d786b3112a267c25d888f0b6335dc1be8d8c835f46f441186b3112a16c444885c3035e36422d8c6b3112a011c2d8888509220e1c6c851bd99ee208c3598895110212748de91d39ae60df46c451bd90461acc44a8881093a011c19a8387237a1aaa67bd1d310461acc67b51d7808e360267bc047112a12ec6c0888f8b86173c4488cf7111d474e0238d7d035f208c35981aea37b46f43dd41af8fde12a444a41ad835e06b43cc51c18f321ee28dbccdd0706336a3fdc7fb19b5208e29987dd19b614cc3ee8047104635ea7fcc3811ae138e63fb86a91ef61aac33c87f30b9e47025e4c55b0b0121ce335866508f5218e8db8d3c90471f743598097012a01140218d3719de38e46c484a3092e122c441888d104621cc3508bc910c538e63ee86b3133e35c41c08d8c8b631a7443945ad8b6219942d64cb1812a021c0d147dd808e1f746588d589b730f3435e4dab9b5638e409a8db89b5704dc0988daa99ef1a748d94ccb8cf61b02659c3a90bd932c63598cb1094612943fb4cb1808e1f746be80451a6a010c67683f708061acc04a8087097611346588d0f033a068c1858d6502be0a1c11c815b19fa04f409d8cc119b2012c05d8fa299631acc02387dd1afa12f40218ced07f636041c58d6d133e336408587f70fd2))) (q (q (ReplayFast.packedGroup 6 0x425e1f7864ca0eb1264217505f859a2a7a82bc267045d414654b82cd1559413604d81a2a08b150c821cf3d0d5540e61668aa6a05b1f343544fe7867a3ce27ecc3730b653e6e01b83d89f2b072c2c24f818f7a3ee2797c60d22493cb60b280a09e170d3c1ec48318f7645d2002c00510613a5611e82769c831eec3524e3d830a228271cc2bb062936f655182d1129136e634786d49b5f125c24188ea9b072a746a0c2d1128533de49e82d1152d330654f82d11289226e647889a996312642418afe991f0b541668934913b0b344c2489b926e0b4454848999552224e1668a929123126424d88d8911b24e4445c2d1152522262799192865b11a419648878d0e3e02442c5fb213d036e2db80da91071a0c4464881867645a2285c03f224d0f861f0850a834302d40d0487f89d645aa43ec677230921c6120912290db1024720486b82d644a23b0c02320bd06ee0dd876085cb05c4172406180460182430c4f91139213e2fe9166909713c489e481d82ce040a40ac5b521a12046064904c901f17fc83a40f5807a03d2405c5f9212d0f9e0b883e6900f05c482847fb848a3c2a3fcc3f50fef092405047f587e2118c38a47f387fe14f23f8c5fd0bf220723f7c5bd0d4d1fb60cb917e8fd71ac435785ab0b52092c14983f108c61c542c187e9836207b2397c5f7109e1cbc2fe881904aa200a397c72f0bee213a3f3c6670d5d1cbe40185fd0bf217ec3f38819108e20dc39781c50b9a1d642ba833b10651f9e025804f0bfa17e440c8847038a085a3f0c2e923451f762dd81c521a11f6e11f81f28e4b1e3c39247d9803600240e94761851e07c20d0c30f03411d7e0d881f08e8f0ec480647458cda16ba3a1c55d0bf216023a0d1010bdd1cf632291030d551ce6187821a8dcf0fd40bb86cf0a5906ae0d5919a8dc7146c85e46b3859a2312284c2d714310fe61fc8dbd1c79135e26b85bd0bae271a26bc9cb0b82306a202cd8d1e5e36421fbc33f067a26fa1f3c0d109ad0d9e20984de86c719c43e383438ace008218ec2f920720bca172c3ed09b214b213ac5fb0ad20e9c2f6425d924624b40e28944843702d40cd81a304de09dc0e8c4f30f5d06be06082910201062630686c30fa61cd43c482890cb2165a07cc03100f103c61c483bb004e02a41ef831d01e20d9c3a187450e821d841a1849b080903c61c483bb004e02a4244848f06861d7c20240e38912123c24a8c4881b719f42ac918d0d4d02662db91c10d4d020e27c8150800b0014021881119dd011e27a8448800b00148f240118c0a19d47814005802246f4172808301c6011c6c6800501b6026421d87fb008a34dc2c7889b0baa475c44c4099800a036c6c680bb01aa162404c887106c634446c283e5063e03c472885491116362a078c0451a6e12ec658844d06160dac6b3874702be0a1c79680f881331b8c002c013000a0d6404c855b2366478c35684b8813301146c680991095036e35684b1095a1acc22a80db110e36342e9880e81b701148d988891b1a02662c78d36810f0c243284063880e11fa023c06301c6042c8de8481008e38e43e187870f821d443fb85330976004419a853d09fa22148f187f30b860e5a023c0630a66038c085817b0ff646f41728083008e010c00980050d5a1acc27e84550fda12b423f835510d6106443686bd01320fda031c0e3021646f41728083002600143f780630d5a12bc25891bf100d018e071810b0fde055419a91bd090202ec0418013000a1fdc031835909721fac22680f70e0a1cec06d80870d520f9c0d7850881b719e433e91b30fe5021e8de80e302161fdc03184b90fd6004419a84810106011c02286a90f761f043dc87650ea23bec04387f90d82182c2d687f30b160e5a043c04700861a64289847f080e10a2031c063002246f4240808301c6035402380451ca209741a5880708aa115c3f885ad0b9e182c35287c10f721b8477d86c10ff2205431e87f480c746f4240808301c603540238045002600141aa83571fb212c412e88070fee115422b85ad2366182c34b87f900771b9c36040118ff6038c008810b01b61fbc078803b0fd20ff48eb87f48077038c008810b01b61fbc07880ad02aa020c1c287fb0766018c01191ec8023020c1c291bd002200ec40587fb012a021c0098005033a06241aa835708761af4303807d198d06263fd84f900c71af41e68cc68077004404183850ff646f4405803b198e086c1e68197031100ee8de8083070a1fec009800506ae331c0438005043601f40cb86070311004604191bd01c60b9406a802304ea1ce40088e511016152401d83851b0e47541db845510f900ee02d85fb1e39004621d87fb00260014008880b19620c3c35e91db0e7a0d5c1d9860903a202a41c28045007634f46a880631a591cf60548385008a00ec2be8d3d1b0e354469683b700c51ce61b191bd0dc609d21b1c013000a0f1c077c5f906ad018e0d4823103ee018c1b186ed01de40b213ac7fb10d6004c02d8739000a09d41aa473990d6004c0028355012a021c39c8f1d09f206744054739802600141aa886b07a91c5e25f85288df3054409346dd839a16120c3c137014a061a286cca70d7906be20581ae884f108c33843f9826e04c46d743f781aa1f840a487da87971e1c39e42e590c2357213ac3c50d79097672887ec8133004c00283cb0131) (ReplayFast.packedGroup 6 0xcf45ed53178676174c8aa4bd1867e2f4298ac5150dad2f4619e8bd098a313dc2224913922612546284907891a129c4834c3f891a30fa989c5cb159d4c4634e8671068715941a1502d868a11227d7cfaf08b5208e33d902c8ae7208c2b95159a2b21ee2987c39909894c3612a82009f6f140489b8fb71ed91cfe39f86e890471e4c411530b8a461b42984d2690141452619f833d17b130be240876b1f8d2f4e19f833d17a51e8e8a487a2984b30942838c2ea60f36e497e8528a00b125c80247538ea61e52864d0c90d89491e9238a1aa60b120c904530389f2493a3d8c5590f61240e280850312054c060e288b08f171c343c55005880240128b5d17322d54bfe1248f60a5fb3d841fa8db8a5f70fb429452f9803e108a887c767221d48869108aa8947328e455a52f785a6283a97ac33d157d28e61698a12936f28e40e289b6a5e7475c2ba464384aa190a978c3fd07794bbe0a5814d005a039a976c24d23412f7e2bf8037039923f647e8bdf091e23a2969d2d317e212244774eff9dfe1aa2975c49f158d1fae2ad87eaa5d3182c27e921ca5cb027c12492e4a5cf175c12c873ca5cb413c29486d6a5c703340824f659eca14f2970c6970da526d612b825513694b7e20d9202a4a3494477952dd84aa18fa96dc41b0ce14b661ff92d78bae4b5612a873ca5a7121424f890491fb122c25288fca123125c8488f38a5a31ac435a869309694b3e005801b01cd3dae19c83fb092e3dac7e352cd814a1bac3b047678ef61d9c7e352cb8a0645a2964c7870f594b1e25a885ea58b4aa4961c031029d3d3620684ff1e994b0619a8fc6a57f095c12a89b8a57b0ce479c52bb8f0e1fca95cc41924b94ade3e0879d0b2d4ad630586d0a4ab046492a52b3849a07b2958c55b0b054abe2ff8bc8a55b17fc2c352ab89fa131279fcf3f0d514aa60a5814f016201f2953c00b003e0d52874c6750ab643a289bc40b226d4a9624c849d094223ba951c6870d853c2e27c860500e63c2a94fc25524c106263438188920324045de4cb194160b4c5564c41988231265678b15092e2bc2620cc411122128c5604c41958e1274574490189462ea2475c3ed0a5d038e6248cb111d624040718c4098933124951929e989330f4624849117c54a8e243849d17e14a861b985aca53f30342428c54a53b19ec340867d16f54a6e25392998946231a94bc3ff08022afa94ac4a9158d423e7e584ff211d4a4e1f683ef24394a461698a00a46348c4504528f8d0219fc540528d941a0b4c557528ba516231c2478ac2a517129424588cca5134a2458684ff16014a26281850115e94a1e4c382d312f14a1625d8442a4f323ac93c5283942e0b4c55c5281a50217542eb8988a50326642ed8acca4ff175c2e28b20a4fb0fd42a048eb894e123425188eaa4f7021404781a30f6949e693c849509522fc293cc8ef0922241293bc08d0a5140f602a903c967f1a0433f8b3ea4eb027c0468272a4e7052c0a780b1034549c63059184a4df0fd4369526d813e14a28a1c675228549ae2ea86aaa4d3064c18b52678bfe1c4a932c66708661aba931c507199549868828fb8a4bf18342de863ca4bb16bc2d5925b87e60dca92ccf290399495e08c84caa4ab05ec0a552538c0a3c32928c7710ef5493e3008712a3eb14048fa524d8d3e159c338524b87f614f2924c50718a1491e0e2899c9e0f3c1c352524589d2104c22190af06464662921c69d0ce149062748413247f00dc01984488dbb17fc36e521b8bfe1922839c60320e5451e8a38794a427484c90d4f7d89f23df23bec33f1eb91d263be8748942b2adc1698a14a47b0c8c01b8358a4770cfc855523994360b4c55e5237816201e291ac0d711b548ce50582d7127948c61698aaaa45f140c360522d85ae2512915c6670da948a63bf87b8a44f120442f4f918ab219f47c84a898cfa2a22846c49916213f3e2c38581069e42323b9cfcf0ca111663c387730ed61a14204850308b1489625a86aea447026c0cd522185a6281a90fc76d0e1a045a90ec68f0da1486e49682d3126d483633e920ca433182c326519f865e467a90bc4870932314236ec01f001a1b72909c2d5242548561f780a0a4270b5c50246dd86620c8c36e521186aa1612907c02f00f520c6855883091030fec440520d8b6e1a9a905c33f01b5482619f8f36989b102c2048c4ca40f1ff41688828a40b124435252038d3219c2900c6910b6547fe2ed85c313e947f634e85b2a3f70b4449c51f980b23bdc22184450646037401051f78b92173c5664f3d8a7e3cf435251f58a063132841c4f5069a420a8f9c0c301c147c60cb8888a11f1de484751ef893241fc35551ed859a2a8255dcabb15492ace54e82cd15652aee1668abaa3d72a6c1668ab09387175c2ea89c2a3cb007400680e6a3c7194c352507f89f21eec3b2907ea3b70b444a051d78ed61e528eac331064615fa8e0c5bd22d23e067c087d2a30f16f48c351bf8932127460551bd8c1a16f477e519b82da032409351938b9218fa8c6c7bb0d5546162ad9166a2d71e9431e51698d0618343604815902a18fc0fb8596a2cf1a442d44f5f81e63d7a6d7c49b1b5d44f6205916288b310a422c837d0a79101620e8670870f0e1c2024f5d881641bc7ae8428a253141c6295127867a448e85587baa20300dc0e947818eee1e0284fc00d03a5)) (q (ReplayFast.packedGroup 6 0x4e129a7c09d234e4d3a9c5c2811e014e2620d8332a5b71a8496d538795d23f1c58153858086202a3b3c76722794e0e1668a02a3a334248e88cd49d0b05c40a44e558c2a17ba202c69d08090be60b482f90345370e7428dc31ca94dfe02c937e943b0b7c16e8a1ca70346cc8c1426f810a024413752b98cce4ae29a1c5ad26563c9a950c1232685460e20c9182a2cb4cac9504fe59fca13825efc09f17bd450e25e9164a1ff450c1ae90ff001e17fc3b98f5aa1ff43fc1ae536382da040a9abc55d0b024d5c99ac0370afd484612982008e3f026c38f50ff901e41ac27b800f09da26ac87f8089266943fe27b84ed20d609bc04d9334a1ef0be487b4bdf811a09ba007c5ff0cea4cb42ff8675207617fc33a86bd0bfe1944007830f18822e6e25e8d5e802719b40da8bde801f13b44d585ff0cea484413491dd04560c5c2ae84bd05760a5c14682e70ce241cc30c86e7016e43d4007801321fe108a45ec8bd254a0b3c9b18b9aa6f705bc7805211a42241ac87e921120d613e427689ab02923c040b78317222e4dea835c01b20d548462ff867524221af29bfc32300414df69b18b8d093a2e6a9b1c49926c54de61678a1aa42317fc4d5937909da13e49be921b0bfe15749ac800b003e48429bec5ff0dba15749bd92110762002c04f8208a6ef4ddc66e40f7817603da9bdc55d0bfe17bc2f986190dba0ec29bcc269045d4dde6788d138216344a9bac2bb23b94dce1678a10a6e309a4328536f865e0ec281cd03915794c6e044931aa6db092c0f7536b91d6138a75cc3f106e926ae4d585ff137b19d48dc49ab937a26ac75c85ff0cea15742c2802f26d23c3403e808d07614da62ae85ff101617cc0d99358a6cf0ebc40549ab8bfe26ac75c92aca6cb46ac32641218242137a4dec5ff0abe3ae42bf47c58cf61f147b949b38d3e46cc33849ab843e19424d4c2cf136126864d489b305b626f2398c9ab0e6226829b1c4a3170d4d86066867085f3022c04482f8a6bf0e146ac446588ba11947944eb99d7200c41ae80b300fa4d7627c9142a6b71a8420253598be6186c10453578aba17cc7e88580a36709fc8d95341852219c299dc46d08c219c28e2c41926a522f645e8c489d7317fc75c821d0af6219643285eea3670a04010445599ea11546c049ab85be0b8c4d55197849a07ba888d11111d2129c5f15111894212644774eff8cf63bfa01dc67b00753ae675c908989ee450a795c1851d770fec2a14eb9806201dc2ff8eb586aa157c2c04eab87f60e5a6e8c6b50d2a0ad26d7c6a1083a0a043384801900226f2021c5fd008621942ae8581222e19425e1c4fd1f0124064808bb11786125c5e249019202127424c8baa921f233c28388cc808715742fe80430b01240e481890f0a0e241247ecdaf11f92446488890d89fe24326a3c2830f8d200616689b28e7f00d407345a180ee37b2154c4f30e25019606280c70ce1010e2fe855d0afe010c00e81cb238a019404ac5fd0e2501969a08043003a003c432821d0396081410180570aba19d42fe809500ca0a0434a867101a2031c77b8149029e13cc27c91a70c620d546624065856a019204ac2bf00cb219410e91170bd204bc105809507e6019205cc28105510256432821d222e17a4101812f041618c404a85a100cb3ad4757831f00c90256105855d10ca080c1029117043a010c31880b9003a04bc33a809505ea07b46e88e9324ba3a8c73680a7089a107433880c501964444710805f050e1bf48cb431b82d614ba04ac28121d2034406680c7055605240b482f88087219488b81cb040a015c795831b0042011404a91b321121a4434f82b7008620041cfd33b1a8d0c6e2fe855d10ca080c2f49117043a3cac2bf8675064a0e7c2d191a10f8e0a3c358831b0aba219402b82030bd2445c10e8f2b0c4a17f42bf867500260c941cf85a323421f1c151828f06920c842fe873f0d7a13b47558527097a11ea755c47f0966038c75d8eb71d563a4470e84550c760e145fa473f831e43f482c431b8aba219410185e9222e087479585fd0afe19d4192839f0b4646843e3828f06420c6c097820b00c90e7e190831b025e082c2d786910d3e0adc9a080659d6a3abc7498dd11d720f9405383b7073e1cfc032535589f2414a9a7cf0102913cae432821d039617a410282030aba17f4318809d07ea3cac2bf832506924d3c9a9c4ed09b94d3e780934f013a02340739351834605229a7cf0109e643f40a748658aba19d42fe85f307de15fc191885b10bb46e41d8485b8bfa3c32021c0431d4639b4710828710b6217416e886493472dc45b785c113454d361668aa2a66b3c0499a534b85ba3cba7b5c5011ed531be4f981df18dd4d2633a932ca68f01ac0a65345831e02840358888a687108426f5341a67a2aec2eb933f913a261a99ecaa3059a2ae299dc1fb1a654ce60ef8a76a66f2b7c1fd8acca66b43f40a453338bfa1af2998c675265d3e067c08ccaa65f17f4996c4f30d79290e46584a9158122f645e88bb893a128445d48bd948212a445e48bfa65a290c25488bea65b124424a88baa6571a742d5502788f6409c23a53298b6e17245905327857e0a9a17dc08b01120bea992c2bf05594c8e2a685550a2a063a990c32106ed4c4e9898b269e97141c2068f4aa6330cfc98c531f856a1ac298ec4fd0fd94c6e0468530a633) (q (ReplayFast.packedGroup 6 0x46a666781fd19a5406e2fe90189c63016402b91a89bd319a433685a89bb3406c2f84d979b2e37626d8cdb11c6204d46f44dab8126023c89f84b1095a14a26cecdab1b3932e665c9465196a083465d5465841e084468e47458cd21d126eec0930122016402b8ddc9a7f10fc1ac4d1b8126023c29693550a6132e665c8d1b042a34faa15c6970ac650aaa31c41909c93f3e3028fcea8c3007c00e8282a8bf18142bf54358ab650d2a2ec6030e253efe27a834b1f7e4262a2dc607214d516602b805920193e5630383511f29515e1169455816601eaa27c56103924262a24c51b1e654e561d285ec9907264c58781c514213126a278c49094212a433b8ac0989304443398677272a320c6245395a8924e52641c6731906514e15f8c8a9907065c641544fa89e19cc46c5451803e0d62a27c6771196513624e88c6a6134ee4984544b832e153a7cbcf970ae1512633984a101ae252a0f1c23103c5511e291902ea72b19cc33b8af092231ae43308093272a14a2481c9031222246aa22c69f0561510e8d5847ea88317f42b185eea87f45f49d287e0a87b13d49ec543b8bee3a8e30b86489c4339b471082871d4550e6035822ea86f0e6482d503b8cee40eaa1ac1b90b6550ce2318f26a863092c8d0542fa1563902a16c6710b6650a60de9428a857188c2d44ffd80163ff2a14c24b053e07b27dac24b052646820ecc1d91f69509e31187e0a84b181c2c043d39ec20f4c90e542389ea0d2c221535ba6b60082a10c61d24354e961fa93a4a83f188c90e541d8d32149436a46e585c61a042e291030dca3ee2418c3390b9e20c29e0c6970c4616aa881c1df2781218e4318d2c92fb25f412c8a5e9f5f00f40208cec901b19dc4064f578a02332a7a0c67f09fe3d0272ac4090d0a3eac28184831f5d049e27384f3024d38de72884ef0956369601a844298f73cdc2048f5697031a04413471b8ac6395238ccb8118f636920e3c71b0e32071a719c6050b0d37ce06180c709bd37ae27b84489797185482d4b81826e36925a1cbcb17020b8c5a14de7a7461b526edc33b0ae136de25886ae9b5336a409a81311b6d36a66d481371c6d36766ed8d9c9bc7402c3184d9f9b3e379c0998df69bc337840998df09bb737cc0998de29b67376c0998dea9b4b36cc0988da498f704d471949ff93ee31ec4fc89ff0b6a27f263fc1c5163931d6881864493ef31d463f89f70b7a27d2a0dca87038a280263fc5b70b9227ea63ac5c50ba2175c63a4c7b98fe31ec2e08c7698ff16ec2e68c7ea83341ac07054179a52043c671429b83e607bc14d81bca82b006c070541380320d5a831cf2920c540fe277903ea8230704104540f82de411aa06c3ed023d502e25f8126a8130c9c1ab540783823d1aa02c2390ddd0c7e18f83e506d1500e33f8ac2a8031a0433f8b4aa7ff00249fd40ef803a00242fd80eea7cf05d40834311806e00841a493e6854b0a9414c8310a7fb15ec9f353fb803a0d5a6a3c01f003a351a9fcc6070afd4fde2fe82a892ef25a42e58976a7eb2344466850311b509164b689650a02258a0dcc1b9048a07b29f9c16702954d8e0649362a7e30fac194837a87d3183479785c104b21ea21f1c3e907c614f29e7c5f9279d4fbe3018228a7db0ea4833461189ce143c26f45058c22141436053eb818204129f4c24d03e505ce0b981068dc713a437153e7806e07529f2c693095a1aba9f1c55b255e3e2c7c4803724ba07ac0e653e181ae10ba3c8c56506de16ba362c7910d894f7e2768712a43f487c21753dd8d321b4428d93db87da0ec29ecc5fb0e254f5e2b185aaa12f425c30c85ec85cf0b9c18853d5875e13729e9c03726fd4f4628d91c49d5f164c2c68eae8dbf1a1c36f8f6c88df11cc23781c08dfb06f40f840f782c2113c07b406180c21bf407a53cf8aba17ba9e6c6170bdd0d9e2748366a2d710048b553cb8eca1d329e4c2e905754f1e34286df1f55103e05d840f08b54f161cc85eca787046c7e553c184fa0a227d9c4991f654efe20c851b08fd440e88186a6a77b042c68b5133a2661a9240ac1c31e111f4e30b880a8f1315643e887d30faa1e3c3c486e110294a7e2eb929ea77705dc17e53b38b4a465a9aac693276539562fb8e54a54301dc9aa50998c0a426243fc5fb10fd1d860528760a32313b495050ff8c0e43fa85dc4e921751fae277919081db00f407643d38d221faa1e8c3d30d760f429dcc26704c202829cec4e727394ede2b28372a76b1a3c368824f1b714ece25786aea7631e3c2ba53af8d2e18bc36953ad806a0d529d5c5170aa14ea60cc93a2a0fb187c83e43a3874613729d3d3a30da61b5418a8313274b090c88e53a385da0bac05053a185d61b4c1218faca73f066418b539d8a1e15423e6c7cd22e94e6e2808f6ca0af01ac82b53998bde1fec2d9539780a601641eb539580aa0164271447981fa11ec75c8478a6b746cc9ad535180aa014c042808f26a14e4e333866901a54e462af83490afd4d76276935c9d6b3ad42c3538f85ba2a4a2d1c5a30ce14e360cb9058a6bb4d4c271851902e202829a7c69f0b5d422620984171e01003e844800ea1ff15840e48580801f4d742ff8675001e1af24d5c08b209921960b28f00808705440a680c321f9003e00790ff135613b4279934f0bfe15744328043270b445c326534fa55a3cd439f934f023e) (ReplayFast.packedGroup 6 0x90c83e80a104ee0fd48be43698b260da2478c5630bd216aa476c1710da923a627784488e03086413940cd808a0a8c33887c7019a3bdc21141e783ce1c0405f48e181964d8246ec7c721d922ce0ba81028db705a410d411d817e1b6c08e48a9a0fa1932453d111113f4a9425484a311fd218e45388a9093222ba3b9c41128851d2e16782d315211c6638c8d988e472d0c5d282db16f51c0e5a182df05ba2cd2234c46908be19c2379c6f3143e28ac1718a3c8de7287451482db14651ace5a082e316fd186653a8a69093229822d8c8b9125a035c505412189da0482288c4f9079d134635988c286f70fcc1bd44cd8cea3f721bdd3b30b4a007c1bd44738a2a40ba232c03706b5115e134867328a5114e15b8ca088571a441f2c61527ad0f766b18d3303f2347a1cfc7db03721c6a1b5ccc7197607ec65b42fb873e358a0d6d2351299056e0d6815a8403340c0f2c1f91a0906ee16e82df166506b60d6818502fe24920d6c9b902fa249a0adc8b51166060444f409799a6025c66f40f5819e049204bc1fb19a100e643180970072347404bc86303fa07e4698403983f63462000c5f700721abc00086730d7a20342778f24800300142fb86490c321dcc32880390d5e455c88e86930d2a1ad400084fd287619cc35e80971ea209a4184826d02ea05c40d68f2527be13ac072807f01ea056c4b288a511fa4dda0d6c4f10552039403f80f502b6257c452946f12c1056e1fc8d9b02b60b8c5a58b49091223720adc8e1171212245c340f597da2fe45a9896d10da23da04bc0011131010616a82cd12a100e62fb80390a8a1c4a01cc5f7287600e4293880d096900e62fb80412042120400086490c2a186430586510ee613f4002943b095a00e468d86e7223a025ca1d80f5181e2fb460288f7260625b406b8f7f1ed2450207ac5f70c92185430580f502b623bc6048bfb0d06102c36087d10eca10ac06b930312c9056e2fb86490c2a182c0ad88f111da1a0c20586c10fa21f5c3b287790f0e10ac263853f02624c0c452415b835a056c36041ad8fae1e1c7bf9303127103d65f38be311d21a0c36087d70f0e3dfc981895e812f025c5f38be317da23a45f286830d821f443eb878f0f0e14fc0c28ba920ee29043ee89c0812f025c07a81ad17ba0cfc60b41ad835a2ff45ea8c110d061b043e887d70ef21e1c86a913c835b0cfc55f40f597a6301a04bc09701ea2b440d686c0807320ac25680410a3a17dc32886930d62119c22e90210c9218643b980050142098c7a880b303ca0ad40e785f70ce61af49ef84cf01ca06ec01c866d0ad215ac069802083cb17dc2688712837717dc339867104fe4d62020c0410a8a51b2020c5f70c920cd424080010c2a182c27e943b0082149c2568097035a2b4436080f5158106b60ad8c0f17da301460e8fc70d161d945a98783238e14fc0c28bb282b71a0c3438b4f238e2ebc1668b9081eb1f443b28fc71589025e47888e911ee23b434186c100c343147e340418bee1c4ca3985f70c92186432880050ce610ec27584cd096a0d4c349851d0e8615743388263002500062fb86490c2a11cc1c385b1000210ec38940018bee192430a847307ba025c0bb806100820e146b386510ee60e1c2d8817119fe000433986bd0a8a12d2000c44d095a06ec69b858f04720a1c05f87030e0a1c843a581ab03ce350c00085e906d60f946c240978bee192430a847307ba018402083850ca20e1c2d894730c321dcc002943b0ce611940508263037602cc69b858f01ea11349aa80970a5a00dc25f874307420d4c1d48d8481eb17dc3b986490c32185423983870b6251cc00280a128761442030c0610bee192430a847307ba03d41c28cee81eb33d4030c5f70c92185423983870b6251cc30c8773000a50ec0ba84670a220282020c0050bee192430c87730ca2185423983870b6251cc88e8d17287619cc0208d6b1e4205dc135826d01660bec2328cc7050a025c01b80350e86337c1a983b300c101062fb86490c2a11cc2d88651070e1dcc02082871a7a3c8c6b140419ac617dc32886490c2a11cc1ee8387000a18643b985b128e644746c68d1702aa02b41ef804104a250ec3398f231a7a08e40ad8d0102e2119405082630166331c04b804b006a1bcc66f86ff01e9056e11c8041009a056c379836508a6115c38e81e503ce06a40d687230401144698d85110a5d16c62fb86490c2a11cc2d883dc88e7439487184730d5d0f761ee8d8088cb12c4256852e812f025c3a18f8906aa07349ab846507524c6a04bc35306b20c8c78e80970a5951ce003801928b236ac1ac4f238ce606ec219829a87bb00142fb86490c321dcc328882b223a1854a1d83871af6343c1c58d6d07ba1c4a288c5f70c9218643288005096214441318f23016651cc1d485e528e151ce78e935706a551c685a835287bb02b421d8545281a06ec6bc8d3507ba51c429685270dce05d40b8844d1aca33b40ad8cfca8e313ac1a9874328a3445c806540d878a133ca0641bb8eae1d0c0dd81f5001651420ddc6730d2a1ac40f781bb0016403aa37c48926ed51b62fb8712a8d7104492151358c0644d2804c05900ae4022a34c3ff0a85519e20484870855519630294649b3f102c06b842a87f30fe46cf47b380a601543d9546589ea0d2c9cb501d80a6015c80e4fe58126023c02c80551fc9))))) (q (q (q (ReplayFast.packedGroup 6 0x234424b88caa983129424d8ac0a33704ac094919b01a2007404e837508fd52fe0b88128a2d7172c8b554bd8d320c842cd8374a9770ffc32254b989323d9aa5bc62320b5504e0039412a96b0e6484554b38cfa171435354b187de0ec2a57c1691f3952b60878cc8a957014c11341ad835a2bca069c0fd01a521ce75c8872a953189c82d54a79186035c54b50c188224302a52c0b10335528e46c894b01ae2bc24b2c965153d4c4e8fb9312a9431834888447b852211eaa4fcb0f128a060455a4965859a2ad2452c8a512ae06144b2549d8a365124371869920aa188c8bd549b8c2e51222cdc5230b3551ae33686690b560a7c36954678c461d024e8c9d109c53db61718f6ca88f19a4368542f95320b4449f4c2988020ff461452d38ac64b4a22cc48508b148be342922ea7fb19dca3550978bee425a8ffc66b23fd47e604d91f8a7df13bca4d51238cbe448a2b2c69d0ac940b627a902ca783158c9e053cd836e4ff29acc26927dd244604789108f231a743c840f7821a03da972c5f72799465627891949fb713a47ed51578286455a810c5f920414ae634c9446979717dc5e54e37882238da926c5f726b13f663488fd8a3ff107c95c4f4b8d0a3d2a8fcc2eb25c9478e27b91f89a27043468951d384fe49328bcc5cf23fd4596190832b089130165f78c050a062fea3fbc5ed0be60fcc3fb512b87d642dc793845f0b4e45926ccc4d91b313dc60198f7090eb0384072803521750f26018832307920d5a1bfc87523a60e0c1bf8d7090eb21d46be51238cca19b4895434381be03741a15045849607ca06cc5590b6e121c06c5043867e1264a174f7f894e410c7bf47bd8946492c3c187850f1e1ef48f191788a2313141cc8510860b0c14822507fa2461aaa778c40920fd1d4e3a98ef0a60b1b8488851c38ab24c142da91d71e4506be25681af1f0946f628191c2a207180c81d468d8ba61a341b2855903be16627f9c19306313eee17191bc9f671a2c881475783de1d5c2b085808f4718743f0476f81e64f1a37dcfbb0a69116e30687a2881f1a448c291b1179209343f440d990623cda015c4090cfe12643548fb30f761ee43e187650ede1e1ca338f3708b6103c29e802b02aa042c06c80ad0df63fca9e3c2e304fa4f1a3c4c60d0f1245a2a4dc4b1088945668ac86a4a20b44143534f5989e63d62a4ccdc906ad525e06b9132a89713cca25549589de12c42a647758e1a1dd273ec33f241220c68eb8570842b171c0ef8e7c838f1274418402583ee06a410a8025038d524e34e847aa923411c270548f8a3e408a9aed35d075a028428ec51d024152360e28b1aa5a7188c82d85f50bfa1fea61ec0cb050523fe2f985ed049218c23d1c7a30c7923f647e92d317c623fc2498c3ca91713d42215489887e4f5a69fc0351a7d490e2ad9242834702d40d15487a8c240caa42c47b0182409aa41c035087e3cd4073548185560ab412589b8a8ff092c0fa547d89621ad29efc2591d25426e2ac8f22864f4f7c36a41af8822426c221803506ae0074193832108ea11ec0ba8101035e21f2a3dc1bd232d161e2fc8586a8f3146ca3bc419212551d616e8faaa8e713dc0a85149839e074c3018fd49847119c9b147a9a2922fa419d8c228d8f1ea436349a993522602a37c6470d79514e23393e6a8131a5c28a862d0da14f7e18a8313274a1b4a4e8c125025605c426e49cd9ae20edc6b743f787ee27344e853d7806a47941ac420f80b6083c6e153b3a0660dca911c08b24454e4e00d801f254e3f3c1ac534395924d0655f931b867e2b024e6c9cd07ee0ce44e243f787ee273297dc94715da035c46a52a5816201fa942c6170fc13e767ce86d4a46b0534016814aa42b00cc017814ea377180c4065157816200b403d512ba0660dda3c0c53f0f021312890c5012256131a11ec09f048608f43a049f593ea16d42df89c493eb271c2e589f4996717ec6594f07969e173c7834d07803e082412482749a0b340c68381f71a09446e8408582a2230ffc31e50ed89ea493a86ac5f7101e00dc81041e5a1aa07946818d2b0a72349a0f2c1e503f234ec29c8d36a1ab363468b85391b25431630b86d2a05f17dc5e5871b1e2a057280bc60326e13f7630d90169e470cfc2b845a9869a011a2b2c56506de16a2743c609045d397e27785549cb30ba48144dc9803a00340704a7181ae250a533caef01ae252252cca7114ce0ffc52c404580b2011412692149b8b01641f6911a96672ccc6e48dc1041a37126cdc19d016a0c4a627cc4f0a0631826ccc17125f5350e0b88f009a63357c674810d19a905b68cb85ee825b05b40964d1f84d20c4a68ec5f7101650242f648dd808a237268dc41128452dfe30593ce96a71a7457b8a9d16a62dfc3e288d09a3306e49a147c585c609f407984950f8932ee243920897ab17f481d4bb389ee4a125d2c65d0d792dfe34f8a8496f70b3c54e4b538d2e2c5a5a7c5cf0ae92d2e0c6813f020e4e4a5a1c3a92049168630485a09683093c8904b3581ca4742599cb331d0e084472f4b33842a083c72c4a7580624dfa520c63107de17ca51ec3a5145717ec82d4a1f8792277250ec21904e123760d888dc8e0308f438049c1847a46ea4dcc1bd03dd11b6081810108c211b49a0496d8bfa08ba493c0cf01a2169e2cf85a70ce1168e2ce85a2924b1b2c2f3867091ef) (ReplayFast.packedGroup 6 0x46c30983310595259e5fe8b8f12c730446098c1513fe0d4c168896709e6301c1ff84991e823b5c8c38bf30d3253b41fb427b93fe0d4c13d833f1c8a143460087a99726307c60c811b0cfa25ac82184f318151436286877d9716300c5ff867d20860b445fd84f312c5143619f8e4508163b6c64a811b0a1a0cc4309c96909e630242f1c3ff1dad0cc62ac91df06621e32286c33f05960b345d742cba3be0b343c982cb17621f048c3433185860b043cc8ec50cfa1a2c1748b5085972404279895684f727fc5fe8b8f182a304413d84f305a2259a13dcc13180e0ffc24c8ee51c8e461c26092bb0f8508de11b8f15059619cc347929307620cc4338827b0b2214345c2809514891646339868f0ce2188c90094291ec114365608591171602542864591873216442f1833f0c261d2660c885f09023f1c3b4879323be16eca7d4613867e102c04a922110be12043be8fc702361da43b187930eb61ddc9169501098a25a498e8c088bc70254524459188162e3c5c98b91067e16d42ac922d1f2e1e54345876b165a3f1c240918085972afc11b8f15285608dc78a835313fe0b2c5c58bfd17c2300c5ff8bd101b219f47228bef20860b145fd8e890bd21efa165cac10b2227fc1a9840b0bc62e4c60f8c1918261ea433e85591c8a3a241658f968bc716444ff835315920cfc7228e89058a178619f8b951722325406c922d17121e5434c8c2f08e916462f18ac113fe0d4c6568ac886d30cfc5ca80db172108de1b48237157e02543a482c919462b0419f859117260b3c526459190be12047e387690f2648b45c882cf14950e6e16782cd14690c7e314921c846f0da455f85e105920d4c11b87488593158c31185f4846f27fc6518ac10d7e102c19f8e891db6391476a839b192a0b241658ec50d9e17d476e85570ad208dc7cb8eb91da61644309831e992b0cfc5ca8b910cfa410c06c8b8d0a262e222f0c5fd0be6197c35e436999520da43398f610bc21af21b4c369157d29161678a3e86d332a464a83690e932e2c286c2cf14890da61b4839d8d2e223a1b4c35313fe328c56087fb0d7e0cfc7628ed51db639dc1cd839d047214342f086d31dba1a648718ed30b260da4309c7490c250b1e5c98c1f18320b1c33e85591f2d328e5248b8e992b17f4a5b89ff194632545c24ca38bfa52dc4ff8353194617f4a838c95170d541e2fe8cad867e1432651c9ff171e325635e8c950582328a654c24719521adc2fe94110d321a5c3478cac9db73b6c76a84c11c8932b65678ac115964d0c56480d9158532a638983530d7a197c2f686cf0c4627fc6548c95195a329c2608bfd17a22f828afc08122be00b4224540f89d60ea4a0784e0a6332fac98c8c14a7ab001420f93d500415416273850f0cd6199426e85e529f9540e7f88670aa0330643cd8bd69fe300147f854ff8a1e1532a7ec50f0da12fde19f8ba891eb23d45fb54fb93ea2722a7cc5f71bbd53de25c8699217a20448bd52c9a5924442a7ac4eb075217ec84984e11e1e108409251898c464622a79c86502a153c614981b88db70c3436d4e95816a3a52470c8e1020532fe2b185fd0bea1fec90049cd939a32faa77c4fd289553b63e187870f821b842eb94eb8fe6444495ac4fd256953a66848d610a7235720c4c1df0b820622170c5fd0bdd077613e81dd05c20a22a73c0d71ba953962dd91dea9c719d483d50a589d24292a70cce503ee338a100c2011a2d3b3e03e81489d93181c81d4e0f81e6383a73acecf1cea163c76454df891a1bea9a3c0771d0d0f2e30382a8860f0f2c18352ed887e1cfa95bc559256d4b0e659866b212548b62ac85b50ae13be60c9934698ef00d496149fda45a284a4fcc4131df1272e4e589f918ee174c60d49f98b8e16ec60a49cb939627e42dc89fc9bd319b4334866f0b5e4bb46f44a49859e2922a6ec5ed0be60924a084ef387323bca783c33b1e0d536e31183d2a8a7514c0b98db8a3d318141a584f523d13cb6793880a9dd31abc33285829d3b15840f84dbb94d21b9451145618ac206c42c04da385e250726cbc499141504d66d18d96826736ec09a81331be936ee65781311b7518d631a863b1d3936c602a8f2c9b4736c409b81311b453a3e9448ee9160532ae27384ef084502a60718caa814f029c6e780af1b8d029e05380a91d1d25f64be8a36841b08346df54d986b20d543028bc889ab13541f6936ea7bf175c9ef4c3393aa30e42e68c32a6b73bdc22452dba5b64d6aa6bc671083f108420f8020a9ab3afc31c8e90a9a71b4c29849e5890e12644f254a98aba52a447f54d1991e24daa67c02f03a5252e168894aa49312ec9224f1b887e039231bc6371aa218e46c646378c6a18dc6a6445588aa364a618c5fd0ad608142f747f980ae1fe2610cbd718420cf46184b6f969a2dbc1b28b609dd32c5c2838af69d8749246354bf98a0213fc5fc487390e63c6a757c1c5143539b64ff8ebc92ab3b0c7578e6c9263299c46b45098a12255416789309d2f3ba431b8e96a99b1b4c9d286d4a99353240a454cb82920544276937aa99346bc09648f5889a49e4606848f11e92fde93c890b17ee129462a54c78cd219b42d553cb87aa03e41e74f39890a3ce49e58390a98b16e42ac8ddaa9871a6c28786d4a9830ea4515542385de4eba84cd4230cd64262975d4c329824bac57454c3918e)) (q (ReplayFast.packedGroup 6 0x535a20fc005083d2fa600292da97cb00147b84be1800a53323fbc0050fed0d0e002834297b300149ae4327800a0c9a5e8c00522352ec60028dc4975f00149c94bad800a463a5cac00526212e4e0028f52972300147ee4a75800a29d25c7c00527a523de00288f6968300145a048a9800a22a25c6c005261126ce00289b2971700148404b89800a50fa5c3c0051bcd0c460028310970b00149dc4b79800a4e8a5a8c00527512cb6002907c949b00149d24a4b800a4dfa524c0052701291600291b2946b00149a249c7800a3f3a4b5c00523c50d8e002836292d300148bb4967800a44724b1c00521e921c6002887084c700141314961800a41b20c7c005031d257e002906892af001479047a9800a3d42050c0050141008600280208efb001477b477781ae231a3a4c56925bd1bee27f86fa84f7143c849404180822aa2080c005264502664468101013209ec32992c70737146c3a4427b81322a4c13d810109da51741cd4101952647ec080827b09860da2080c10111191cee79385b28203226413d809909da1cec20c86990a36462c8be9191024204048bd473b95260b2c04c827b1132194c07184b309da0d4c30186bd26863292329c50f0fd9153630b850f29fa54147ef86670d364b94870861084f7153413d809909d6178c1b445e1852a05ca2a6cac10ca6153413d80990e76146c2908ac9236a0d4c1598a7b11fa12d40838989157e0cfc2f08e2311e603cc5fa473b84f61cec54980990e9247ea2f0c5cd0bc22b1a3a4d21d09da1c149e8473b84f6194c96347058bbe1c4a329c54d04f62a4c04c850f0ca61fb4168895e8ca719542408ac9157e139c1988ac30d1e143c36a82d922fa48243b1873314f609f47b188c68a9b09ec54980990ce60b341cd82d112ae13b4999427b959e2b3413d8ac9152602642a688990e0a13f428d80e315822b1c32982e90fc2182ca0185c90d4a3cf43e0817b0dc20c5c12891928ca750043294705988245f456086530d0229ea329c5c90d4a47ec16587bb2156184e19a88608a9b026413d84eb0a1e348444c91950c26143c8be94f70a9909ee56083530ca609ec5ed8c1f263230341ff90d91dad09ee3298ac904f62f6460591bf21b2177213dcc4104f5194e56480990caa12043298bd9183e2de486c85908cab139ca7f4653813222645648a9305a22b3c273850f04f6120424390372896258213dcabf0b9209ea309c0050d2e50246f345e38c121c4a2f0c33f21561e0c3d287f325d244422eec33f2086194c32a91470ae1164691d8e40846f128413d409986d2026411b84c3111914361cc8bca8987216c22b86011bbd11be03b92a1029e0e6492b444f8ac64e621f0c4f927b108de11b836985962a4a198c4af206d0b2e1678a06846f08dc339809910b62232161c5fb296d08de56090d9159e22645498ac505a20b3c04c840b106a281c49c860900ee216c32e823723de2b1a11bc005032e2224044809d0a2e379a0b0c60900ee08b204cd43b013104b6059814c81ef17442db89c681b3001419382ed274e4ee47f94099957e2b0404c80d901ee04b41a98ac9067e05846008bff0b6a48b43ca876b10be12042149209080e2fbc87d82c282c32b2419f809901b203dc3478673025a0464205885f09023f1c3b18777098e13f490e8db90c524dec0b7801d019e034409483750ce211fc2ee82a9096903de3478673283e158c1f3817121de19c206cc237157e2b0404c80d913fe04b408c83530d7e2b2419f8e2506620b2c0b08bff183603dc79186532086302427982d112d10cc619f8c01183203dc8ef42cb825a0cfc712833f194e058416786bd0bfa292a0b0c33f02321afc91687930f8203dc9068c0281ef1e543b5878d0eee102c7e384c7085a113c0b080f70e0a1cec1f08ed681b32e3c1b48b868133026433086670cd619bc06c82c50596507c31194b725a60e741648cbf0bfa3d1c819846f07e23f62165cabf1582026406c840715920cfc1658c1910be120421487690f26477c2dd89c885970cfc42f848108521da43c9922d15950b1e00d92f881b308dc06c427ba476463211bd42b27823c5496940d9957e2b0404c89ff01b219ac2038353046e1aec13d833f1c8a0b1428685ed18020b1c76d86cf1d890b16333936f09aa408a13dc96317f908de04c89ff01b21984203835313fe0b3c11b86bd0bfa328c525833f0662391211bc2cd175a2ec49058bae81b30d4c5c78b8717162e545c8833f0cfa036464a904317123b6c5c6936f0c521efa04cc2370d76026413d8563296e3c542c8427b957e2b0404c8ac9067e09ec3a48c0084f70264564833f06a609ec5ff85b5245a1e543b5885f09023cdc5f784af0587178c5fd427b959209ec2e689f484f7102c11b8099159209ec19f835305860e6442f8e4509020b147e38e890ec617a43bb92ab24390b0e19f835310be3b6c24085451f8e3b5c3b483ff0f2648b4604427b867e2e2c5c98b91245a1e543b592271f8d026611b86b90d76026434b85630c4652dc3698f152859026655f89ff046e09ec5c38be517ce0b345d480991e2a2f9c5f482d112be13cc5f183ff1c8e3b7c16282c11d163b342f482e91dd63bd42c98e7e81332fac5f085590cfa2fa4168895f09e62f8c1ff8ee51c8e130c161809884f727fc1a9827b1e2a259c19f8e450efa1ea4205833f0bc2) (q (ReplayFast.packedGroup 6 0x4abc01b869f0bfe0d5484e8321236243a414f828f1a3e004a2b2cf8b255e00dc2ad869f068e49740f58475a02e0732043cf8b255e00dc2ad85ff0cea20ac04382ad855a4e4420889b2855b1a7c33a8355213a12f43c8856506de167423a408790563e2c9578037068e291433a855b0d3e17fc8748daf11ba11c4156808728891b3634d82f10d992426253848d12113a2627386bc9cef098c32849bb85aa26ea4e2c9c513f938de71b80f6938b16dc2e8899691173b0c62f451d8832147207bd17901ee45e444589c493a3104c27489d10186138a723d1c520aa518a722c985059e25e2720c089011a14b271bcc47197d25ee16882d712f5388e33b84130ce137ce33b877d1365311e2fb86150c9130fe61f8c4693af275c24689da9bcf0bbc0504ddf9e3e4ddc4814dcf8cde0a8c23f4dcd8d6e1942297c52f02e2138a6e5c5ad0b560fc49db4d038452533c115459f8cd6167c23f45a59c6e340a2cec5a50b3a524c07f82a323063e9a6d2cda508893716250944c9b6319ec2808f3e9b5738dc2558d0386ae4302238c66b08e24d3a24acd03119612545724d03890e12844664cc3a2fa0fd43f0402b8a0600aa65fc6a321b132b60f5934e8c5f18bc31680a087f30b5455a40c181820fe2654ca4517d100ee281848d0075329e2d0923d10c12e5620d8b94994b535475b4c7785763af260ac4a1292d0f963e68ace873f0e7c1f24c13895643023e6c7cd1119302e7cf909521ae05dc3f647cd8f9a302c27b8c129817302c62087cd113229ec6018a9305c63bfc30582cf20e6281a23bc4ed217a106423b91c4982719dc85c4c1189023d62605c89914f6300c549819709e6302c240855498174c744434823a63a208a601c09915a12fc61d785ec90233014280850717e111f627690bc88ef12f4408847d08ee0dbc85b4bff80ee13e40a647cd911a1f3427b8c1306d11f36567809911320da454991fb15a22b045648acd14f619ec98982e317fe16447dd8efd0f9a2afc565860b29822b125ffc48117fe31023e6c40b0cf616443e69133157e140406a8077271a2b1a5ffd4ef133d11be27c846e8e77189431380a0859718948d283eb20b503be39d905a81332a4c16580ef1526026488191fa8df7123437d4951897642ba445c5c5182103be44580ef23f625425d6c6bb045d21d66f98874939b188c13a8373285522560b38106906b00c486f47418a4602822fac193031a0c2c97e93af0141112e0e28ac8876f505c68140ef81de0f841db43b9861a2f821dbc0ef10be026444c80ef08960edc3da80df01ba1a3c27b81af0cee1af42588435077205343a0831505d64dec41a8d990d9e147c06c94111fe217d241ac68f243a177c41a474181322264077868f09ee06bc1db83b9029a12c4225843f0f6a1d046cc8865157d1d066dc8bff061202da1dcc099089610d407783b701be226434784f70cee1af486f831705d60ba48d09063007226221dbc09901de1a3c27b8899035e065c0c683b71eea3c5c605830b08264c1a1dbc895113203bc34780990896455c0c68193087e36ac3a08bef25262afc1dac3b9139a0edc1da8dca939b3a941dd8dcc8e830c2c7b092fd0e81225644c80ef013213dc0c9921d1b720254314881a90cb273444a83b50776330a1dccdcf1d660ee4753444b81de226404c84f710ca104c20b844b02960f9c9bd8db88897026444c80ef09ee2194209844b09621a3c0d7818d260e277618591b490cb1a3c27b86770d7a37ac432815100620d5c86f8bac90cb37ac9ff844b096213dc81e868f035e19dc0c989dd029e2ffc432851f17e62de43158f6097ff1a3c90e8629170d27760c6868f079200c409e84e306ae277498340ef813213dc33b86bd0bf603ba41acbff0da9206e40d8b788dc74dec78086cd8a2e1b520ebd4f3029d03be44c809909ee19dc35e86cd182a03bc06e80df194a10440eb8c030d3220d463b8ff1029a480c0c9818d0dc61b5436985230e8318ac05046e396f2148c314944683af104434c80df01ba13dc33b86bd00a605048ab807d21be3fc4371808b011a0c5c18c920328220ba40eb94610e82519c3679442994b1b3447a84bb21b23642077c44b097613dc33b86bd082237ac07792c518ee300e9e885df2891112e27b90af088a112c20b841506ae300c01894f299471b5493e86d2992b0c5c9e4831898ef4deca0e8f0097ff3f6c9bd4bad862e27761748d468d9b226404c84f70cee1af40cb8c15175a199c4ee80dd273a065c3f685170d9a3c047d6814d016645b24eec197271a37ac4ee87ed273a022c044808d17fd2eb627b86770d7a065c5d680dd01be328c63b84350aa931de3f68517100a3fc435e93a1032e50443388c9528c243bc1748c769947143ca7e85df1fb532564028ff1032e1fb428a85170e8243bc3678c77829a437c7d64bad900a4e845d685150a1e31da5d6c6d10c522eb263bc51717fd30be1758a3498370aec7cf4c1597aa0262609c6772665302e27b8677088a110c06f8c079a8e0d5a601cc7706ad0b0e1d482c2980351849d94bff89ee19dc35e903d17fe063c844814a97ff13dc22284490a9241640a583cd00624fec7804bfd8a2e09b49cf8b2c97f7147c36b426d84da1ea4596931497eb24e416b8a06820313cc0804005800a4d6a3fcc0050ff12fce0028db097df00149d34beb800a) (ReplayFast.packedGroup 6 0x479c08590fa880b10145ca8020a1f7476466d50f58ac64ff274dcccf03ee33421c4cc0d1aee0e246c649f1879e42dc7fc49d3803a0d6245bc8b707f610044e948b793e20ff44e748b59d3622dc25188b4a1af092c14d4e9b895212944f94d73a9960c5a606cd731b120e2c6c84bdb983e2f6c1ff8c0c9a334ef467a48f38c2a2f2c68c871a91df185422748e791e6239c1ff88ee922f33d41438d3c91f73a6c6af48f991f6245c1fe88f89d633ac467550c1848209ca758d1b719d9242e01b835691eb242c47a4e6fa91651943be48fb87f6100447d490ba4f2242a734ce690b1a163c7584e699cd2162c7374a41948217ba124c249041142062f785f100b23fc27decfbd21e20c5a750cd39239634a2735c03506b1387e7508e1f050e39aa691c1c51a45303e1908386980b022c04d819c97f30dcc1bf4811902230145fc8c0e9a9335241be8d4a9ddf0fc438a46378c6e3652773cd5d1ac60e2c6ab4eb99d72358a62acd5921023572485cc55094a122c4854c559232124c62a4e9b9aba0e0c6ac46398c0a410231ac6351dde3a6c31c8ee6a17b438c88c921ca14f05cc9f386d4a11b1dfc3b14c3987f630e2840c37d1aad3e8604f8fa0a0fb04e41e147898a061e22836c33d25e63f9a3c5c5430f16045a834d16b256a4012831c3fd20c53ce62df83fd06723ce2831c33906ca3ce282ccb8b148a21f282ac35101be4292827d2290d4d2ef634d94fc976f2edc19f8bbc9e5f0934369465785c63cba216c78f0eca15c432b842c9f270ffc88894690fe619141f1823302ae3e4a7dfc4870b2100167df834b289e072c002503d893a1642237cf671f8e0354237501d80ae014c1164bf786762fda4dec6071379098e80e826328720282288c4ff0a2140b694c88d0a04f4a4453c502385a622e274ad3471d2a0582725cac707fa2b620adc15b1c953fce06f80dd17153f760ef8ab69fb3218452585a09d9f261c0e28a0494a710045294b378d3a10442558b368e8314943a04bed81322fb26efc10721ce4fac9f9459b820e439c9f5808902ce3b3a196c59b0659167e332859e9b9f19a46e745dd893217724e5c0f713952ebea5e93208f131a0c3c447bd8b9e1ef24e3c017175d10e62af89c6818f10e4063459b8d32166a60bc099182d157e2af8dde9f9f10548164b4b865244aa0a2c145169506be34981ae97b310645ec47898b9a1e223abc23f0ead083e128820e975f002c5d74fbb8bf24d5a7d3c2cd118538f616a8e3d1285238e25488e29f2f18142c04f719e4e0f3a7b1c0e31d790d6e01a835a91c712444714f53a95e1b527a8ce450bae3b1274bd04f0a462de231ac6351d2d244e50582cf152d11be19a846e920f241c4894279843e09e276ac51320520c2c2a94b5f9daa3d444964b5b932612644c6472396b61c8c5af4b5b893212345ad4f51859e24d27a0cb1309322bba1fcc3f912893cfe33786692342531a445d1f511153c86587849915d52d868f68ab68e47121c5b047038e061c8a6f4c6631bd13a167428528987f485c61f4a898d022a225fec6cf17f92d9633e8b64989f313c28091289dff0b3c54f4efda11a2bb24bdc97b12453bde9bc8aa697772eec16d8b989dcb007420d90269dbb2a7c1678a129727022c044808d03260bf45c94edb8e964e0c502496f894225ba76ac2d705a2280a5b2c67f0d022d924e8c9d1215d3b4e30490409d9b0aec84a4ec5942e3b0e1678aa29d734d7c6ae4b379ca216941b79484944f289c1678b369d67351c1aa4ea7a052144c8ca8b789d4b3f1c5844e8b942e0b5c4a447cd8d461f32724c6a30b9e1f3271bc09b24d9021e33a857b010d382e28a80a09bbf0d1ca2f4dafa79e403431483b08acb44b42b24c4b80de0f524ebc9d70b8a312a60ccb85273d27ee017803302a118862ad91b106424972020c0410c4250ec26b4621808238dca109280855b107415642ef85de18848d1426b869209aa4f2c34b28bd27865c684fa93bf43f439f858293af277c2de89e0818f031c39f49c98136022413949c18b7a265a2b2c56503dd034693f89990b7a034226bc9c10d46135c4e485c5183127062ed85d50b8627ea4ddc9e513ad0106020928084d7156c1a88df28083010471b826b0bfe13bc8534651870a336a135ce37008217fc4dd90ff1b5e405c328826b1bbe072c4e08e0b1e6a292c8064e0ba04238da6efc7431c6d36be33a901e937739142ed8368935f19d42ae8dae82db44b40b640c1a6c60302494c17b235d229601c8e448b3b2abc1668a988acb08fc1144479811601ea156c6a108f1021e21986708083021c15686a3008238da156ce37010e1a8c007901706d2176c2e180d1935e0b4449440138cda004c2c04041801e0102066c23f0535010602085db0b8626ec49440879c6e17fc415869f1f164abc2ad8037055a167415686a31c6e17fc7c592af010e49e425d80370d3e0d5484e8321236243a41478d5e810f0ab43518e37010e3e2c95780370ab61a7c007867510560d2c1a384b301c6497452281eb17d60084293806521d20334068819f1bbe393c7058e4902b604c42ed88a4855b1a8c71b8f8b255e00dc2ad85ff0cea20ac15680871f164abc01b882b068e29142ad869f0cea20ac8748daf11ba11c499240879f164abc01b855b0d3e17fc41580870aca16769c8925d03d637ca2b2c5651f16)))) (q (q (ReplayFast.packedGroup 6 0x3abc1d08a4f859e2a9a1d0ca2914b61a0435387bb27620cec52741c78e86208c0e386770742304456c82d7127613dc8f3927d21722b7a608cedd1f721eec3c787c10dc219dc98b8ac717da2fd427b90b91d850e86504874301ee208c76e8fb90f761f0c3c387c10ea21d542c48c110f9a0e46251924b07f60cec2808503077a0e841c84c119f721eec3c78c830aea0cec52341c790461d0c0e389951316264c2ee898c838f208c3a181c7163e2bcc57185dd162d27160e289c497db0954a5d492fa0860cfc6418574904724bc4ce86a30576208c4bd4a3f9f721eec4bd8995131a262c608923a925f1d0c49786a3163e3abc51f4b37867e0cec5f649c58f1e27142ba492f81ee071c351892f0576208e7ac90950902208a497c92f0e861a8c4fe81c5147f0aec730492f8e861a8c4978b37117e0aec84a882385b2208a497cfb90e86284c3e08751125e13bc33b8a3f09022fd419d839721720ff47454a3f8e861a8c15d8b37117e357a0e3c7431f721eec3c781c71dfe45544e2c9c525ea2b4a4e2d3172635071e7dc87bb1426282c0e38a3f093a45c20e3c1c7140d03de3a186a301ee365c4ff85f720762712702c4a32495365e3518b9b8576358a07bc74301ee381494e87431736442c79090d11b2e2d6a868d0d11df9365e64181c51b2d4c2615d83129d530aec6064b9b9c0a1a8c15d8b9a9c0b4b7c3a186a3057638147cf87db13961d0c75483dd07ed3816351874325be0aec702530783e6092c18952f9849e0c5a979c5b105ae0972974d461233d4b8602a805909c1381607289cb1cc23814754883b0b6207141fb52df8e860d4a8e5c6750ab63e541a492db239609aa89fc675227e104c85d91d304d54b6e89f841313654b5607e9480a5930b3455552c7a2a64bc495dc60b27894ad6a2c8587135e4aa27c3c09f1f0d3fce3358ff31bd54aae174917d0a920c5a954c351069241620ebc4f70012037c0eb52a189ee0c3c0a6815101ba3c02202c405004219bc1b7847e817302e445982a69483146c8be41e983d2290260cc2e90fc2330c3668c191d394a66174869b064d4a462008db097b3147482b84ed18ba2f645c28203045149fe2fc9348a4fb4a5c96a4ea59d4a2bba93bca09059e2a52936ca0f059e2a6a92bcae915b22b1c19c9386a49b2dec508479b8f821b843dd87550f3548f63038bc8a45b1284915c8c305a22282914c93305a229da913c923242f0b444c2520ba41209441fe8c74a41308a40dc8038a407185c9e751e389462a12497d1e3125d47ee1fe9297158d47e69d5826ca3eb19d42fc90c2a3df2bbc7b38b08a3db22e416b88a0a3cf2b642518abea3c70b5c50451df85e2202a8ecc3a9196613ac47f83f5013a52428e5c2051862403431283b08f371e6c88891bf8732182c4054a6d8dca29b28dbc49d1f8d46ce250859091df17dc47751af91e64362510c6e5144134ee69581f91a7503ee34d80faa34b3fe404c51598cfe45628c7c5630c464caa164d18909aa0b22178d4591d3903ee17880fb05612fe65fc8098a31b022493b4fd78d360ac47eb86d493ab42dc8d585f0922f245c6b549819d3a1b5a02ec92b13aa01744c0518b9a6a07dc6a540ef8ac603ba8c0d3c113ed085e12a8216a2f748549544e9d8c5618a40504279805e09e2131c60304c525be17593ae90c7218c253896e85171a0413e828a91cb1a5c2fe862311ca52da4f9c6970bfa188ca5b91890da60fb4176852891cb239435e416782e6041c0b390768f6310343d849e38bf23a724ddc9bb13e627a424189e2a2f30954882412585da04928bbcc05062d45b60ef80f329cd455e9649468a28f47e488a50818c4651048c492e1040642026a4cd491a9944ce20c920287af467c1eb4e2581e63892895ceb9013144a61f786d0a23b17cc2f6862b22290aae34d82ab11661b52797cdaf064640326f0c099097a0dd41bf4da99b52378465741f583ea51fc79750818a2e0bca7a3c1690da91b661048f470136027c31594d30db123b62f785f10ad20ec2094c12902de23b2090c52102410eae1d590258c5217b247cc10b19d5239e47c88e6884f1f1c2134f638d924f6c2f64bf1896e3d8a4b8cb910bdd256e84080571fe22fc401048e5899e1b42359c3f511fd09ee287827b281e48aa16dc5fb1e0506ee16d81bb0d6505f60be88e5030a25c2472c8e502fa256a7fbc56321e61fec2d54e71a16e3fdc2f649f189e217ec4f84d19882e04aa683c09f03e931c627c87ca830306044574bc79a32337a5bec4f50f952cee88c8648965f2cbc17182df16f92cbe59782dd167521ae8d3886a974316342c58e7096eb15a46838c6685b72e845e382db16e9313e045808d0c6130b66278c7097b7515c1144bc58bf6409412485ec923330b45ed417d82fe05f45e2418192320604472511b8bee49342f648df8916237a7e4c6990c524c2a631cfc918c5116e341845a9bbb37745f44c67874e409226fd36b09bd31761d68518989f313c63384ff18b931c66278c709d630fb43684c2789fe309a6c3d29d0d4d0e3e1c78388981b43646064be39fee0e1a5e9cbd317c516962558c1306421692607d0192235303625e8c411d790e3e6078358871b13046c34389871230341c6838f1ae12e565ca8eb0a237158c20250fb88d216ba05ecd8d1aee364c68080bd1b0d22b60ef88ac972b) (ReplayFast.packedGroup 6 0xf040e74a779f7e3eac6f081c305a229dc601833b169e1e4c3e086a70d561a048f14a779bc2070c53b86a70f761e3c2ba833f1e4129de3408a769e433c8467b4fab9f8a25347d585c9287625227d5c9330d0237840e18fab0d4d3f167df85d112453efe6f081c31f723eae3dd878f0aea0cec3e64f219046073a3dfc6170f7d3c2633f8fbe9bcf1b3434d8e9d0da2468c28a8de69dff158c4d94e6f83ee44126f0c02b113537162fb809b048e25c2633c4fd23112f9e19d8be6948737145214b89888a3694a4c8442966f15b459b4b7d869639ba156c01d05590c9e2fc832681f70a0407d43ab8ad20eaa447c67716f921d62b48c66909313a4a4e46db84821b6a1add2e127a90c9e04f94a885931a148de40f789d221d4857402b8056223ca1380f6815312dc05440f78056223c3f08eff0486330c3a182c901ee1a8c19385fd06b62e240c6896100ae08b21adc5fd2076099c3f0824322fa1ed43a08c19096e038c6c843278056223c6618eff10921f84351874304860ba416480f722fa1a6c139912f1392064c05983271e1247c46f092a106b537860a8814929921ae49c583e7019a0ac21add1e506b63782784c02b111e0ba43a182c91482530c35184bb24f2364277fc02b0e860b2407b888f05d249a43f08317031a20ac74e4eaf829a0544061937a9d57199c9a94c9d85760c9a497c4b71939223e01587430592365a424d43b00550b263518041287627fc8c086970c46158c0dc86d3059217bc35b943083b317dc32440f7805603dc0ec87e11092182c4478d83125e1aac253922a925f1f04982847c911f45f427e8b1312923dfc46b4849909200ac0ec8b5f1cb2223c33f942e911f50bc23e8fbf104633da424c02b03b22d7c3a1917d09fa21244a288d31efe306458741d9a44e00ac5af80f703b2223c4978c3121e23aac947918f15113aae2fe86a70f761f043aa847d0dc2360c6de94bb04a208a4117805b077e50dc508488f8bfa3aac33c888f15113aae35387c10dc211f46c18dbd222252ec30582510da608a434b8a109d171264a7541d983b2489a5ecc51323112716168893283b300ac0ec8bd916be208c497902913892f660158b5f03b21efc41189c5a51e1a9c3dd876519ee50bc65d847c925f0bb4311862910564fa45c2803890730b4449140f78056185c8398b5e805720e40158743163e2b8c4ce85d101ee17f481d8af3067e236c250907e907300ac1d0c94d05a22a9a015c3a101ee1d0c351802b0b6e174486c83c1a0e618544cb402b9d5603dc1d0892f07822f5456c88390bfa04bc7dc87bb0ef20bfc5698a9500562b545ec8ad7226e1404160899e878303dc2fe8eab138a0e84497903b07812846896803887833ee43e086e10cf628441e0825129763a2a1e0cfb90f761e3c3e086e114223bfc2fe87650eaa19ec114822f00b60f041cc8eaf0c1644447454eaf9d5e416c89643c1877e0f0419f8ae89dff156492f8f2307fe2ba2757ca111d5e17741df943715d93abe5748b111976158c9958af69d5703dc1d0892f19264cba4e2c0f7074224bc4e28e3504d2180c0978fb90f723bec17f91031d562b4c56c802b15aa2f646088ad69d5703dc1d0892f220627147dc87c30f0e1f043a887bb0eaa1e3c33d8e8b0bba0e445604e8b95d246cc4684d5f85760c624e2c2691f5a0b6498e899e925f24bc4e2847d0bfa3ee43e086e10f761d546de8d8307fe4444a5d925f0c160944117805b077e0e6482d8d05954228fe1688946938b271449791bb04d217f47dc87b91df6360c51f8941182348647ab4a3f85a22a6c2808f7f1185271649789c494232c4c2ee8aee938b11f467b85dd1b0524be411847d0cf633dc916859088fb24ec1688a94874303dc3a183a10d46265486c85c520e6185458c43a181ee1d0c7dc87bb0f821d5437083a115b611f433b81d909ee208c58785fd21722c6ca5d83ff2222094492f860b045e2c6482d805b07320efa411c677104511f63a18adb1f721f043a88aeb08fa2c3c7908ac911770ce4755447d83b21d0c56d8aeb1f721f0437087bb0eca1d5423e8b1b0bfa4cbc32f8ac906724b1a23ec1970e862b6c575899504d241dc8ee83531592371414a829311a60ce468288f9085d0e863a18adb07423ee43e086e101ee1d0c4ca8b0f03b211f458d94bb04a217f4904447d950e3ee43dc8efb0d4609a49ac930905b23ea44cf939b1f5613f4582847d15f10e863a183a115b5208e2fe90c2874303dc3a1867b03b20e842fe8b1b132a482c56443a1832e1a8c9ba41d98e86330207bcef7104619dc07b80411f721f0439483a111762d7c27b81d91316071485c930d15bd07667228b5f09ee19dc0208fb90f761e3c33d81c50fba4c5c7848557217201045658acd0d3e095494f81d91f8922ee0208fb90f861e1c3e087510f761d543c78a09117628445038391a98a0e4245dca090cee01047dc87c10ea213bc45c8a0709520cec1cb90b907fa285a411c0f707421d0c0208fb90f761e3c33d8823117627144c5892f131927160208fb90f760b3c3c79155152e0cfc93b48bb904601047dc87bb138a28fa411c0410cf6282450588bb0b210e863a18edc838f18348a940f78e8603dc0e386a30ac646ba0e3c82301ee16243a18edd038e26747dc87bb0f821f0c3aa87510f0e262c4c983911311071e3a18edd038e)) (q (ReplayFast.packedGroup 6 0x7ec6a74e3b9b22043467a4e3383721f6c11349d38012274a5ebd19f07612f3e05a8276979b1f9c2234b478efa111a120c2411ec126fe8c58e5c92bb41149f48f6090cb21945a389bf12ba2f345eb916d179d37560ef80f31ba9295e87191190da1294e52983fb07fa2992529ca5314ad02e634d82e9017245f26f2c34b1c6536b61fa8f429b53010417b4d9d8cfe4812296c3f10aa1106e20d938908fe0fb429641339b5236741be81331c7604cc6d68de4a13f4db48cb8f609b37366c18a4439a1fe00840e58438a1231a8452292d5004141de3358f950ef941c627585e29ecf3d9c8584e079882528c25e80e51c0d3da60b281a29ecf3da47b350678ce6216a7b8c3a91f7535267b88d4881a70a040694f3986ca3ce282ec5bf038d40b634f93e292e344544b84f559eaa3d9a808c68321913f362098677248249627e2c55d19653ea62808f489f37140c7a44f4fa2464c842bf4f498a7a431c8b44f11a58240821f5c3eb0fed1bd630686f49d7b06c40b64ea98afe160401b8be883df07bc16389b8868f0d1c1a78a449363292c1ea492b92560b444d84ea78bee2e443244e9590c2168419a83990ecd01be03780b684a709641298a169cef26440e28a0e9b8b4c0445c4ca79b924592155c01b04fe0aaa64fcdc91f9d14a6661852922f9326e2b194dd1e2a113a1d2c5fb011a0e949e5434589623dd2199c56306de0e9c1a2833299330cf4569475386761d4ca624c97a0060d5c2234c8f86a63fe2639c94b154930e650c82cf1549125e24b868306ca140c63d4c218ac62dd492e48738ad221ca60fc3fb21212f9e2b68c21067e2f9a48cc91918e630e460f46b38bf6424c1d486b2989740b4253929497cb0ba4a614bc587522f12515cbcb1e4e23ba115c20506b5034e20e80d280a7015c029822a936f18246d192b91ced26d603881d685cf0644173422d80aa015c029913b045925f619e833b1769198e331932c925f19bc5f4488980ae52aa123c889048e09ec2b6892f00ee17ec9a38073229124be22b885a91e7158c4794247848e24ba039c4f900e63e6a497ca43125d02960529010925f09ec041892f136e15b44478ca6925f2f9404186a30ada0af4497897d0d460af425587cd1d723b9c79383452642496c515492f8d46020c15e892f12fb47dc75e492f8d46020c15e8be50ada1f348fb84b9215a1aac3dd876504e23a4c2b681cf1896398449785b7136a25f2625c5cf0d561eec3b28c8e8d671acc2f64c0d874e00825f2c0830bf609ec351856d057240ec60649b780ee17ec27c8e9502c24d1c86d814d0406081406182771bda46741ec492f84e226dc4c893df161122260418eda86b713b48c8835a8747147c1d1479f8f3e0c5240dc67718e114ee1b983f10fd9091e33b8c7104f5050e3be9502808f0f440a18046843f2ec489440838106223c10f408384f6087c351856d1112091c04186091e9213e489c84d9031a064c5f28c4b16f1136627c86091e923c4403b90db029a030c26c937b19661b3c8494083848e222413d821f09f215b4041818d0326451429d8ba5077222a47e2453b8ada087c44486011f8914e61f883f30dad020e3518d5f0ada073c1238c0b111209ec10f84f90d460c2429c86bd192e3264641853b00da3d3c7be808301861cfa29dc4f90d7a0c24175881b04e64ae464d853b125d14e660583091112087c351856d0c02303226ccba50daa05c478084d907a90e3e25e838e848f09ec10f84f9048e14e464f830d22c24d1c42d8fa90366485482e4c9f848e2224351856d17cb0aec68f8c0c9727410c5f2453984f6087c12386a311123aa403b84f9029a09a483b8fa922c10bf603292ee848f1a8c4448ea904f6087c2fd8f4920121a8c5c982fd048e4c241328539176229342f6453984f6087c35185fb1e920bf41238e3885fb09ec10f85fb1e9240245c9856d1112073c27c90b91d4e371417e818d1f9a327c64b8c99190614e464d4ea7843e09ec2fd8f4920122e4c3519309181606345c893950f51302e3518e38911309ec10f84f9032e302c444827b0d461fb428785150a2e47c4036881b1d99222603b814d0fda05c4444819709f201dc0a6860909b23c7260dc2bb1941091e0bb82fd048e093c8794c0b84f61a8c15d8c0a843f09ec2b68e7317aa3a9c2b68e73005609ec351821f2076088460d5043803e427a754c56d1d513a9e753856d1f8b1a8c754421f8d4609ec015856d1ce6065c27982bb0086087c7cf4a759ffa4ffc53a4ec78f861e1c3e086e10f761d548388f929d4f15b480b8e73839e00aa625c5fb1d3a4e524e8c3a913a1305676385931ce5250603a835884f7226c13d85cf0f6315b43e6427b928209ea1e0c60909d60ea48e786610cbe13748338cb302e2312c5c8427b878209ec2b68d8319ee126483f833d01310f067e283a084f70f044258fc507423a9c13d922919ee1a0435387bb285e10249158c1501e624d43d8828b05b20e72753cfc91d4d250644783c08f6324d44998941128e24fc13e87b0a0833d5c95d91629f8b0f042fd90410ada1f347dc87bb19ee290c8b84fbf92922c245778b1309323c86a5c8f21226d3eae32f8a769e4304c48584c8f961216dc5774bc3882629de65990930ba3182c5e143c18ada0f022dbc33d236d0f0623e8c8f14ee17444c38a770ba216dc6f086a321b2) (q (ReplayFast.packedGroup 6 0x2c8490687bb0ef21d9424c94791d4a0cd41698953142d0b0e58d8e0523ee129c5778499163617743558adf0f761d942b18ff1066a3a9420c82c317853fc62538aef09322c6c35587bb0ef21d9435185dd15be0e9c4a9c95310ff11bc03b887f161138162538aef1636381419e8acc9e57102c0f44e05894e2bbc24c8b1b0106010483f4bc394ee2ca2253c4a71b79206e2fc903a894f129c58d84f70cee33cc76244a79e56020c0208bc31626206c56f88d7094e1aac3dd87c10f861e3c3aa87510f0e2b34702839109fa45f45944f2b90362b7c5e18b131572235c25391f70d561f0c3c38f2b15992f0e27786771d864ccc50b481b903636f23e7c4130f9e2f0c8418ff0a1e7352c6de50f18a0e103493191bf09892566355895900822a2a871cea311ad050601680c302820382868c1df1a653a8e3008ea2a0db13c4927502b85ba230a321c55b0afe1c54207461d918e187446583d311a6190c81588cc8c8722c446385d30d1e11348368dc50c46509c07743d391621a3c1e9855b2842471c305935511ae233432186050abe434492e4643918e176446588c9204a4af41fe86070ed222e43708642a0574d54463861d91a2187446991c7118648ac1678d4b205622e230ec8cb0d1e41a446b861d20e6436e45c82cf118506ce268871b0c2a41cc0d950c1a436234a827c25911613b8693a8ee088df102c23745978cfa413c2cb41d5802e015c003805903aa17f42f9502b8c0e40966628bc9081e00dc7ff4f338bfa4092749c25704aa261a1d3c3a721b2073c15f8e60874f4a0c1d38e9304b24a1a749d0d904e20afc7494f0f931e07145064eeb89e213cc6f048a9831e143ca7e824f0da90e8e27c8d4b0bf61c4c81d91b91e1e2e949cb83a3024222a47758193032e02845c3896f0a3627fc05448a99e1e048427c83a3272e1ea47be88a89dd717ec27c88611e1e0e8c3898c9509f24e5c5d28f7d1dc309cc5bc902a9dbf07cc34b91a09aa726cc8d04d2f807251ec6a98d9503fa34ba74bc31921820c52740ce971e65164e73f8eeb0b263b7a40ece810b1e3b82297c52f0a4d0326064881c972736d45c950d18ac24aca863c5fd001a007400f8275288217b44ad80ef03723c548fe50c387520c9a2d0c3a90b4142c632f8cb28f9f048c21093ec845717f411787cf00e208aa442cf450aba2d0c1028885069e107a5f5c6050d2a19cc662855b069e0d1c3388beb0ac247fa826c69524494026348869d09713f7e2e389989f33258c3fc94d29ed313e4a2d4d2982fe34a2030c06127351dde49c877715812f8e5f1838888a31144750468989261a223dbc5030f6e48ba7a1c28501e63d0a7b3c377003a04146784f439b020ddc00e810519e93cb658985b5161d120e244848311a10d6621983589d4f19f495b920c9cbb002ca0a4d619a2e343c1c28d109ab712fc29343f587ea154263fc99b18fe28625bfd3cf10163c54a1a464187fe2dfc3204d4b8cea494a69dc4f7035d34a624d8f66849b156c348925d0fd2027c12683732309349615992989a27070c0154cf985c63eca673c5d722f103be2fe9441037203ba64dcf2d230931962498d2898b350243669423014130f6283893e96db003c5af49718762027c046809d12e116ce02c85ff23aa16cc1d8808d013a3a9a53ad38f155127b60e581c9004126fe15a8695057d25ae16b88b88b6716cc2ff867523721fee80b8b5e8b6717fc33a91b91135168e0da8c3c889f352c6c081fb1a690f963388f29019e2e3a118d2030c2e17fc9c2855d1fbe17fc33a8585281a42e20fbc0b1241d078e126829b0b460a3c6f441e1846207dc0f04025835200940fb81e2874f3b3c55a432f839e00ac76d41d7868637aa0dfc1bf0d3e18545e585f70cee0e9c0eb832f075e440c64d41d7874e1a7c2b19009179613dc33b86a303ae474c3388eff0502037c6d28449171e00ac881869f0cee185438d85f70ff628ac227940708d64c9a0ebc69f0ac6402430a84130822075c51543a78ac6402430a8bcb0e3617dc65983a703ae1fec4b5867721063bfa0ebc563186226d46f941bf8106158c30a8bcb0e3619dc2b686a30372091c2d982b703ae10fc4df81bf169631541f249bf81be03742fb86150e3606e44b5856320122f2c010832923fa40fc5d941d78bee185438d81b912d615b41238bcb09ee11249ff8ffd14ea292c0eb8bcb0c2a19dc2b1871b037217dc4b584f708924ffc7fe914d0d3a1a8c81f924892d7199c20880ee8b6713dc9228f150b66199c6d284431ffa25aa445cd5b1ac2130467c464998ca2db40ef89ec8c3726fc4458c58841346ac32441b38366082488b861b0c9717dc3254ce18bf6476264bc3990991318e2e5833b22a645742ba4327a01a0c9c88a4c0198020dca0f4c7bb0f721de477d904080f30f447f4814b00f105b689681e902d90b1e1638f28937f222c6314451937e325c0fb918b08a2339264bcd2508a2338a627c16902d636e2318d1a7189e41343184277813609da088d377192e344c0888ce0992f52b466649db8912123c4ed49bf937e11446734277811209da4d0c22104e11cc639889a08a5b14b49d94c17820a4b8c004801d192d22b604f8f98914722b44514bdd9a76364a59bc099182e2cdc5ee4e3b82a23da40a741a38346026c5e74d4f812e38ec6a7810d19ce07ec6724d4f9a72) (ReplayFast.packedGroup 6 0x236c09c8345035e11644698e69034a232c96890d50aba1d0c2af81b31cd2234433a87e3092e072480b8ca90569125e81083351f763dc41cc8767119d11662cc849708b116660d28497855641b446c442da38e13421a2c1391196236c46481af068a234c34588d5085a233446384839fce475ca6243458ce639a40d287432042000434990d506aa4b4481883210a6e0a442d141af835e48aa09cc345027223221a2d22b21da06be46c800f0556234a09cc8c711b60ecc09c88d11cd213bc469868b0556235446c86830ab253142dc81af0f1a2334268877f06ca0d142cc82c99182077c45841398766231c46d83fb0272234c3428483001e4f9446688c305920b74171849711891a160d9928a8907231c1d9813911a60fec24188d927ca23343db860b0b66202a241c8c70cf63ec4450896b249614042414497a38e2302241d1bb119d116646881b3118e116427584f509f2233c46588a10a020cf4887811b11851166155946d11b106ce4638481036644c446c41b38556128c4698e6911a106960d288cb119a120c46888c7096a11643e1849711b20aac7bd88d311aa06cc3a1449788b21f5c917860b1fea235424b833d2181069646588cd09061a1435f93f511a2235c0d288d3118e100439b8f4911b20f4c46a41a591ae1afc9fa88cb11a24014463413991920fec19d82ab11b215b434588d5298a16e43ca87530eba1e1c46683c31a7606bc45084e902720694467468b91a60aac46c84d1238e23ca216c8d3118e232c19f94c50f2a1d743b58787085a2344975888112a6492c7e38399114213f48e288ce885b234c15588d9118e53143c68733095e22c47d388c51eea230467c88c287a71a443458db7085a236c1e988c505aa0b4c45083cb117110b63488db7085a243c273945b21b51a2e46688d10d16232494588c707f61d8ca6d88da8ec71edc3058c9a8d17156c4f2868b096a3fd2345c55b0abe18145e489e5119a1f8c1268beb29b6233c46d8507085b156c46388cd119619cc3f1842d0d162324302855f17923fc44d9824c8d17121434292bd06721d8c63d8efb06be49c4360442d802217e484e439b8556236434584d08557436c26885fd0fc6020c02082ab11ae4a1446d8fb90f760e6c46791bb0782232c464922b067e48ec8dc8c4908590e6e04180410556235c94288db1f721ee477d82690736182c17b8f5724560b647d688d087370aac83988d68557020c02082ab11b6509c3f088d50c1622c433e8f911cde3a9a155c39b0556172486d8fb90bfa1eec3e087c30f1e1d543a88787118648ac3cc88cf0b4223241c888c68f333ee43dc8efb0f761de42808f5722d2267c30588d5058252d482d439b81061342155c8d10556233c1cd88db17ca13421cdc8d109a2436c2fe82ab119e139c2e4839b0d7a3c147d542ab8b921e6415587bb241a1a9c7dc88d50cfe236c5ec88cc8f3313441cdc8c90b9215b41cd802b11b6070c0e7867b221a208c19f88ca85571d942fd88c305a2228481d88cb0b6e231a05cc0b90556465a345c8c70ada19cc34588d50c3a22c42e9839b119213d478c83e116bd1a2e2b685b90d1615b42dc87990d1e1eb44689069287a232a3d6c4f127b11e66871868b91920e6e34588d30f320e6c4654799a1b62f54915439b884a0e6c30e88d48deb0b3c45c468b91a60ecc46c808300561f840e1860b250a235c63188c68737156419f8f230f1a230c3f1839b25320acc06d88d88737156446086f50d1609f43cc840908162334467839b24551bd6460858911b2020c46987430ebe2f0c458445b8ce616fc1fe8683038e1bd422d87a50f5a13f43c787550f0e53144698607205623146ce8e89121e12bca25922a9b3b181c4688501119e26f440688a111964bac4a94a43a456231c3efca430f821b843ef4a438baa367493588cd1486312c3f58fb911b51f7e46483fd0baa191482788c50baa04bc3ef82ff24fe312c4688ec724d5346e46384810922290c68d88cc8e7b3da445c8f8d04aa1cf4463840124fe23427c6c5d5118d08a60dc8f8d045105ce44a8173062d43ce8be889aa15b0a4408250978eee4bec1b288cca107343c83ec10b19d941d601994189fe34cd42c04cb783f232da734c67505b639a23a3cf891fa21d1a734c35d1cd215742ff8fbf8afe40fca384e698e8617fc2ae85f304323eea5efcbdf212d255673489549e8b19d49214f41a48e2c7a6e2cdc511a53aee63f8e609d4b06640c8896f28120282702c9e5069651947f94cbf8716335a4acc0d714fd21fe981926706a50b0e16185f90cea21fc9968dbc90ff0b0c87984a71e8221fc5778adf12b21eec3b28ea506722b325e1c2bb21a1254e19c83fb20fa3aea43fc87f09da36f243fd4e3058514d627e835a85872c6c1618afd094e2bbc24385350f761d947f38acc85872c6c1618b13197e2b342538aef093a0cf435587bb0eca48ec75290ad15bd1ace16e8aa285870b0c3598b1b094e2bbc99485dd15be091c590920d0f861e1c3dd87790eca126455182cf142e21fc5948a4111ae2c248f7846f14cd21fe2538aef093221fc19a90751d4a168449846b396362c8490687c30f0e1eec3bc8765094e2bbc99485dd15be126455c895316520b4c50b887f066a3a9420c86b30cbe473a43fc4a715de1264299887f1e8a3efa4a9cab9094e2bbc99485dd15be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a2192c32506b11b8e3af8e328dbb0ce460f46c38ac621ca1d2c4f107490f0671a83c08d17172431e468581621b8a32bc0cb2159159e2b38cac800b5194002465385862c9a312c6251479101634e84048c2317f48ec45998696472a2a6c4a511750dc63328f62866752fc8cd42f38cee4b6a15cc4af1da90936126855f1f12181c9c89024854f17fc3088f8b05720d2481242a380823ee213ac2b31f0908866378b72838f4114699416da49a2acc08d90171625046e559924d108a17f40b68b110ac6088433986910236349431194b711ca507c86382f327b5046e58b81c7150a1a1c0b68b1104421a44339856302361f5492685fd153a0b8c361860b05c217b486380ef037247f41b88d8307c221720e3cab3249a05b458882210ce6046c3b485fd1eea12046c183e10ca505b60b68b0f04ea2acc58a81c7010509d60b686331e5a162408d87d504ea2a144c981df05462c5c32b8a9c8547257469e4275a38e2aca0b6c58902361f54385924d0bfa18cc55988450aba09d458a82a305663dd46928481162e05b4306912505b20c54153817b01d604540d742a384ea2c54926858913c6264c54281df035e046c3b482a320e20f84a1e8b0312862ba49758d9e85472b648fd8d3684eb046c3e0867d0fdd046e559872902362c540e38a8501062c3c1108b110b7a2a743a181c31326077ca5981ff0f7209443998fb305b24c22110cb15038e2a144c985d717021ee477d8ab301062c3c33a924d04422c5c34b862311ca2dfc6a58d8284432a745598083161e49345428e3f1eda182c27e8c311b06352c5a9874316fe072c1ad41c7962a18cc559924d153a071c5889427162e0a8c587822105a209d44a141c780822acc92685890cfa0ccc2cc8b0e82370bcc56c854d161e264c56391fb0bb22b1c926855d0dc21d6c2fe92c7066a0ce46628ae9153a2c44406903b038e2c0c4a18b1702361a3c0948cfe8a9b2b6492685fd0a9a2b1c32ac6e10eb61e4c6ed833b0aae4b1a329d03b2372495a237c7650ef211ba327c69f179618542b1867308563fd48b386b10c870a3c5a54611a55e157c12642cb8d2217e41658642883f1a44310858285472a746a08743039607240208b171f721ee477d8675108a0a8c1ad841f09fa3bfc665860b26cd0a8e0208b171f721ee477d87bb0ef22a744228b030546332c4cf860b0582325c40542a38e86072c0e4869f0ab6181c33a84fd1d1e26bc607840513da0a8c3c84599953a1a9c3e086e116262c442cc8b1724be0b444a18f691c9516663f0860b22fa0ba433a8a9d0cfa01049b9860719e64a14589910504a2360c18b92690f9205ac3fc8e5686672c4454e8d411f221a8c2cc8335044221842b68c8284eb49340208fb90f723bec3dd87790eca1a8c42285630c9e2c0c30889b506662bdc931860b04ea30c46f943338cee10441998efe8c232ba4453846e84432c540208221162e3ee43dd878f0ca5088656c856d0082211417487e122fa360c01581af0386073c7c88b110caa08dc11086108cab49a418b816b0c5d194e56c8b15158e0cec6898b4e8c9f2c540208fb90f7618745748d830b422b64453923a8c3b17f44064611a0762ba22ccc0db162915362e689928a1f0ad48a744978aba17e49b486dd12e1116e2ae85f9001a0d447ca8daf0b0e445488e8459813e0ec221cc6990cee1dcc216d4610e910fbe5d892d31b590e6e3558369224e244a1a2cbc7052a35aa19fc55f0871001627a800485e70f846c142b9849a2f22127c4f528b503367298e6127d20334327419b8fb64c1a0b4c60d0b7a4982058c50f231202c49ce4125824a25dc4b941258b7216fc4ba40b1849e05a45de869b1a4202c445483ef067e195482584b88163093c0b48bbd0a1e1b3409284e70336524405a80b10c2e17a42ef8fe10d7a19d41d3424f82d21a6c5de850f0d9a3484273862911521c14a484169824a15340b490290a1e1b5433384e709ba4fc46dc8345024a0ae4895416982d204941cd824f05e50e6e1a2812529fa199c332861121c20b842878125243a0e9a1a2c1250a1e139c1a284e109ba05943338f9c868b143c1a286d7024a53f4333861121c24f3a1a2c67509ce41e2092c125273a065c5af41258a1e139c1a28653024a13741d684e70a1e3484999865d0daa2d449ce41258cce108409286d4868b139c308866126650cfe28f83ef1fb5053686f814c859349447a641b39e2e0c2c6dc41af8366234c0d781a5834a234c0d9c39b0271069626881a511ae405c86d41a5827218cc52188d90d1e06946db93e50592231c47388cd217a434c46a41a58366290c46c88c9067e23540d288b111a217041ff834487a7427c2fc8560868b232c4648139118e0ce476b8e7f254e427a19fca4311b204e430e84d08367290c46c813929b606ca164d3e507a506ce52188d911aa10b416441a58272217c25884af1196231c79c88cc8273069409c903b2455069646185fd0de904e60d988d311960694464833f0272235c463835307fa172c76b41b3834a232409c88d7118e06cc46d84d1068a235422d90da868b06940d991c70bf240920d9c8d9118e069409c88d70fbe48aa0d2c1a5119606bc46988c703661eb446841b38272235c46d916b200a182c27e85012586233a0d7d22b1ed2436a0d2c8d90556234c09c88d71a3622c439e922a8273) (ReplayFast.packedGroup 6 0x111435d90b288a3031c3398dc9088241ec8cc411381e20304467844d0d6a3dd4086873d1206231c089848b122a0d940ef8e7a889f3fd43ed425d84ba03c435a8f750ce61abc932869121ae45dc0f9425d807203020b9cc831b8a05fc12e411181e20444274817282231f9c35a8111119e11347ba93e701e2031c06084431b4a1114070844f09c602541f6906b08f22e2438a84511fea278a23cc09509c619cc18486bd2172177c4e48f6109bd113e07881728223201c6d291f3088903c607884ef0e2617e407884ef018e3d643f38b8881e33d64467844d1eea03c444a93e70aa503c67fa80c7119e11347ba80f11e4e0de445c932106ee0234006807b035e0394226886502223d7c46041f781ca07da078c0e5119e03c40fbd2fb035e2b2c088c49319b903c635a80e5018e03044678f7501e2113c1bf88c70eee044418781f708f24a92227c0e5089a4a9c83281f10166113a078c0e5018e233c2268f7501e24a9c0f8881b0bc71ad40608111061e353a078c6b501ca03047ba85e30f42039406088cf1eea1d7c1bf80f11baa2d2424487748f43235408645e386fe231a078c8c125f6077c0798e1b1c2e38546d080f11c31112e6638cb719690ede66881f9199d031e0638011076e1ad40d78f75119e113406384f1116a044418780c10bc621b433983a3203e1e846328a7a876f178c063886d0d6a13c422580e521323dd4467844d116a06bc060867307460edc187901f0f4229ec500849310211e860798f5f1146384a225cf75119e113406384f1116a178c43681af0182065c1db80110747506c7af844b140d031e467844d1eea1e849f381af0ce6031c08887cb0d7613e4275918d1e25031e06384f909ea0392063c7a1018e05ce79286ae818f031c6a589d101c9031e06385e3039e233c2268f750f424f9c0b681af0182372472e81731175031e0b688cf089a3dd43d093e711ae178c0e781af091e030433991b90746031c1e384e320920edc47c941a91af178c0d788cf1eea235c5018a010ede286a46bc5e3039e233c0d7848f01823dd440883b728363d040e280f3278e2a7a408c5e30d6a03047ba830f1ef23a840dc8cb88f431e8427593d88f43178c46781af02da123c3d08d4b039e13e47ba844d1bbe03040d983b7283603cc7af8e2d01323a3a0d9c8cf035e05b4247844d03651e8646786b5035e05b424785e3018211347ba881127d6039472e87a1213222ec1878c0503da3a8245dc48f076e0974a0d817f1c1d204646786b5035e05b4247844d11b204440d9c1b311ad178e35a81af119e1134838876302da123c2f184f909ea22ec40888d98bc236e446bce8f1b1d204607288cf035e05b42478f75022206cc40848bb8bc613e427a80e50ec641c430481af119e11347ba867327ce46347898110916b22549f3854e90db00440e7481b9196231a227c44f012e353c84b4811889a149c6c78cdd19e2240c07988c08eeb1ddc66e473d8182233c22686b51eea3a841878d8f120630b4408811106ca03ac7b38d7c886f039487e885b20d505ce06088cf089a1ad47ba830f180a3cc40f6837308a1044e089849311bd044e463848f1699030646788b1103605cc33988d90182044c21b93328227030446c88bb01aa21b445888cf1eea1cf44c180f3132205b40bf8f4d0eea044a39ec17311b23b4c39e84ef1169030643681730e7a233c2268f7511ae4b8c80180c091f303cc67848d98e7a25ea45dc1730ce613a4999486d8e7a248a0b9c73d124605cc46788b113b61cf43a980e51eea22c4226898302da03cc0bf8dd7112a37da0b9c8b10e7a1d4c07288cf089a3dd445d898d1306248c079886d1bae13f40828107112a2362060c8cf089a3dd4082889502e6030246cc0c10a9e002404484f100f522ee45888cf0912263239ec8b1119e1cf440dc49313111cf639e881b1fea22ec45888cf1eea23644c18997131a03cc226898906723d9c1b28ed11c4e3cd408248d99176262a39ec6b5119e3fd445882ff1312113439e459b820a059c2cd48d791ae33c22cdc0090b35235e46788b101e63dd44c148bb8ce622ea451cacd04aa281a3f7c93918062b041ac8ac4821f34e40878ce4821b0444187810c82e704140b9800928a900fe01f94048dc74ce455044798fde3bd40f881f30dc63fac0058478826b32bc0e788d71bf238046ff81351bf637f407888a291af0974a0d81df1b6506261718188918323044ac893291ab1b8c5af48d38afa073a086c10d1d41233e8988ac30d5e1a4446548cd9e1e2be2465c38726420e22464c2e31525230e3ec90fc9177216c72248b986ee0de400f8d06916b516c5c44799881a1e62454c0d7035d228650682cf15312206653837290e321c45f048738b6a16e4566485d937e36da422c5171e8e4eaa086c7ef23920434a7047ef9d36334a120c24304811f8e01c8bc711611f7e0ef8b548faf4afc4bf47d590f20e2c47c8cd68f9303cc67547b786a60fdc6ab4799891e3d923c8c08d012618a4740478d880245cc8b7477f89e640da3b9c0410d4d1d9e12c94ba883f156c4b791c7049a160c20f89c703d91d8e27885e28ebb156c20f475b85c64a8a3a9c98d01ae248a3a4c8b513111cf64c38995132e0acc2dc83651e86260a385cde523d2405c83a47059d92181c87e873f0b091bd631289cc85730ae48a5435981ae)) (q (ReplayFast.packedGroup 6 0x2a4a0fbc74b0106075427a8041036e3f943e741d583aa082c020924d122612641cd41d58d4606dc041820b05a6240491c8cb1244219ec2e791270d4906de3a58b7b010601040db929b0d5506de3518083008206dc32987e10c161f0437092dd284e07547c8899683ab020c3f0860b0d4606dc32987c10dc2084c8c941b7a50a020a0d9cb1b15f22bac8318ada82fb015c02c8091012637620adc8fb118d03de43c8d1081972f5444d80698cee005407b85fd0d7a223c406811301e2099c065806908b608bc0ad8098819719dc00a842d0f2217f4406888f076252dc1ba8699019636bc0d940cb82fa19dc2fe86bd0226223c40680e10f221a6400a83b1004252dc1ba81b70fd6104433b86e7124a032c21c41b7901606ce04c8c071ff105f633b85fd0d7a044c07b8699002a3272089c007022503de2568f1701ee005415a416798da077c5b8415b806e0aec77341339da600aa095cfd5045d038600f80e08227005ca2c802c81c317f42b580e081ff015c08f40fd8bfa074c0db80e1840a047a03dd23f03a500b635d81d3203900560168015050217f403d903b01c102f602c8c0c805b01ec2fe8035005a02f427a83d8817b01ec06f8033017a12b4089889a817b01ec01980df026501ee2fe880d00f62f5420885a9017a00dc6f093e518e502f605e85fd002a19b4208807b0b523c542f683f31ca22f5400686a1214212b41ba902f111a31cc6c18dbd008210046c640bd802a01ec5ea866d1f2a10442d4800d1ca217f40b3861d023e03f410c821d006e02f49ed815b0a6e373c4c4829105f502f63368281025617b43058ff901322b3c02080bd09fa091429b829101fe067c38c415ba7b614dc1488c54823f17bca5885f281fb01ec20885a9002a2f546f0816718e501ee2fe903b002a09fc14085fd01fa4074010807b0642059c7e78e511bc2056c0cf8acf023e35820b3c6a1082212b423d8f8482b7005413f82810bfa03f480e80211f9e09d4099cde118e501ee00a827f050217f407e901d00423f3c95a8e510cda1a842088677214a2d1c6f584ad1bc22f6c03d813302b603fc23f840506520db49b888fe81ff03fc15082911b35056e0cf82bf023e3422099d17d2312056a03dcde1159e2f6c140812b04fe4074010866d08c6119c9c485e91bc21a8403d87e10da650b40ad407b883639040b58b9500f604cc45740fd802a19b407e945903a903f600a866d0bfa03f42bf8166817b02f4567416784fe074a07ec01504fe0a0495481d2817b3e045684015817a12b400a887d0aba43d415f89cb1ac502f600a81670822314444d401582ce21f42ae856b002a4284880801521ea0ab40be401584ea059c43e85690aba15ac87a85fd0d42104433b80bd002a002407e87d90aca272c84882b106120c2c3f140bd890209d40b3887d0ad215742b5855721ea17f4208817d0386074c4e58037248200bc6f5812b017a08644ea8ff903ed02f62ae89cb090215ac2ab85fd1a06179c2f5912d0c9606cc1b58097017a07de564857318e502f67fc8463017906ce31b899882fb09d40b38e5121ea21f42fe86a1082219dc80e95030b5215742fe89cb005605f4117807118e505f60158269123236320b3c5fd0cee47340b3415b833e056a0b3c17d0d4221f40b3855d0bfa104433b8b93203a540c06f889a830305b42688e3d02fe24da0bec27502ce1a8443e855d0bfa104433b8b93203a540c01a948b071200ac567416790fa03f43618677087a4cca0adc2bf225a272c1ee815a823f05f40c041118cea0d1c2bd8be8821f043c08f8110826b146c72393be823f4ae4a4d811f0fa50446087882b255a526c2ae92e529f2086424b410f9056368c95c89b706ba1ea476d410d9a96226a078c7910d322e1c740862b0e81031e0c6831681033fd404040c18362533a040c08101ee03c406380c1119e043422688fd06a60e245648acd0b9a3b645e98b370f122f9a086c6af0cca03dc06388cf089a3dd446588c7021a1d7c08786070afe3cd439f81050bc5043635a88cf089a031c46588c701ee03047ba8ee91e6a4a9c39f810503e20432087c0f7119e11347ba875f20d6041487e85e2810303dc06380810bfe1abc85986651fe247849538474819b04140b3906a810303dc063835301ee031c06088cf089a3dd406690e727d6041444a859b02ce0e2400d8009003a07dc040877703e20ddc09a40cd835e03044678f750ce61abc1c490170cce2b2453d8acb039e0e8c2dd81df019903de07b81b3119e1134357869111963dd435a88cf089a030406380f702221abc348874309ee377c7fe88c703e200e41878201021e2b2c0ef8a7a822303dc27b81110fce09742214111822203dc0d9c7e72359044682180c7121503de08981b3006e031c80081b324ca044c3578447088a1aec7ba86910ebe217c08880f701e20304467844d1e9e113c83581050bc6240c4638d8f091611542e38914889f1abc34888cf089a199442f80c71eea405c46588c70bc6041c04e811f11fd111e3d5844104bb15f438941b382261abc5e686670cca3cec3d54113835e044c42f811101ee233c2268f7504ba111c97181b284bb233c2268f7527d6044407b885f036703c4467844d1eea05b4747848f1c5a03cc499817f0366393a089cff51eea0974227885f022203dc467844d2642114408992e3182e) (q (ReplayFast.packedGroup 6 0xc5418980b502b601fc0688265046208f436b84e50c3e2fca068c07f02b61a5c34d819b1a660c54189865d20f602c405a82510d1e1a6c33c84eb09d213b40688a8d00561c8c38086a90f821b846de816d0c8229f2068c25109da1a3c34b821701a226644e08c7281a3077c0688b22842f085c0ef869709da1a6c51f86e2842f13b427484eb01621a3c4cc89bb18e61aac3e086e102da52ec4c5407f82b602c434b869b033634cc18a8313016a1a3c32e8217044209b435e880d09d601fc68f89ff04e901fe03f81cf00562c8c63f81df00ba36fa13ac68f17e109b610b815b0d2e1a6c0cd8313062a20ac347865d0d7609b44ff88951c4109b6132946f0dae08f628f8966844302d434b869b10561a3c3338121112a38844ff8b2d17f61ea210bc69b0d1e0884546415b8d2e1a6c0cd8313062a20ac347815b032e064444a826d042e27fc710823d0443020c543421782b61a5c34d8315032e066c34782171646088411ec94f05a22ce2110d0d11255085e0ad8011062620ac18a819104da02d4015821728b6151c4c04217816a19941398f890479056e34b869b033634cc18982510d1e19e410b84fd0dae182c11082751a3e056c15089a3220a2dc2150c2a113de31b42eb9104854343444cc85bd2209056e13a869b0d2e066c10b83151a3e1a6c34b868f1a660884041817b112a0a8426b945b0d36225434786970cca181c2bf8bf1088210ec1a48d3106ee056a150c9ff1c422dac37d8b6284eb085c18984fd0dae090c18a80b50c2e09ca110cb230c92088427f8274842f1a5c34d819b062a1a3c10b82c913521a5c34d868f033634cc164831502f6085c15082a303be2a32164c69b0d2e0c540bd82a129be05b2151c68f0d2e2c8c92686fb160d0a860cd8afb1a66263c0ef8a8084eb2d9c86889e8842f1a6c34b8d1f0542020c1518275042e315a13acd1f02f61a5c33c827513ce314c62d85d712123cf2151c69b054205ec34b82a329be2da44f590d118c10a8e0bd82a10df605b2150cd1f0d1e1a5c591821704eb181c69986970cca15fc150853912aa1b2413a42a18a823fec13acec10b1e3ab210bc68f0d2e27fc10b8ec10a72150210bc68f0d2e27fc76086c912a90146185819e809f1c147c4404b879a44ec0a880c325d90126164882f009e012413a804b01060a8c94288588097012c423404d8b860262025c04f1cd2012413a8051109a5084025804d10f62e0c44b404d84ea0a8c026404b84ea205c151804a80a31a8c33e94b30e921aa2027c39b04ea01240278275105e1a0433d867d109a2094a138858809f209c35385d51311013613a94b311e62132025c2751312202440986812145012641787bb00920a841cd804d009646ec10b404b908e20f413a8083250a17dc0208755240e46e4330865f009609d442c8a77106d012e028804b215101363dd804f0cee1eec3bc804d00a217dc1d19285207e0ca4433886921162a721d1c2750106211a027c779009d0e6e161827485430a843dd43298f7605b43978779009a014442c908b06522102150c2a1042f085c41442a1a40e181c3bc903b137a013e0268051054101263dd8779105e09d402680510092020c027820b0fe2211c903903b137a0a82027c81904ea020c3dd884710061cb4027839183861d0a150c83d20de2102024c049059e20a2024c82f1032481c3dd804904ea01043bc804d00a22f5441e906f10820a8499780b10cc2197c42c8a77106e0db611b81ae854301440268779107a41bc42084ed0eaa09d4025816d077e126441b90ab00ee0ea419a90528093211c4148049042f0b3c40c40498f7609d4020877900920134028821710b245f460c84fd02da06bc2648f7f108226f43fe42178f761ee477d87790eaa09d4024804d00a2012c10b816d077e422c41b88851081085e4148675265e0a82027c04b009e085a13ac27506d90e263038cc486db20bc164c2cd105109d613a8853059209d4429808109020db439781af0ffa1c4c06b84e71ede21021b6c27510a60204258883c85931cbc154427582da09d4429884106da02040268051035e20f4256883f1066103427f8fcb05921dec412877105661a248a7884c86db02042408f6f035e035c3fe836d07c220da1b6c081090201440268f5d067220ca13ac27510a50ca68dc82a0857f077c156c753116109d613a920685430b443fe42758ce61cbc8dc417d9c6a05f212ec27b042619dc27b933304ba06dc041827b0426091c13a8a3b1446291c34085cf06761a9c06d87c114c61b840df8a6514a6191412c87d684eb097404190270ada1a0413a87bd0f9909d627e80830ada09d43e685cf0d4e1eec3e087c30f1e1d543a88787072248e213ac56d01320cec06d9189142909760db8247141209ec5ea8212848b105c209841501c226d401042138f62173c1098247010606dc3518901048a09745da8a37167a2ea45fb85fd0d02173c1fd80db0d522efc3dd87c10eaa19541de850d17810976123808304ba2e9c2e7897d20fd09762b68e490bb9091604186a31202091c5db8ae91756173c83f422b8cfe32ec2438f8284270b34123816d152a020c2ee9050840b30c40eac4ed045627ec1ad41b783aa06dc52741d58e960754015820b0ada073a0eac1d503ef082c5af41d583aa082c92681f7059e2a6c28084f50cf619dc85c8ec30e6e) (ReplayFast.packedGroup 6 0x40c852857d20760332081c43f2041033605888490975000600081030102043c2ff815b002603343568265095a082413781e108fd09be08185ff0102043c00982650cea157499d4265820639a40878081096a150415340cd8bfe39a41ae81030992471c151826f14f6262413286b1229e07cc1ee90d10d26033457d8c1d1812140c70f44c981020c2435892d10cca2e9421d857e83c319ac0f0857e841317fc104845f1e890a9e2d98fba84df09bc08180810bfe471c25682a7167619d435e843b1ff109be08785ff0206004c8e380811cd219d425a826f0ab611a4207426f8bfe043c081815b041239a496880810d5a3fe40f0c10f0bfe004c33a90d51f7642e41e29030820715741ae810f0bfe078434a86af020609bc85f80130a8e0a8c33a933b0991158645882f31311154e33a855b21f5151e33a82990eae15842cf8ea8820707841ae810f0bfe040c81687568207078434a810f0bfe004c1ae871f0546203c8358103099343dc1584487890e39d20f0c5ff0992043c7dd8e690b660d2c0f045419c0a1c2a0adc00d1f124e442af8eb4821f1574087867502b615043038581216a154a087c541021e181c2c093f91cd2151c27d83c50aa751441ae45478c0e1c4a2a0c6070e264fe421d86af202e3742087cec91cd2405c0f08f69021e39a4826410f8c0e4fe480b8ff121fe39a433a8fff25a20ad4087842b1bba000414885368a7320742c6858b1cf1144e881889a8a1b124c6c3450b89022df407144918922261a272ca8d03be266a164c4e509fe0b22272cafb1532263c7d98a8089bf137c33a870e89bf1d0c0e484d70d561f043e186e10f0e2c8456e94bb28d21fcc128817b09fa075468244c98afe199498f4487974230520f0c2b525a105a630686bf0b6a156414284c90b2e47040b48f911b521f040f0879d0dc21c74441925f07be02bc243442b8ac62f2c38d86150ce63fd48a7842b22ce190c0dc44919fba29e2211c6d519463a12179c0f7178e35841c2907d19b10abe65c8978853f17fc81d8b5e84d73e248358422800b0abc3a184df04d60a7c179800504e213bc1a58605058612445028a0712f209646a44005a8ca156c7ca81c91ed200146e48df289231814161820b1d260b4c1388d4915510bce13582c309be0bcc1698aaf15522aac24883fd25ae261a179c2f304d60b0c26f8a09140a2834503849107fa4b9c4bc42f3a8b217e4157855b0b3215fa14fc26b053e0b0a135c4df04d6156c15787430d3e010473485ff1f162acc93c93911fe2188417992890a4e3bb4760828f010d137e26f82c3202e40b226fc2af053e208c2ad87431f120a7c34f925d03d63e940e6802f271a2d7a14fc26b055e1d0c34f84930f861e1c0b69279053e4a5c26f8fcd251214f226fc16d053e4a5c93c84930f861e1c29e82af02da09ac3519289088e44fa14fc55b055e1d0c33a869f053e3da400280650e210a7e157927902da09ac3a1869f09261f0c3c38fcd251214f4200836884d70abc24987c10dc2010413587e10f46182c161863d053e05b494b8401049e352c5fa429f8f46124c3e086e10fc2182c16180410c7e094417482af09de516c7d68b5e84d709aca1082c284d70434157874309261f0437080410d461d2c14f816d09be09ac44d44df941228143b3897884d7072493d826b20ee2eca157c2af0d4612cc07180411b21134654a89850ece2a42267d2c915290abe1578495a4fe2d7a157c011053e124c3dc8efb0f761de43b284cf09a20abc56a90f115ad0abe24987bb0eca0a7c00884cf09a21ee477d877909be2b9457a8495055e2b0a26fd0f115ce4af456244d196022bcc57192bd15a1133e273945a853f502405886750d3e0e7416d86230cea202c9e0829f17ad124e3b9867f0926132433e8afb284e1672264c49300823ee43b9867f1601124e24984c90fd600540208fb91ded13262498015249a010435584a3092600541b444a18d460e9a249c0410d56229c249851300821aac240877f21e5125e0e58742892701047dc86ab0926128446d449380823ee4579448f9e6a4a9c141404991922b4201fc049007d122e0248f928007012400140ed809203b2243c0490a1511e602486f088eb0124377445580921bda228c0491f45097e024825e889f47440d744478976005425e4443869a1df2220d297266d10e628a8f98883742c48e7422d9b6a08b2208c68d211a3f9a1ded34107630cec64c43a381e62bd2194c16f02e236e2037c06f01410ae635f82b885932a0c58389911f662a6a15cd43b16120b2457382b906520ae456285cb0f1a05b497b82ff27ee226a15cc2c905722c2457389911cee2b142e5833d0aea1e5c395930d141d0ae65848ac50b960b242b68b0d0d1e210c0d78ae71562349419e9069150605b415c90a70ec62bd41a98e24873712c404042c9835e2b1458485cb23d649b45628b0d010212c42568af510861a3c6928ed3214e2a0c07982c8865309644c842c9985238aa151c61724350a86045808d146909d62e092dc8423077c108426d8f861e1c3e086e11d1502e617487e1056602e211ed2e90761084612a8fc31701083e6e1820f0422396a118c69d236108867fc8988842f0bb499985fd04ce044c5bc8e9d05c217c43328eb0833717e440584cf0d79056e2758fec81a30aec03f40b58d1e31ca03fc82b0cce)))) (q (q (ReplayFast.packedGroup 6 0x1574798810312c2395c09984fd019610b48c486d109f627b42f483d1083a0244738847e826700b405480fb05b203444f98b650d4a1ee439982c91b05048693c802d0d46032c9be82d110c503ee06886a301f64c22081c86f1b0503ee07d802d04ce098403786d510561d0207dc06f01a202a43518ca31c7101be00b802d0cca01bc9fc40d3804605540c3406f802e00b480b86650d2e509403782670e02072424b869901a2516c05486a309ae034c08186a30a163cba069c43b096501be00b802d0c0e405c3328697284a02a403785ed03921a64068945b27f22e3c1e280d309f610ec4658acd158605b4246863481a71a6400b802d28b61a8c0a28c9481a303443f082e91986005c016945b0152516431580d3002a50744f040d3805a005c2ae80d10e860ba434d80a919460c5c10c8f2f27f103468be82e90d36005c01686750152093c06880050a52328c71b808f062e07bc3a1821901f621d44f640d18d3602a400b8d4b025200b412780e501a60336a2c833e805b005c01680c79a962d7a048c5a326c100b604880170cea02a43a1802d0bf2157488e82c525d23c5479486711b5e4f6c2d185370db1029e2ad82311ffe15fa016c0a71cb202a404880170cea1d0c06382c70db200b2063c01719861d0c054845b0e8d029e05480170e86451c016409196be005c93f801701521d0c8a393cf00df1b2c34d86990d460342016cf891b5d005e0378017031a0bb40484017802e020c0168edc807b317c2378ae8805b00b401e407f8d320c3c03f4091802e302a042d26f0da900f603780a90bfa00f4116831709b22e1431483ab0da60dc436b403d802e1a8c15d806f032617f41898261024200ac80e84f9018e0282016c20b005a005c041806f0d460bfc042819322260c2c2fe90dd20762de474e80f1187e0f6c0638895096e051c09f8e911c3a390c6528ebf014e00f40ac823304bd0216037822d010a0244063c08d26663a7432e865f0265024603780c700e201dc116808501521aec04880cc82671b441f68f32819b038406640c780de02a475784f9018e05240159043006603f2066c3ab0041031e03780a91d5e13e49bd80918fb200aa042cb850d463252016c01700de02a43518805032e00b404287ed0a2a2e146178316810b0bb4766402d80de20140548e73005a021417591f10fda01b470540858d4601bc00b8ecc805b065c279880505da031c8fc89c8802f01bc054869b19860ba48be87e1002e20140cb8fad0d9a2ff41328b85019a39ca00bc06f010a02440998017000e00b48a24133812201bc8be8133031a1f840c987f9149a18bc8b08209005504ce048808500de1f848be82e919861a6c05487b5062e09945c6941d02e22ffc01587d921fa09e42114091810a124c3e1878722fa13f403787e105d2330c34d80a91ce613e40b6914501220c5c1328617019b13e44e48ee112be01b47e08d4281231a8c0bd88bd0a7d021624987c30f0e45f427e806f015240ec0428bd51ce618040b6809102f60264251853e81231f8417487b5062e272447b80b325410216037903b0fc20ba494c8313010a02446da8647026609ca037c06f0fc209b2037c0cd00de3784104d0432356242c8d24121861a0c3c6da83b90d3201fa037c12100de033404c86a3041245f45f18549088d082609080cd041244641f990b7235614ac34c8fe90d72521a104c0990d460aec75c406f84120484314806f1bc209bc6da8b8484df0c5c174826c80df18a409085fd041209941378b8500dd09be00b8007005a3842104c121019a026405486a305da507488c826f04123b4c259838684133784070820903a509be366826c84cb090c97c41218242020c4fe41358f8e0f5a090c1210d4639cc09a800d0132327c1c741358132010466180cd06ea1a8c75c8e73105604843f0917d05d21a6c05483871926469425d845d097a34fc19981e3069a034c5228fd6824320ac06686cd0fc2010404c812111ee02cc73985fb13e23c74649911e8243033472c80992556232a066d42704d902a6090851b01621a8c132826f008203342758ed301523c62066c265026a048428f851b019a02c43518de12086187423284b717f109be0668083026a3302136c0831981099609a8b5e841300dc8d2413589da0484290851f041204d42fe9139174a3a745bc86d2826b048409a80cd1ce508260908135019a08242fe8e72841304840c980cd026a082418b86cf09da146c05891b90cbe17b46cc8ef91ce508261338e72826b13b4290851f0a3602c420d83a90bf61f2c3158911014201b41ea4121826a048404494f5019a04d410481211ce6064c04491510bfa2e14035812b03a90486104915116f22e1c36b866702423a72104c3ad1d56523a09ad17d0106033466040f58d324f446d3813501ea0cb489941e18d3219d497485e50bd217e4311913313aa168c9df41a5924a202a066c675019a17e48dc41038d4631da066c0cd01621a8c25e80cd01ca1a8c08181a51c060aec0208e0c834b03340d287fb126106960668103210e02c40d285b123da48cc16b8a7112764b643a941a5819a040c843867501621a8c47292fb19ee360c2de91870f821f0c08786e10f0e09b4a5d94690d3609440bd8d5e821f069449d80d715a5040e05888a6819b1d0c92084e928b6033485790bb0afa40eca0c40cd8d46) (ReplayFast.packedGroup 6 0x448a054ccdf0ca23362048c053012202a4109801712ca02ac4de80b4815702f405480b51ed2038405c81ed2782005c35182b71a66024405588a70d46034434086a90f821b8455984d70ca61344166849081a32a2435487c11516135c267933f0dc22acc3b38a78817b02440548213002e259205cc0a9009a022c04f862b0172034433a855d279e202c10386d9047a13e478580bd00ca107433880cf029e287c7e8858681a3005c31580b90156128205cc09f0bfa30c4101884f11da21848808160815702a400b804d0c2e4314368817721f253e2054c091015602d426182a3002e02a2055c0170156043400b905101561a8c00b86531db602440b684990bf6124c3dd801700ee11bc77880b928f2167205ccb0522e60262055c017099e02ac00b80911566126402684930f861e1c3e086e10082005ca75933c815305b44b2804120a2177426740918152014c04880b5017213cc99980170d46114a05cc4f3002e4204a2d89f68153014c05a80a909e64512054c6cd01620a846f3409180a6013404880b505de1b3402684731cd213cc13181d1226a115c0c780a113f601ac8a4409188e613cc05880170f7e185c86285f71d461b44476851721c23e640ca812d0c99014e00b889a809b197402980b9002e0134997889a809b02e400b80530cba01342fc932d2425013605c809101521a5c34c804d15f62b741158b18809b02e400b809101521a640268a3924623c2494640cb85a6282205cc09101521a3c57080b90d1e1a5c591869915fe2c742418ace81731a3c029927f18e502d600b8eda815302a4055c01720a102a63478af08123014c32e82da80a7024405480530d1e02ac33c86a90d362ab457482130d2e1a645728aeb15da0a8c32985bd01722b4c05a8ae709fe1cdc56040b98f821b843b3898c81571a6c054821300a6024434b86990cf202e406586330d521f043e186e10f0e02ac4fb816d16322be455a8adb222252ec3f994690366182c128825709fa13fc0bd949f158a081450940ab8cf21a5c04880a900a6032c35480b90d3205b406880ab099d034631984d681571f0c3c387f328d2055c1ff87c10dc21eec3b28755222252ec30583e3046602ac182880b105a2abc1cc8479219e0efc74992cc81971a6c054821300a60b0c151896481731a6c05480530bf602d410980910d3219e405c86a90f761d943bc80cb189a10a419a80d115f214441fc40d18d3602a41098b04819719e404880a90d521eec3b280b50d32408419a8fc71e6e2bd205cc0a900a62aca05ac6650cce32cc364909281531a3c57880a90ca602d41518b1c816b1a3c4cd869b0d2e2c8c34c8aff151a104456740a98d1e1a6c34b8b2309ca266c578869915fe05b404886650b8202a450c8255016a2b8405c877b0f4e18fc30585fb196617b47798b0a8173266c12a8b230b821d6439387dd03fe0e4458e40b584aa17048e18bed163a1e943d387650e4e3cdc0ff83350386161a054c68f13361a5c591816d15e21a6457f869b151a024433c8aa501722c740548ae107fe02d44de8b0b09fe423c3f982c10f0a1cd47d940a98d1e19e40488697164605b434d8a8d0d322bfc57880b901522c7205ccaa504fa10242ac91c30cb62b843098c7281533da405a40918d321a3c071407f88ce2382037c8b7131101a64ee8db8805b00b434b896f0ac64624a13862300de02340348673010201fc9008463180101fe96984d51dbd01be34b86230da60c2c71891890ac625bc1f78bee80d300b434b86230da60c2c71883b929f23a9400b8069032631ca034c6231c62005c07884bb123223d475b405d9b86083c1068dc6805b00b4034805d287627fc03782e9208a005c59184e51a6501be00b8313194201bc03f933302260ee2037c1cf1d750176034805d0fc20aea02ec069057645f40b5802d041220ac02e81991d390176315862900d20aec8be816b12c200b4a1d89ff061e005c4b6882b18fe3a746e08e650326017452c8039225a2cca034d1c700d218ac627862912c21a3c040802d10564fa41dc91b5061636e4104803912da43941108ffd04920aba034c9dd1ec100b633a80690d1e00b43f0880b243a4a4c0cd823c805b00b40348c4f28b21a3c1dc862b0c522584178819300de17e433a86bd0c5202042ae85f90cea02a425684fb0122290489981e1091e1612054c68f010212d405c84e9086208f4a6e406f8bf21a3c04094590cea516c1178d25039601bc810409189f603d425a406f88763aca034c02d054615742fc8017164624643a1857f1d7a2ebc03786290122516c034818d03260bc2034c0171c0e005c034843b11962b3a048c55d0bf23fc42bf87430cea004c0ad8747039a44cc1aa91b91cba2542037c5390b2500b60c8819905e2202c2ae85f91f7d005e00b802d0c0e516c029801109de01bc0c8819905e2157485a880a80df00b400b945b00a613bc0088607015201bc174909d0cea157481090b51e5e123c0d2406f802e00b4029945b1dd6004480b80a9062e099c3808f2f2041014e00b802d202e19d407d805304ce01bc380821680df1d0c00b4053802e1d0c35180d11abe005c016860700a603ec17682eb00de0c2c048819301b2087c8ef4091802e00b407d860701a208a480b80912782135a048c12100de02a407d817b005a005c303805305da0bac068945b0cea)) (q (ReplayFast.packedGroup 6 0x63e03086bc82c31d0c012414589d602e206dc0250d46036c80b88f3056e051206dc0250d46036c0488b6c81b7009414f90170a25032e2ae8ce11e2202e2012c02502c2056c019818f00c2097413d932f204e1a0412380cb1962173c81e402582b6091c0b080252462056c5ea827a804b00cc0ad85cf033206447dc87bb0f1e1ee439987c10dc21d5433d8161031e09ec12e84f30676036c6ed85750aae196403090b9094e4b1c1fe85fd18ea0f0c8138301004a0a220ccc06102b6091c0b0818f04ba00cc2e7827b01621fac99780b905a64a348139023246222fc20680f30676036c8ac8c67142906460b09038831f0184019815b04f6063c12e81610162091c0c8819b265e2aac7678f06832319ec3408b44831f00cc0ad85cf02c202e40c7809120a212742db876b0f8645d48838b44831f056c12e80330b9e09ec0b086a30322037c06e82bd048e06640cd81a515560cec59f86a50f761e3c0c741a5982612ac2d28dab1dca3ff452585690d3a446c736419b895223120ccc06102b609ec997825c832300cc0b0815b00c209747288b3f04f6173c99788e3048e1a943dd878f15560cec0c7cecf0ae9061e30b86d08307018442d417980c24cba0b5c06104d2180c60891b901710586041815b932a00cc2ed8d9682b300cc0ac800116c216fc7ef4159806605642e185c7133505660198b230bb64cfa0a2c55d006640842fc8e711d7103460198fff1d7102e68f5899102b200cc05c814507f62c242ec8d8c817303440008b0501a2020405c84ad02b20ecc000835300660cec80b81cf1cee398c2e98990828b056c0b640b982b605840b58b09023605640d7814500660fec05c83a3150502e6068815b0172051404084b509ee377c677416b81a20ae40008b0482c305140d7815b161a2a0c0b68af50ede2a6a0adc1af01a202e42798145010212bc6ef84b10066056c5ae89d9187603cc67a85d90ba631140008c4282b70564019833901a202e42798145010212bc6ef84b100662a0c4c88af501e633ac43f8cf50bb22c220accad701a20f8405c414798aa00ca0a2c0d1238e47aa099c34906a22912096c5d30065047e2df80328207129401940d1820603445584103859a2a6a068c0611616040c06880b910b6040c08f85591616020c0208017161a19ec40a802a823f018408f8b0b0206020c02080b9160e2c240df8ae7055608dc6388ad6823f2c2c08180d10066005c586867b0172047c0e1910d066a0cec4308ad6823f01842fe8f0d00550346030856d017239cc2fd932d01a1044e7c4810d8aba17e408f800f222a11641934103960a49b40818b0b0172005c586927f021a044c7dc41218dd611e2089c0b91ed205b456b879b00660ce45ea8ae6821b040c4e18b0a8207405c58440fd8bb200ca07dc33d006503d6030869f09e201042fd8b75074a40647fb8c2106e6182c3138f8105ee13f416c91950e7609cc0c882e7054a153c0bc81e31a3212e2068ca0f036e2c12060c1c5242102f61fe80328173476c54d40af815e060c2a14099870600ca030c09900c2373204cc0bd0132321c05c8c92817b266405e8c910c76324a05ec0611911026664980611912324431d80610d7219d435b899903fa32140d884cd0182073c01b83d91902340c64681b90776010404c40b980c207ec64440998cea19cc61940619926018433a8673008202e422b81cf0131018603086750ce6436460d40b98cea19cc86c406180c219741cf406180c219d433989ff19250186339867508ae073c030809998fe3212030c0bd0ce60aec645404989363a52019c88d006602e406882a88067224c01980b9238e2aa2019c0b91132020424080330d220264068867301ea2b2453d8cc51792156c7f8840f066a09349f2845f1ffe2b440b68ac100920184562907124b103d646388990172020404c8ad102da29ec07a84ad15861dbc54940f58066026444c816d14f62b4405c869101a20124549827d01ea03ec38940f595821a1c46380b901021204068867323722b1428080611f6e03d486486df077a15bc08c855702f603ac27c82fd178d03ee05c8081158215b4463848112721ddc3f7817f09d60ef490f40f58a02040a06cc24d1791026601980b929b60262019cacb006603ec568403380662b3406880b90ce6036444c8081090222348dc83e1158a11047d440d980662b3406c80f51311036601980d901fa02e41b48ac90796223206cc0b90066156443980fd0f5a036207ec11b159900ce1b480fb01a202e43398001021a22640be82690fb2410c44691b910b603f401780331ae606340c98b910c9904364c483690b1222641348a1126b1040e20586c481f7226405c809901f602e404c8001159a26242e08a7b0b1225740ef8d3c81f7516469240f5955229d41f440e190ba51f206cc0b9010212bc2588ac3017202042408abf1cfa2b0205cc0b901a317f41b440b99132223405c84f306d22b3c996945b1592020c05ec041192502e644c8369017a2b3c05c867b111a405c56680d1159215747b48497131200ac41381c90f861e1c0b68c4b158202d4795853d0a6a2b12068c369017a02e480b8acd159e020c0b48493114e2b3c2e480bd06d202e433d888d02da2b0456585910ac62afc79585a1158902f61b48bd5111902e644c8acf002e2b4205ac44102d902ae79387f70ac6) (q (ReplayFast.packedGroup 6 0x3e243a1407986a640543a1406d824e01a42a484af0962001c036808b015201e43fa80f901623c7430289d31166080c01940b1840a01e6054806d024e12c403485450a92145425780b1011600cc3478129030e03940198079001a0dcc7fc40a980da022c09384b1109601a42a280a9073d061e7938ff88153049c03485450a92012c152406d824e12c442580690a8a152428a851701621a3c05080a900da061c0258ded064608240a4838721de0f9c2ae81e0841339ac976855d00c9061e2fd8f7c8153061c09384b101ca01a40198007039e08543fa8209015108560e780e50746082641d82ad25e6174c696420381ca0bcc0d74187830e0d3c09384b1095e001c058868f0e860b1c0e641878c0a049c0348033198a43947fc4069824e061c34784b1040608241a984f10aa23d4c1018127096208241a984f100d21542104c127040612bc0c39453243a182c34786d50962082499082150fda08c40728011005a405479a8551195646d42b08309062508563478187263d082609384af0962107c2874203824e12bc0c3921d0d1e00cc7fc819587e60c020c3d21d0d1e1b540938033095e061c7fc868f0daa46d41498127032a19b4257921d030e1b349da80330962001c9e6820329120d4c4e98225015213c434280310aa2093c01c814f0559080e2ae8195824e12bc34786d50962001c0588195236a0a340f082c904d63cd47cb89d2832b049c01984af0d1e1b5490e8ff9030f1a3c92d91b5051a0822093c081000e3b6a092c0b10652049c37c404399f613046b7400790be12bc02190bd28121c541c48007095e010c85e940920860dca021c043000e152c10180b1095e1a3c25882c70066516c0ca40438962001c09284f30406010a092c007096200cc0928203043a13c4647803301623cbc7fc4125800e02c4257868f09620b1c01981251ff2536c0c34125800e02c4257868f09620b1c0198125032b3fe40c3c353006e274c27886091361049625880e5000e02c4257868f058e00cc1058001213e3fe42bd8d61015224c497d85bf024a2f1c2b09097042a38a48308dd2824b12bc34794530d9a0a9a003c00700d713c4151400790be12bc035800704ce02343478125217a0a8431183a4824b217c01984b125be3fe2003c00710bd02de1bf8032800f01ac0038545063e1aec80e82410d1e2e1c050818704ed001e00380930a2a02da003c033095e12c4092800700320dcc15183551ff10496120868f014221c49d54101824a00ca05bd3b5243a1a3c36a80b701422d049d540b7a43a1a3c36a82a907e901ae347806b044e2eb419880b702020c7c444806b175a1a3c1138331016e040436a83ab12d24eaa080c0b10a2e10e205bc0b701162224080838e816f01ac74384b1011a01ac5d68331044e1a3c05b802d0a92065436a91b501ca00cc34794f1056a00e414688b10ea60a8405440b7816e01ae035885e875702844b192fe80d701ac27784f10d760eac01984af0d1e295c7fc80311d6a0d4a1d5c06b0a8a507a1d1ccdf197e336a1c8c033001a401c7fc406b8546222442f806b09620cc434788450746154428a839100620d4c3038eb4872300cc3478ff9202642f41c8942306010e460198ff9217a1a3c150839128d60ae21d2c68f28d64c7a1c8c0e500661a3c1c8923d06f600e43f183f711621d4c3ea8df0874700b4a52406b89624cc4035906706a60e7e01983310d1e21141c8940918b202844b782b5060231521c8c03314ae3fe21c7c08111350e1e0a48d4307ce4fbc4e941359ed600ca030c061026901fe030807e8707018492c437180c243ea0a1c06102850da60308c0686c7018421b435d80c2521a19ec06108590cd60308d528667018476f431380c234ba186c06107c9078e03081e2860b018429642c780c20b1a180c06118010bf6030910885ef01844dc42f180c23aa2177c06117250bae0308efe85cf018499942e180c2101216dc0611d110b6603095028593018421342c580c246e215ec0610f950ae60308f3e855701843d742a980c21b6a153c06111c10a960308f0283a301840e842a380c23c62150c06127650a7e03090b885370184a37426f80c2249a136c0610b4d098e030846c84bf018446e424f80c21ce211ec06108d108de030829a846301846a3422d80c25042115c0611f6908a603086fc844b0184807422180c240c210fc0612305086e0308a4880cb0184032421980c24cb210bc06123a5084e0308362841f018410d41bd80c206f2106c0612341070603081c084130184819420780c243aa102c061223d080e030822483f701843e341ef80c23ca20f0c0610ce10716a538934837f131c92a853e83730a3c3a241b380c219ac49741b180c21c3a0d2c0610d4211ec33841618d4600cc0b085db173505860198161095222c20b0c0db250200cc01280db02c206440cd81a50d46194c048899d131a1aac3e086e10f761d540d8860b10160e640db81b3131506de19c92f083673f1400880b9252205b20d8d1530c7a262c20080112499069635186530d561ee477d8091130626740d2875b13090696048899d0aba260c35182bb035e182c306880b05c2265c88b81b9130a221c3e282d109fa263c49191fd1f3e11dc7b48f148337036c94086a3057a358a0c8c02523ea064435182bb01b602d46ae41999dce00ca0c8c6390049) (ReplayFast.packedGroup 6 0x36c3084025804a00445af80b9004a15740c880910bfa00140b5816d00ea251c4a6893d1e5652ca03ac16d000a2d7c01289e3032202440b586a300ea2a3c5928af303be52cc24c8d330f760adc3b29017019501d605c817d00c300140b58a7f152e1b94576403da0ba00ca015d11115390016041800502b600ac01e800500c201d40e780f51bc217dc33140758106001403a802a80c300ac0358005047500ae00280831dba00ac0028183048900ae00280831dba001404181a70bfa00f4140827f0cde124c34f80050ac6020c0b680611982034401582ef03a600dc0178deb0f861e1c0418aeb163e2b6c58d84991e5651a449480b881a300141174061800a08ca01ec005007a018406880f58d4639cc1d340d1807a034434f8a2a80c3158c01e80d10d3e078424987bb0ef2010400280830d4603d448380ff1c4601840a183a7002e149c25d8eec828702e4203930f179503fe06880f50d4612cc00285630c4a00f40d280910106241c0e7869f054217ec0f0840709261ee477d87bb0ef201047fb85671cce09241018f4081eb1894068869f054200f42b180ff01ea159c5e240ff8d3e23ba07ac5fb007a034424987c10dc21a7c020800502d6020c35183a7002e08647fb80f50c1629ac96e8c7c807b020c002803d00eb05e4660403d800a00f403a80ff02da034400280830286140c57c41438122001412040ff807a001424985630d3e078420380d10bfa01d40488083187e0584210814309b6134c07f81a78c2a41cc4b240ff82da020c2fe87c30f0e1ee477d853f02f603fc665860b1862256c91a8cc082871f0c3c387b91df6020c0a141618f861e1c3dc8efb0f761de404180b90c3613141cc81439796416c3058ccb18d603fe61a87f318f901d62b1869f03c2020c07f8cc0807b406c06885630d3e078420384930f761de40028625007a105c71184f5054202e42b381430886018403a930f20a5018600280830dea186a01ec5fd0ac61a7c0f0840709261f0c3c387bb0ef2020c0488c3f048a13e403b806102c202e430d803d1e3e06fa0b0c5fd00c20ea410e40d181a217ec2b1821f01724ff434f81e1080e124c002816101221ee477d87bb0ef2020c58f904102d9058606881610ac61a7c78281e082c303442fd8563000a4ff4041821f0d3e07842038161034a08644fe41a581062c3a0b0c5fb0ac602e40488493000a020c0b040d181a2001419740d181a2158c10f93fd0d3e07842b185fd000a024404180b9080e124c0b6816183d22c7a068c0d102f2001412240d18ac6087c34f81e1000a158c3518e73074e2f2c5ef936e800b158c2fc8161000a1a7c0d380d127fa42740f040d182c2001413f87430ac6516406881e7039a29141b7866f135e0104a2d8d63034a0a442a282e083cf125c24a41a7802203462fc945902c2001401984930f761de44d7844d0d3e010414285630b121d0c8108ff12552227c053855f067e04441a382eb04363eec7e881a703d60dc4203847101720e647178e8d1d06132c11a81e6814f1a7c0688221051e029a12ec28303c1093e5108a5a848f1004019424581063302120c083163d08ee0418edc8467005c117c08312c905f624c8f730f861e1c3dd87790eca3c820b5c16b244e2f54722416b8106265490b809102fa14cc5ad899d12463dcc3e18787045e1d0c4c5816b13320ffc3f98e451b6213f40e481cb06b602e20b5c091133a05f42998b5b1ee61ee477d921712464cfc0b58e44845f485c4918f691c890826a3b80b882fb05b4722898502f220e207fc413082a19ac2fe80ff0489020e2b68083004905a675c80328107082404181691bc22f5411740838106010424987bb0f1e070c2ba833b0065020e11982090476020c117801702d217f40be82450482085c01581c31f222b72120c22f047608240b48233002e17f40be824509ee15b403d802a847705a423e4231a14a02e20ebc1d703c108be117827b041205e412e422f808208c41b6822f046705a42674231a0a208be01984930f7601040b4802b03860ec49d8421d8c120f544a083ce82d308740b4889a843b060c1044169848e08240358169043a1684104816d002e124c3dd86a3017208bc57980151896149c74784bb1b1d08be24c846e843b08240b484f9053e0b0c035816d0cf608bc10485a102d3091c104806b02da005c24987c10dc2087416183a102d2341411894c10066182c200868a846319ec117c0b90a021cdc019421d848e0824035816d09261ee477d860904d20f0444780b9182205b400b84930f761d9457981ad297108564a68aa727862c02104cedb0ada39cc0938b5e840b0b1405c42039686410405c41ff89ba02e20c3c367017104a61428b2f1775049e27c82bc824b3c9c92d8fdb243a186a058c133010d02a67fc8032814300dc8004079867200ca039c485006501b6300818e80d301dc304812b045e01cc3ec8fd8803308cc11d81fe800f00cc03c8ff9003201e4036812700d2152428a8517095e12c400390e5200e404c00f800d065647948da868f039a4ac4050837b04563d82050c0330fc600e445883f70faa343200cc07900d2049c01984af1ff2028400c90068143090403485170a2a02840598079024e152401984af0962001c7fc90e5200e007c00e800d23ca04940a48215039a4ac203cc127096201b41a9800700f2))))) (q (q (q (ReplayFast.packedGroup 6 0xd94019412b8b9600ca086c4bf09f5033e25f8530817312fc780407f89c202e203ac4e3017101ae27680b880b713a405c405789ce02e2029c419017101260ba807e804b015c1d54019866a0bda008c011021a194a008c011000a009400c8052804b016c05c8025019a01ac0b6816b005601240d7405b80b606c4029405b8022001400cc161006500460088053004a010409a810d019a036c16882cd0ca605e40b6805b01da2f54015889102f205b41ff8bd500ea3d2427e8019238a1474306817902da13b404185c10312455c01d855d18ba0ebc0bd821b170a002c0ea407582da01840718f9a80b7058c2ad865300a605e40b683ff09da181c041842500ea1d540be851d02b600cc6208339036e0f0c1cc805b0a323f8c5c280cf02560a0c2238d8882fb05b403086dd006501d600c87a50f061d34212816d00ea00cc62085d90a9a122a09ac0b90c0e009409a816d04320332008c011004a05b409a9087017105ae0688bd5019904d60668f6900a604d40b1cbd5005505862e5833b0ada00cc1fe85fd07663b5c1a9903b0199056e20c869d03c1055e000810c828708045e383b70216338c0fc8ce48247073c1008173199d04860de81f4823707bc03d41138a3602e2086c0db202e034207fc3fb006503d609180b8800b001458e40ed800a2c8a06dc005157503460028c38819b001463940cb800a246205bc0050a1102be002894a81230014a514083800a215203ac00510a101860028afe80a700145704041800a2a9201dc005151900ae0028af0804b00145954019800a266a00bc5b90065005620980b8801f13c415e4005804a005c007802b003201045798a9700c2124c3dc8efb000a074480b8ab3002a2ab4a3a8ae4800b003c015801700320104579806109261f04370800515da00ec0128f6915a62bbc30691c1222213f482887ed02d9010600785fd2076009201dc019001e00140b580410b8a175c4eb901700750066007802b00a6124c3dd80251ed21d0c0e1809102da126404187c30f0e1ee477d87c10dc21ca43b287550082072424b820b002e00140b580af00ea02dc42b8ae3222252ec3f994690c160f8c00c825b09fa055c405835b08ea0e6405c86e9077e1d84a5c40b7801e00ac0298493004a1d0c048816d010607242ae84970bfa3cac8e08535017102be06d876722222adc3068abc812300940bc800e810702440154053801e066c80b82c3001e00ac00285fd0aba1d0c75e86a301a2001400b929d02d6209c3e086e10bae003c015819b004a49fc7b4805300eb003c0159017004a49fc212855d0bfa005c0028b251dfa05b479584df0171014e0ef8a8f00ea29f201dc0050d460adc00b82f50e063552015c00f045e405c1618025001e05e400b800502d6175c28687c10dc2020c0158b1f007605b4a508b188077020c56d402b804a060c007c0831dba1a8c0128017001e49fc002802b09ae14343dd87790e86430c05c84f9064e0e6401d929d02d6014c8378119242a3f449e7860b0122339c926913d143502463518025002e003c329405380760644489402b8076064404886a3004a005c007927f000a014c28687c10dc21d0c0e1803b015e297c530802b14b902be002816b059e2cc45cf821117390246012801724fe0014029850d0f821b8401d929d02d602441678a9d015e2fb46738b970c1a2e62057c0250d46005c0078ec281231a8c0128017001e00ec002816b0122289c5398a6d146102460128edb24fe1a8c00b800f000a014c28687c30f0e1ee439987c10dc21eec3aa8743064e0e6417f803b253a04bc0b5809114b629a45378a331452208430c879b29761fcc1df8ec722223ecc0ee8341015e058c02f860f0241024601280171db649fc00280530a1a1f0c3c387b90e663bec3e086e105fe00ec94e812f02d600ac5128a2f14c6295440f827d03ba0b8c24c85050f3652ec763828905160d0419b80af03b603b2015c60d012200ac51640918076005c0b5824f222236ea029c6a3004a005c0078f508077005c01286a30076003c012803b065e00f627c829e8077020c76e8025024e005c3a180250d46044c00b80050e860c9c2ae803d28b20ebc10d93f1004a1a8c01d927f096e405405b403d8e86005c2fc80250d460034162810c8077005c01286a30076003411d855d0e8641544f2810c8077009427b829f0476009400b94590e863e248358fd120b24f3c305927f02da00f401d8ef6807b124c2ae802524fe05b400289e50f821b84020816b15f60b0c13a911114a1005e00b8edb004a2f540484025810633040128b5f000a1a8c44d90170ca6014c4d780cd019611f424987c10dc200f4682405380a60e8407a889b16be17f40128053202e03fc16d816d000a1a8c32984930f861e1c3dc8efb285e140c965848d0fe62b7207fc4930f723bec3dd877901720e84878942e81eb1a8c5af889b202e194c012855d00a6124c3dd87790bfa00144f28ce100d602e4747816d042a3cac8e08aec802b1d0c81090ff1cd2125ca2c80410d4626bc00a81b302222e3c7ff91430ba2347206dcadd15c62a549a58aaa804b0094065c0530741009600280251bc21d7c0b586a301961b8c068c2bb1a65032e002816b147e1b944e24075a942046a012c00502d6020c0c88091004a01d458c8a87163e1b9454f4075832202445af80050aba) (ReplayFast.packedGroup 6 0x2c0688de903ae19ac2d79167008a422402140d1800a0e6c06780111ab600a47938043005213dc09d90890891010e02480ad0086030e0618cfe8087058c02140ad9b16058c6ba407d845200e2008c00500520e6c00882308017001402391c70102049c01484f70ffe0c3c356800b01ba037c21a813b0452025403e81cf114901f67f98bd103de02b2005c02909ee1124844800509ee011c8e38193061e02540a7917b00fa002c0f888a4808f00148e38029019e46d4358914f0cce034406d879f008e4fc40a340db800a00a48a780cf013a0de40a340d1800a13dc01486b10cce112406f8ba501a2063418a831902de0532068c005236a471c3cf800509ee00a43588667089246d41cd80cf0022356c06781471e4e04ec44540bb9aea362c0d28d7e8053001427b8713000a020421f843309ee033c8e380d10d5a00a405d86070ab6352c31081db258a07840de826f050502ee09380050052020406886ad238e10cc9ff8ffd0ac60972050c247017a273a014c029000a020406886ad0866471c11480cf264213dc6ef843f06120c2c0258561007215f40504029800a020406886ad0866471c067932109ee377c21f839b0bf2000e7d78229019e036c07680e3038234f466f8cf5122e36346b5807b01762dbc1ef815f047234b40c88451005206a40d3800281db3ebc06d80e31a7a337c67a89171b1a35ac6a280bb16de0f7c0af8239032211542288721026a06aa071c1bf033634dc6b3828719dd036e6c08ced1a6a359414381be81a30014066c0cf229e032e9908168815f05440258834810705143894061a29e001202ac055121a246a02ac50700a9016609d819e80ab1404482404d80aa0162020cf27007d004600a805b019e04ec0c9818700ea00445d8403f802a0752008c09b1eed00160688011000a0a8c27c80cc807712247aa8f4a805713f42808208800b010405780d1007e0014226816b0a66036c020943b035e038c25b80cb0bfa081427f908f0f320b0401d82e91d950016068806101b605ac0268083000a1b54176802d0f222e1464a40058a4a020c06d8523170a05ac015811308160334020943b005a17f4078831720ae0ba436781c3067a00ec9ee880b04fa416c00280ed13fe21da01fc0d1007e05b2042c717010a356a0b8c0cf1e6222020a9c3531e4e0c8410e41319aae06946ac40f581fa04ac4ca40ef8cda19a42d583f30e8903662ae945905e1033e9f280cd27ca2f5406840c39b0a13046c540ad8b0615fc0e686bb2429016602c80748123030ca05408b813a023404983ea807f05e4066402f805e00fc04882ad0102022c2a580ad01b224c4734883b25e6073c096924f019d0366017803f01160244040854b0e2617e401f802f01220ab407e808b015a4bcc0e787ad019d02b601f802f012202042a580948117022c80b80ac819f20ec1a983bd1cc502b60458e69039e00bc01f92f310760ab40968d2c811700bc01f89310116094405680cf0bfa00bc01f8091010212bc15688c1000e06b40e2818925f61a4417180fd0e26015c16880ef0c1630f436340cf805e00fc056893101160ab407e8091010212bc4e4810701aa02de5e381ae815b00fc01791c70121022e18c802f007e0ab407e8091010212bc06a83170bc22f1c91540678c0e0362017c4f3032e154406a8197271a00bc04580b324d20c64033800705664eea033c19701aa4e3401780b306320aec06a819709e6052c9c6802f016649a418c8c951eb2308c0d780f700ce02340b88805052e0a341f382d901ea033c23181e6805f035405680b702a6065c9c684f3026213cc7ac81970296308c257880512ae05e49c6830905661ab410c802f036a372c01c90e50ac106d6822822b04960ae4335830522cd00be0e7802f0c0a01f205bc0d5015a3d640cb84f3029605c40bc8805007e425418b8c2324ea09cc11f8243043202dc0a982b30d5a12bc6e580cf21ca0f9c07a8561036a07fc0a181eb023e03f449041ff8af2073a0f5c4af1a5a37145c58577072106d606a819703c20a0c0da818b828606ba0a9c17901a102de02693a0815b13cc14f403f89de00fc0cb855101aa06bc01f81971ca213bc0a5936301ee0f9c2248eef03cd00fe01f839b202e02da01fc0d5073600fc0568823016d04c618c818f0166088c74b40ad9ca213bc0cb814b26c6113a01fc03f0736065c066403f89de00fc2a840499b260e34680403f81aa0e6c72f8e5105fe14cc0f588b326c64f9c00e829d200e07d401f804903fe360201fc1af05320a7406a804903fe363468083451a7a02b41ef813102a600fc0c541ff823e43642ad80ec83eb3444687819b1a2d07ae06a81af1ca213bc0f588e90cce19bc18280f703ea34340d28d0e83eb042c67581a519d907ae06a8e511dde06bc0f4c0f703cf2f1c0eec19b210500660ee926506920d440ed93e50d2200620eec82b24ca04cc87440198ab620ac1b98621013e00620edc6910ab637a493281e083ab016c0ff41d3a7ca05f40968afb000231a4a1d8c79123a1dbc5d141c9802a016c22241bf837e005c0be89a4837f269c0968b76823f047c0be899881c30e6c07041b7897240243584033872600ca0d9c395006506c61cb8032834f0d8401941a586fa00ca0cdc38500650646201803282fb171c0194163871600ca0b0c3810065056e24f8032826b)) (q (ReplayFast.packedGroup 6 0x12bc0b6800908821db43868d4b000a0204257816d0012091c0d784810006011a019c005035e0204257816d0012091c0018aef0882120407d80330eda1c34093804794ce25240bf8116806700140408481000610bc7e382051261006e0d890ab0e9900266c68005010200242358461238e006c096817d01fa00cc00088f3163100ce0088b1b1bd23d1200dc005238e0204004846b08c2006c00889991bd23d1407a401b800a471c0008995002e23cc4cb4009800a36340048001202e39140968edc8013363400480030036002c09680fd16362bbc6a5807915bd006e0028081095e05b400d817b09021a4c6c686b1001200442a187850e9e1e0c3b2830f238e011c09680fd006635346b88b1b06be07f4207860711a6349a023c0050102000c240898d13323f1c07a806b28b6391200dc0050d2636340d7800301ee006c00080110ab601944ef401b800a471c00481af01ee006c7de8081095e05b40019489118602a46b8846303ca002a01ac03529b1006e00192ce8017000c4c680fb00f226546a5898a801336340028081095e357400d830f02f6000c07280470012002c8d44047800603941568cda808b00241564029800a248c09680fd128a00044a4402181fa363200dc00301ca006607b81ae8023047c59080fd132d002e666800505660c3c60287e9012d002600280fd025a24c4000883a80070014001808100521ab415980110866002c1cd80cf0012027c602871504ca01142d64009800a006404080290566033c001800900ce004476993ff020a10ec35684330236405c21f820d008e006c2b0814301fa04b448f401b800a00247698081002210cc01482b30d5a0834023843f0876000c067806728263ff49ff801b00620064082811b202e002c79387150fea027401f80f5281626643f28143025a22aa00dc213004245946f44019800a020401482b3019e000c004806700223b4c9ff810508761ab4219811b0e26405c105843f07360bfc00c820d008e1f8c111801a808f0014040802900061ab4008843b00160e6c0b8900a80372f1c45888e70402112c66f80d31c550066002808100520acc06780030012019c0088ed327fe041421d86ad0866046c21f800b0736098460280450fc5002600280470006020401486ad0566004421d84330016033c00c8657020a041c00d800920d6026c044809d03da1d7438a81e10b5a0da46f185e50c024f2a00cc005008e000c008808100521ab4159843b0866002c1cd8019061e3cc460281710ffe37a4055820d03c216b401c8de30bce43b48af82ae8033001402380030022020401486ad056610fc005839b00a2158419087f50032073c02a8d2b02e6345202ac0050ac2033c4588bc7024a04ac6238998803300640024051800a10fc21980cf00a23c9c38a83210fea00fc049809f00fa01545e3812d0032049203ec0ab041a2f72028c00503b607d40e78173035e2f1c07b81dd199d011e00280030022020401482b3086625bc19993c0800700140088081086600a4356804700a202341598121019e429c990843f00fa00e42b08c4f0005023601b838280fb00140288081002200a435682b3008e033c8539321087610fc187818f0ac2234c3a185fb00f9014600280510101011e0028081008e0146008843b0129011e00280cf0102004499080290d5a0acc21f843300160e6c023808f0156023418789c921da07d400093ff02e6041469680510ac102360028081002210cc01486ad008e023c159809b03e602ac005808901f200e411682ae80a3074c0df4003800a00a41598081019e041c00893210d5a10ec21f843300160e6c01c856100a21d0c0014047800a00a41598081019e041c00893210d5a10ec21f843300160e6c3ff804722be08a404680ab007215841578c05045902ae83581ef0621023600280290566020435680110866033c9908107008e08a4005843b087e0e6c0d0818f0ac201f42be818a80fb001400880810052033c99081f505661ab42198229001610ec8af843f0736073c0b98123089634b409b829f0201011e002808100160044219843f00520acc35680cf2642041c1a6834b039e011c21d839b045201f40ce81f50ac205cc091844b026e34b4927810080fb001401482b301021ab40088433019e4c8421f8107069610ec1cd8f8f0005011e07c9237016601f42b04029800a0334008c0050102004435681988023004405480050052033c8e3830080531aec0678093011a027405580a8802300140058047013a471c01480cf0022112407480a91e4e0fc4021803e80230014040839b00163cc404e80cf082a005421a89f90022401c0544011800a010c7939293002202ec07b8054808f00148e380cf01b500a606793eb25c61122005c0050102033c01491c7008e1ab4005809d01b70c0405440d19b1a35c4016c1611af500460088163033635b2008c0111aed002e014802d1aee002c6c68011834a3602005c00500161ecc04080470d5a471c0148010805b001400587b30102011c35691c7005200b46b8819b002235b2022c1bd1f7900b600280810052011c00587b30d5a471c0b081631af600460678f27032a0d74180900706ee027c01f8043057242240eb400b800a011c8e38029019e1ffc00585f5005a42f470291a48017001402391c70ffe064c04086ad00520e6c06780111ab6) (q (ReplayFast.packedGroup 6 0xa4027807a80cb033c7938207054207848038093013a00fc1a18091008500b6147826c801b35740cb80e91aba336c01690e5001a0ddc22f8375013e08dc04e91ab08d6065c02480650cda041c15840659aba00341bb80cf06ea027c11b819700ca43f4014cd2700520082006d0b7003a003419080e7010200fc04e80b9008500b60168d71087e47940168d71087e4eb49eb8d4b1e3500b60168d8c806b4794a4183630069025604a8cda80f3065c074402581f601e40664005804a0012003c0070009000e001812882b3000c0ac40e181c200120d8c329000906ae0018f868353000c81a41a7800637ba0d2c0031355068e0018e3a8303000c0c041a180062d820cfc64f000906761e980048333536c0024197800626fa0cac00305f1064e00181a28323000c4d0418d800622b20c5c003179d0626001863082ff000c3984177800609da0b9c95d000905c60018ece82df000c9a8416b800606ea0b1c003165d058685e800482bf000c99e415580063b6a0a8c00329a1053ea4a8004829b000c911414580061bca0a1cdb7000904de9aa80048257000c7ad4125800a000c98f41238006469a090d2fd0009047e001927a823b000c9394117a43a0012087cdb90009041e001831c820b000c1074103a36a0012080c85f000903e68a5800481eb3d8400240f39fea0012078c4af000903b635a800481d31abc00240e38d2a001206fc69300090376348800481b7000c55740d380062aaa066c0031771030e00189368177000c0cf40b580062ada059c003157102be00189868157000c55a40a580062af204dc00304e102360018a04808b12c4002402180064cfa00dc18302a2063c03890de8033000c82880191ace006c2998021096a0112044c00310d501160d7849b1b110086001844d004201144c340018006001407e8000808b000c04680048043001400d8089035e126c14280950a660b740c290850f061e143bc8709008a04bc4c282d3022a280c08e9137004201aca2e8aa2808b000c0cf8df5008a393200cc0031aba006435f829505e9006604a801b000614cc35f82f90031025600d81af0206001400181af01aa006c3c58185130e02360108d8d00032ae409680011569016600180588077000c50e40299a6e07e46c6401b800600140b681af003602343198095131a00a407a803b12464fdc04d4029812a2634046801b014a00a4002800307964a1a052c003000a06bc4c686330076248c1e5809b84e225e412b8e98812b0084046c047000a000c00d8d8d011a2664096802916360f2c13882531a990236002800100520234096817d08562c62014c1af01ca00a406b8cda811b000c0e89286807704bc06b803a80370014001898720a206bc0468ab900022ad40ad80fb025a006a046c0030042261a044c003056a3572041c00305e902061bc8375019e479203ed0bf000901060678eef008101b6001903880cf000c4004057816a393202ac0031135012600182b4808f000c828403b81ca3822017c0e5004f03f466f4009809200240cd80c2801300246bf400f876a34246ab8cbd19d253a401381550149002e1ba8146801335e42608cfc800700140078009000602040d784b5005e002c0728047056601541a98f350002041401d8cdf199203f457e80f3151500ee0028003001e01541a98081008e0acc0058009096a00bc00381af131e26344ce89830076015ca2d897a80ab001404080030016039400484b5005e335c00280810006002c0728009096a00bc66f816319b5011e0028003001603940048081096a00bc66a400b800a06bc0048003010212d4007819709e6002c7cf90950e2645fc0bb8047028e520c057404780060fc4803901323ca4742005c047000a003c0048003010212d4017819709e60acc389800b00aa377c0d7807d13320044033824d00d901f6002800f0012000c04084b5005e065c27982b30e26002c02a8ddf02f206bc0008e4500db003c0048003025a2b6c57c8aeb150e01e43e440679332004409692b11635015600280030102520c1a992a7015e00047de80971331002e00282b3001218cc005804705960042023c0050012000c04084b509e60acc6ef8197035e003c5e391e5275a14ec054400b800a00240018081096a13cc1598ddf02f206bc0078353039e03d46bb8d2d00162334a0d80f319e900ce0969154801f001400480030102003c25a4009800a0204257816d0012091c01980470c02181458d8609142e2664096948d00a3073c6964047800a00cc04084af02da002407f8003016a0004301835315b6262c0e78a09077a348a019c005010212bc0b6800901fe06bc0018481006600040238ad315b603ec02882051276043c0364051800a00cc0008081095e05b400480ff008e2b6c0018ad301f6262c09684811f8e1da43c99155202e2822023c00500664c0c0198051008e0014019943b035e0204257816d0006120402a806715e625340d680fb00db05fc90f40678006019c49e82d7202e282a033c005025a0204257816d035e120407d83591f8e1da43c99155202e24b202ac005006650ec04084af02da06bc001898d133a0d644914051800a000c0198001287606bc04084af02da2bac58f894506b2011e0a2806c8067001404084af02da002412381af0006110457780331636011c6a58a672282020a023c0050102) (ReplayFast.packedGroup 6 0x33c01c800722ca0ddc1b9809d0356052c9b180b904de0a04a22400980ba019427b853301c602a421f843302de002409981e10aee063a004c06500ba02a4219843f000e00f427b80cf0a6600e46ad80e3023600249b1856103ca00d40fd947300620d5c025818e8013356c004403d80ba019400380cf1e4e02a421f804d26c600f2026c43f029201e41e4403980ca001c0678039030e00fc9b18f27015210fc01ec037035d00e602a8065019e14cc02d8015004602a421f800700720b940a5403980ca033c299805b002a008c054843f000e01d49b180370271008e1f894330a5d001e29980cf0026048c18d83790072001c02780230a022c0201cc53300ba013403380bb09ee004c067812306f2069407180a9087e10cc0b7803d00d2064c01c80b1023501a67f79103025501362408013019e14cc02e812306f20c6c0ca817b00d2140c020840d22421e0408c83990011010605d84f70026033c0d280e3002a01340c3803f007a032409d813d056208c40d1818f1fde19b4099830d078e00e44cc89f5008101a6299819500d2004c06780bb09ee036c57d82dd009226b40be8d9503120a6c7f740698a6602ec27b8013019e048c1bc831b034a35a4281850115f600540c3803d027604f424381a31fde062201bc1e9006e03da022c4ef008a1552030c185060e4212029c3792246022a024c04900a5017e9eb8cde80a7014c306934c80b304d477140538c1a02cc024c60b03b1010e07d8046800b001402e402d805a3092001c345000500f611b800280770a4c0014035851e000a014c28d0005008e0a78029009d004e0aa802301762f54009402d8a02309a009c0230176060c623801306a6000c07980230326012400281950176047c06e80350152117c235846306de00b41588a4500e23f8417388f100d604fc021403581e612d4011c01301e6038407885490a96008c793815502a6007c0b28179208d008e00980e1015200d40118154806b000c06e80f301c202a401a8013024a06e417e803b044a00c41a981fb0a9605340fb85b1043a0574113819f031500ee66d803799be066c66c402383060d4a00ec19b1b15004e00180f3009201e400180f30092008c00e855b096a004c30393f91ed23fc40534013800603cc01184b500920374a2c85f90e8640844d7801304be154a011d27f003b03cc05d854b29c5006e7b48068800f072402c8186800b040400280030036119c14a810e800b006c0678037000a038c011803b08fe4f5c003801d017600f42b0401d8036033c01b800506a6274c089801d27ae368c00384f9023900ee01b801b019e00144e9835300a60c94230801d0062049c00d80cf006e00149eb8007017600f43f28922806f02a4011c0030036118c196823d051a043a002c01b019e408400290ff018e4a9a002c0030332006c0ce855d02b240844d792ed1b46098c3a18037175e3f242fc915b0076033c2268007050a073406c8b8f0222082c1738537201a044c7e9800501720434051812f00c20dac04b8d010046017c37686ff017e33d2030c007287601060378d8c80771d0c00d80cf2876026c0d3803b0322072c87f90210aba17cc08890b48037001c00d84b4807b001c05d80e5287600f4498883b0b9a02da01ec07d1999006e03f807b0042001ca1d8433087e10ec01e804100c2006a01ec00300f610ec21f843300fe0084a1d80e30102048407a803d0e2a078c0bb80388103000c003943b0526006e01c809b0326006c0c0820080ff000c03d80e300fe10cc21d811b0162021c047804d051a00f203fc007096901f6003818080f7000c054816100f6038c150828d073901ee31683f1022d00f6003803c80f3038c810874328b202c2030c0030526078c07a405d8092000a01ec085021d00760d880b8800701f4076800300c205a4235801c803f010c03f401d86ee0de400e809d0211003e45082d5055601ac49f400b80d60aaa001c0610122020401e8003001639140ab91030f6d002e0408091007a000c0ab800b039e410c3ec86032206242c0079365028d003e0ab890b025e09e40768147216e43941ba812321fa4744007400b810200f4001815707ba07cc0f8809f003e3ff400540039aba01e46998173208a3554001816a807b020401e807b1326040c02e403d807a024203dc10300f6017604884f90106024c77a87db03e61d7c0f89161013e355400f8375028a051c02e83cd031d024e0c1809b05f501ee03d899880f3024c04c8079048e1f7c6154099933230dc0ef8b56812703fc05e81671331024603080ed0122033c0498dc9087e0ddc0a34093810202ec2274091810202ec59a81ae810303b407c8045036e024407c800701020de47d08d54810303b402280810126230497d809101f2026484b8e9f057e071a04cc0ed008a02040038b351aaa3e3c0d4409381da011404080e519a902460768045010203940038cd5035a230416f80c31152011a040c081012203b402280f9036e032a048cd5d01da011407c8131036e0de487288b9013e02748bf810505f50206040800702fe3552040c007010501ee1238d5c80f302846ae400381fe000a032c0e9032e03b2001c00302c62d62027cd8b1afe02646c7402989fe141c58b400d9aba01e46ae8095019e0124006819719b610fc21a843d01a2085c01680650cda0314077925d1102)))) (q (q (ReplayFast.packedGroup 4 0x1246ca4019800e002400e816d0032011c15680d70936030c12c824700c100660038005003a05b400d8ef7048e0062011ce550216432a00dc007000a002400e816d01aa007c57980a500ce126c12c806107fe2b8c27c80770346006a00fc00700320074123816c803b009400380470012035c0bc81508013001c0af8025001202bc000801d005e001c00f805f00450076003816d048e0252004c15f004e227407e801d0012064c68b4009800e04dc0af80090049009e1668007030a05b409b815f004a2614004c259004e007400491e5031a007c1a9837301510096762809b002a3b1404d801d1c89005604680af04aa0052011c007008e35dc0c18024803f001c013933101c9007612c801581fa3542006c007008d002600380fd1aa2009c04d818301c9001e002800700ba038c067800900b60054006804501d20074054843f0046007c611817511d601d2011c0e301d202a421f8045019e061c9b1801f806e234200ec01500b6033c7938023007d0036004805d01c6033c0a180e9032a0224020400980ba038c0678009002600740a18d5b02460de4006401d800e13f40a7816c80130114004400d9b2600746bf400982da001e02a806509ee033c29980391ab600f400380d5087e003400f80ff02820f4401680ad1b25001e004805d09ee) (ReplayFast.packedGroup 3 0x142008c559002e012409a8571219a1652002c0090156000c0098007015e02ac62380b50b7617f4023800500221da43c9909b01a6060c06181af01ca035c66f4005800e011c07480df01b6014c0024013800e010a008c007008e12047e3800b01864f840d7400982ae000a002c07300b1000e0d780050006002400f8010801300245944011800a01b2004c6b30165000e0038009000a00740b6805d01c600645948aef0166266424d8023030a2bf407480130022000c0968b1b0ab6342c014803b06e1000e00e800900ba006400980d5000500460028b2902da2c8400890110056015a009c0051652004c0c48b210022)) (q (ReplayFast.packedGroup 2 0x4b401987250181002e62381a100160124341805d035e038c000812d0606003407d815b29ca004485587950e0e1d343e8876b022a06cc3608fc7085203ac1af84fd00c6003a005c0070092156409691250fa21e3c0218570800b002c4a64001800a000405581570166026c00a4001815e000400281710ada) (q (ReplayFast.packedGroup 1 0xc82f80008007000c003943b188e04b40058af3164a03ec2ac800d035e056c418800728762bcc7e393e100090036003943b00162bcc07d80011436) (ReplayFast.packedGroup 0 0x210012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31764 : (runProg 6 (evenMask 217) (s31764,get4 s31764 0) p31764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h68 h76 h84 h90 h93 h100 h104 h116 h117 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31764 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5193 u26 26) u90 90),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z2047,(R Z5684 u100 100),Z2047,Z2047⟩,⟨(R u126 Z2812 126),Z7091,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z298,Z4562,Z298,Z298⟩,⟨(R u121 Z1277 121),(R (R Z5318 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R (R Z5954 u4 4) u68 68),Z2242,Z2242⟩,⟨(R u57 Z3022 57),(R Z7626 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4866 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u30 Z1608 30),(R (R Z5389 u26 26) u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2404,(R (R (R Z6777 u4 4) u68 68) u116 116),Z2404,Z2404⟩,Z3427⟩,⟨⟨Z774,(R Z5071 u84 84),Z774,Z774⟩,⟨Z1821,(R Z5516 u93 93),Z1821,Z1821⟩,⟨(R Z2608 u116 116),(R (R (R Z6867 u4 4) u68 68) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4249,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,Z5211,Z1115,Z1115⟩,⟨(R u121 Z2128 121),Z5712,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2860,(R (R Z7255 u28 28) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1379,Z1379⟩,⟨Z2258,(R (R Z6562 u28 28) u116 116),Z2258,Z2258⟩,⟨(R u121 Z3060 121),(R Z7738 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z629,(R Z4895 u76 76),Z629,Z629⟩,⟨(R u65 Z1689 65),(R (R Z5409 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2443,(R (R Z6797 u4 4) u68 68),Z2443,Z2443⟩,Z3505⟩,⟨⟨Z808,(R Z5089 u84 84),Z808,Z808⟩,⟨(R Z1897 u53 53),(R Z5571 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2656,Z6904,Z2656,Z2656⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4283 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5248 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,Z5759,Z2180,Z2180⟩,⟨(R (R Z2902 u54 54) u64 64),Z7309,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1450 30),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2310,(R (R Z6724 u4 4) u68 68),Z2310,Z2310⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7766 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z683,(R (R Z4944 u26 26) u90 90),Z683,Z683⟩,⟨Z1730,Z5436,Z1730,Z1730⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6822 u4 4) u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3633⟩,⟨⟨(R u65 Z856 65),(R (R Z5128 u84 84) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5614,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2673,(R Z6957 u116 116),Z2673,Z2673⟩,Z3862⟩⟩,⟨⟨⟨Z269,Z4342,Z269,Z269⟩,⟨Z1210,Z5276,Z1210,Z1210⟩,⟨Z2219,Z5818,Z2219,Z2219⟩,⟨(R u121 Z2952 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4814 u76 76) u93 93) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1564,(R (R Z5371 u26 26) u90 90),Z1564,Z1564⟩,⟨(R Z2345 u125 125),(R (R Z6749 u4 4) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,(R Z7826 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),(R Z4993 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,Z5474,Z1767,Z1767⟩,⟨(R u121 Z2542 121),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨Z938,(R Z5154 u84 84),Z938,Z938⟩,⟨(R u7 Z1986 7),(R Z5664 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2749 117),Z7060,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4131 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),(R (R Z5197 u26 26) u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2086 57),(R Z5688 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2818 126),(R (R Z7165 u104 104) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4602,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R (R Z5322 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2246,(R (R Z5986 u4 4) u68 68),Z2246,Z2246⟩,⟨(R u57 Z3032 57),(R Z7665 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z545,(R Z4871 u76 76),Z545,Z545⟩,⟨Z1637,(R (R Z5394 u26 26) u90 90),Z1637,Z1637⟩,⟨Z2423,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2423,Z2423⟩,Z3434⟩,⟨⟨Z780,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z780,Z780⟩,⟨Z1829,(R (R Z5523 u93 93) u100 100),Z1829,Z1829⟩,⟨Z2613,(R (R (R Z6874 u4 4) u68 68) u104 104),Z2613,Z2613⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1124 u94 94),Z5221,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5725,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u117 Z2865 117),(R Z7276 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4744 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,(R (R (R Z5340 u26 26) u90 90) u100 100),Z1389,Z1389⟩,⟨Z2262,(R Z6666 u116 116),Z2262,Z2262⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7746 u28 28) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4916 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1698 65),(R (R Z5416 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2449,(R (R Z6802 u4 4) u68 68),Z2449,Z2449⟩,Z3512⟩,⟨⟨(R u1 Z814 1),(R Z5101 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1905 117),(R Z5588 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2660 u116 116),Z6924,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3829⟩⟩,⟨⟨⟨Z194,(R (R Z4292 u26 26) u90 90),Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z5252 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,Z5772,Z2187,Z2187⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7392,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R (R (R Z5357 u26 26) u90 90) u100 100),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6731 u4 4) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3254,Z7781,Z3254,Z3254⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4949 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1746,(R Z5444 u100 100),Z1746,Z1746⟩,⟨Z2487,(R (R Z6831 u4 4) u68 68),Z2487,Z2487⟩,Z3649⟩,⟨⟨Z897,(R (R Z5135 u84 84) u100 100),Z897,Z897⟩,⟨Z1957,Z5644,Z1957,Z1957⟩,⟨Z2677,(R Z6990 u116 116),Z2677,Z2677⟩,Z3868⟩⟩,⟨⟨⟨Z285,(R Z4419 u93 93),Z285,Z285⟩,⟨Z1223,Z5297,Z1223,Z1223⟩,⟨Z2223,Z5838,Z2223,Z2223⟩,⟨(R u121 Z2957 121),(R Z7590 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4839 u76 76) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1586,(R (R Z5375 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u126 Z2380 126),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,(R Z7845 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),(R Z4997 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,Z5481,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6853 u4 4) u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3712⟩,⟨⟨Z954,(R Z5163 u84 84),Z954,Z954⟩,⟨(R u7 Z1997 7),(R Z5669 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2761 117),Z7068,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4162 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R (R Z5201 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R Z5693 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2833,Z7203,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z325 71),Z4654,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,(R (R (R Z5327 u26 26) u90 90) u93 93),Z1370,Z1370⟩,⟨Z2250,(R (R (R Z6010 u4 4) u68 68) u104 104),Z2250,Z2250⟩,⟨(R u121 Z3046 121),(R Z7693 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z559,(R Z4882 u76 76),Z559,Z559⟩,⟨(R Z1653 u94 94),(R (R Z5398 u26 26) u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2431,(R (R (R Z6788 u4 4) u68 68) u104 104),Z2431,Z2431⟩,Z3445⟩,⟨⟨Z794,(R (R (R Z5080 u26 26) u84 84) u90 90),Z794,Z794⟩,⟨Z1839,(R (R Z5527 u93 93) u100 100),Z1839,Z1839⟩,⟨Z2630,(R (R (R Z6879 u4 4) u68 68) u116 116),Z2630,Z2630⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5232 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2163,Z5738,Z2163,Z2163⟩,⟨Z2876,Z7293,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1393,(R (R Z5344 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2280,(R (R Z6715 u4 4) u68 68),Z2280,Z2280⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7753 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z653,Z4935,Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z5421 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2453,(R (R Z6807 u4 4) u68 68),Z2453,Z2453⟩,Z3550⟩,⟨⟨(R u65 Z840 65),(R (R Z5113 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z5596 u100 100),Z1919,Z1919⟩,⟨(R Z2664 u116 116),Z6932,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4305 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z5259,Z1182,Z1182⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7489,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2325,(R (R Z6735 u4 4) u68 68),Z2325,Z2325⟩,⟨(R (R Z3258 u125 125) u128 128),Z7799,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4967 u93 93) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1758,(R Z5452 u100 100),Z1758,Z1758⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R (R Z6837 u4 4) u68 68) u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3656⟩,⟨⟨(R Z913 u84 84),(R Z5142 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1972 u104 104),(R Z5655 u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2681,(R (R Z6999 u28 28) u116 116),Z2681,Z2681⟩,Z3882⟩⟩,⟨⟨⟨Z290,Z4450,Z290,Z290⟩,⟨(R Z1230 u84 84),Z5310,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2230,Z5846,Z2230,Z2230⟩,⟨(R (R u121 Z2964 121) u125 125),Z7598,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z500,(R (R Z4844 u76 76) u100 100),Z500,Z500⟩,⟨Z1598,(R (R Z5380 u26 26) u90 90),Z1598,Z1598⟩,⟨(R u126 Z2388 126),(R (R Z6760 u4 4) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3384⟩,⟨⟨(R u71 Z746 71),Z5040,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1808,Z5491,Z1808,Z1808⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R (R Z6858 u4 4) u68 68) u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R Z967 u84 84),(R Z5175 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5673 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7074,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4191 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5206 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z5699 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2854 117),(R Z7222 u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4698,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,(R (R (R Z5331 u26 26) u90 90) u93 93),Z1375,Z1375⟩,⟨Z2254,(R Z6362 u28 28),Z2254,Z2254⟩,⟨(R u121 Z3056 121),(R (R Z7725 u104 104) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z599,(R Z4887 u76 76),Z599,Z599⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5403 u26 26) u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2438,(R (R Z6793 u4 4) u68 68),Z2438,Z2438⟩,Z3489⟩,⟨⟨Z804,(R (R (R Z5085 u26 26) u84 84) u90 90),Z804,Z804⟩,⟨Z1871,(R Z5541 u93 93),Z1871,Z1871⟩,⟨Z2637,(R Z6891 u28 28),Z2637,Z2637⟩,Z3784⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4272 u26 26) u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1146 7),Z5239,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z5750,Z2171,Z2171⟩,⟨Z2888,Z7300,Z2888,Z2888⟩⟩,⟨⟨Z387,(R (R (R Z4768 u26 26) u76 76) u90 90),Z387,Z387⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5349 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6719 u4 4) u68 68),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u126 Z3205 126),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1723,(R Z5429 u93 93),Z1723,Z1723⟩,⟨Z2463,(R (R Z6814 u4 4) u68 68),Z2463,Z2463⟩,Z3611⟩,⟨⟨(R u65 Z849 65),(R Z5120 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z5602,Z1931,Z1931⟩,⟨Z2669,Z6939,Z2669,Z2669⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4311 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1200,Z5266,Z1200,Z1200⟩,⟨Z2210,Z5806,Z2210,Z2210⟩,⟨(R u57 Z2946 57),(R Z7510 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1553,(R (R Z5366 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2336,(R (R Z6741 u4 4) u68 68),Z2336,Z2336⟩,⟨(R Z3263 u125 125),(R Z7813 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),Z4988,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),Z5463,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2509 57),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨Z917,(R Z5149 u84 84),Z917,Z917⟩,⟨(R Z1976 u104 104),(R Z5660 u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2685,Z7054,Z2685,Z2685⟩,Z3947⟩⟩,⟨⟨⟨Z294,(R Z4494 u100 100),Z294,Z294⟩,⟨(R Z1234 u84 84),(R (R Z5314 u26 26) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2238,Z5856,Z2238,Z2238⟩,⟨Z3018,(R Z7613 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z4852 u76 76),Z519,Z519⟩,⟨(R Z1603 u93 93),(R (R Z5384 u26 26) u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2394 126),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3412⟩,⟨⟨Z754,(R (R (R Z5057 u26 26) u84 84) u90 90),Z754,Z754⟩,⟨(R Z1816 u100 100),Z5500,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2593,(R (R Z6863 u4 4) u68 68),Z2593,Z2593⟩,Z3735⟩,⟨⟨Z974,(R Z5181 u84 84),Z974,Z974⟩,⟨Z2036,(R Z5679 u100 100),Z2036,Z2036⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7082,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2048,(R Z5685 u100 100),Z2048,Z2048⟩,⟨(R u126 Z2813 126),(R Z7133 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4582,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5319 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2243,(R (R Z5970 u4 4) u68 68),Z2243,Z2243⟩,⟨(R u57 Z3029 57),(R Z7628 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4868 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u30 Z1609 30),(R (R Z5390 u26 26) u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2407,(R (R Z6779 u4 4) u68 68),Z2407,Z2407⟩,Z3428⟩,⟨⟨Z776,(R (R (R Z5073 u26 26) u84 84) u90 90),Z776,Z776⟩,⟨Z1823,(R Z5518 u93 93),Z1823,Z1823⟩,⟨(R Z2610 u116 116),(R (R Z6868 u4 4) u68 68),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4254 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,Z5215,Z1118,Z1118⟩,⟨Z2131,Z5714,Z2131,Z2131⟩,⟨(R u117 Z2862 117),Z7268,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z334,(R Z4736 u76 76),Z334,Z334⟩,⟨Z1381,(R (R (R Z5337 u26 26) u90 90) u93 93),Z1381,Z1381⟩,⟨Z2259,(R Z6594 u116 116),Z2259,Z2259⟩,⟨Z3071,(R (R Z7739 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z632,(R (R (R Z4905 u26 26) u84 84) u90 90),Z632,Z632⟩,⟨(R u65 Z1692 65),(R (R Z5410 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2444,(R (R Z6798 u4 4) u68 68),Z2444,Z2444⟩,Z3508⟩,⟨⟨(R Z809 u76 76),(R Z5095 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1899,(R Z5572 u93 93),Z1899,Z1899⟩,⟨Z2657,Z6918,Z2657,Z2657⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4284 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5249 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,Z5762,Z2183,Z2183⟩,⟨(R Z2903 u64 64),(R Z7358 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1453 30),(R (R (R Z5354 u26 26) u90 90) u100 100),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2313,(R (R Z6725 u4 4) u68 68),Z2313,Z2313⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7768 u28 28) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z689,(R (R Z4945 u26 26) u90 90),Z689,Z689⟩,⟨Z1734,Z5438,Z1734,Z1734⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z6824 u4 4) u68 68) u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3644⟩,⟨⟨Z864,(R (R Z5130 u84 84) u100 100),Z864,Z864⟩,⟨(R (R Z1950 u46 46) u54 54),Z5615,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2674,(R Z6972 u28 28),Z2674,Z2674⟩,Z3863⟩⟩,⟨⟨⟨Z270,Z4362,Z270,Z270⟩,⟨Z1212,Z5293,Z1212,Z1212⟩,⟨Z2220,Z5827,Z2220,Z2220⟩,⟨(R u121 Z2953 121),(R Z7544 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4829 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1566,(R (R Z5372 u26 26) u90 90),Z1566,Z1566⟩,⟨(R Z2346 u125 125),(R (R Z6750 u4 4) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,(R Z7828 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),(R Z4994 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,Z5475,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R (R Z6846 u4 4) u28 28) u68 68) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3707⟩,⟨⟨Z940,(R Z5155 u84 84),Z940,Z940⟩,⟨(R u7 Z1987 7),(R Z5665 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2755 117),Z7061,(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4138 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z5198 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z5690 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2825,Z7167,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4610,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R (R Z5324 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2247,Z2247⟩,⟨(R u57 Z3033 57),(R (R Z7680 u104 104) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z547,(R Z4874 u76 76),Z547,Z547⟩,⟨Z1638,(R (R Z5395 u26 26) u90 90),Z1638,Z1638⟩,⟨Z2426,(R (R Z6784 u4 4) u68 68),Z2426,Z2426⟩,Z3436⟩,⟨⟨Z782,(R (R (R Z5077 u26 26) u84 84) u90 90),Z782,Z782⟩,⟨Z1830,(R (R Z5524 u93 93) u100 100),Z1830,Z1830⟩,⟨Z2619,(R (R (R Z6875 u4 4) u68 68) u104 104),Z2619,Z2619⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),(R Z5222 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5733,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u117 Z2866 117),(R (R Z7285 u104 104) u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4745 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1390,(R (R Z5341 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2269,(R Z6694 u116 116),Z2269,Z2269⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7750 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4919 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1700 65),(R (R Z5417 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2450,(R (R Z6803 u4 4) u68 68),Z2450,Z2450⟩,Z3515⟩,⟨⟨(R u1 Z823 1),(R (R Z5102 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1909 117),(R Z5591 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2661 u116 116),Z6925,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4294 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5253 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2188,Z5780,Z2188,Z2188⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7451 u28 28) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R (R (R Z5358 u26 26) u90 90) u100 100),Z1464,Z1464⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6732 u4 4) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3255,(R Z7787 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4950 u26 26) u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1755,(R Z5445 u100 100),Z1755,Z1755⟩,⟨Z2493,(R (R Z6832 u4 4) u68 68),Z2493,Z2493⟩,Z3651⟩,⟨⟨Z909,(R (R Z5136 u84 84) u100 100),Z909,Z909⟩,⟨Z1968,Z5646,Z1968,Z1968⟩,⟨Z2678,(R Z6993 u28 28),Z2678,Z2678⟩,Z3875⟩⟩,⟨⟨⟨Z287,(R Z4422 u100 100),Z287,Z287⟩,⟨Z1224,Z5302,Z1224,Z1224⟩,⟨Z2224,Z5842,Z2224,Z2224⟩,⟨(R u121 Z2961 121),(R Z7594 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R (R Z4840 u76 76) u100 100),Z493,Z493⟩,⟨Z1588,(R (R Z5376 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u126 Z2382 126),(R (R Z6756 u4 4) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,(R (R Z7848 u104 104) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),(R Z4999 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,Z5482,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6854 u4 4) u68 68) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3713⟩,⟨⟨Z958,(R Z5165 u84 84),Z958,Z958⟩,⟨(R u71 Z2016 71),(R Z5670 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2764 117),Z7069,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4163 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1087 30),(R (R Z5202 u26 26) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2115 121),(R Z5695 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2851 u53 53),Z7204,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z326 71),Z4662,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z1372,Z1372⟩,⟨Z2251,(R (R (R Z6022 u4 4) u68 68) u116 116),Z2251,Z2251⟩,⟨(R u121 Z3047 121),(R (R Z7695 u28 28) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4883 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5400 u26 26) u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2433,(R (R Z6789 u4 4) u68 68),Z2433,Z2433⟩,Z3469⟩,⟨⟨Z798,(R (R (R Z5081 u26 26) u84 84) u90 90),Z798,Z798⟩,⟨(R Z1840 u4 4),(R (R Z5529 u93 93) u100 100),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2632,(R (R (R Z6881 u4 4) u68 68) u116 116),Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5234 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,Z5741,Z2164,Z2164⟩,⟨Z2878,(R Z7297 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4755 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R (R Z5345 u26 26) u90 90),Z1427,Z1427⟩,⟨(R Z2289 u100 100),(R (R Z6716 u4 4) u68 68),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3120 u128 128),(R (R Z7754 u28 28) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z654,(R (R Z4937 u26 26) u90 90),Z654,Z654⟩,⟨Z1706,(R Z5424 u93 93),Z1706,Z1706⟩,⟨Z2454,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2454,Z2454⟩,Z3572⟩,⟨⟨(R u65 Z843 65),(R (R Z5114 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z5597 u100 100),Z1924,Z1924⟩,⟨Z2665,(R Z6936 u28 28),Z2665,Z2665⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,Z5261,Z1193,Z1193⟩,⟨Z2204,Z5797,Z2204,Z2204⟩,⟨(R u57 Z2939 57),(R Z7499 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R (R (R Z4793 u26 26) u76 76) u90 90),Z436,Z436⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5363 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2326,(R (R Z6737 u4 4) u68 68),Z2326,Z2326⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7801 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4976 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1759 u100 100),(R Z5453 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z6838 u4 4) u68 68),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3658⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5145 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1973 u104 104),(R Z5656 u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2682,(R Z7020 u116 116),Z2682,Z2682⟩,Z3883⟩⟩,⟨⟨⟨Z291,(R Z4474 u100 100),Z291,Z291⟩,⟨(R Z1231 u84 84),Z5311,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2232,Z5850,Z2232,Z2232⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7603 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z503,(R (R Z4846 u76 76) u100 100),Z503,Z503⟩,⟨(R Z1600 u93 93),(R (R Z5381 u26 26) u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2390 126),(R (R Z6761 u4 4) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3385⟩,⟨⟨(R u71 Z748 71),Z5042,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u100 100),Z5492,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6859 u4 4) u68 68),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R Z968 u84 84),(R Z5176 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5674 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7075,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4192 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R Z5207 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z5700 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2855 117),Z7223,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4702,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R (R (R Z5332 u26 26) u90 90) u93 93),Z1376,Z1376⟩,⟨Z2255,(R (R Z6550 u28 28) u104 104),Z2255,Z2255⟩,⟨(R u121 Z3057 121),(R Z7728 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z609,(R Z4888 u76 76),Z609,Z609⟩,⟨Z1659,(R (R Z5405 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2439,(R (R Z6794 u4 4) u68 68),Z2439,Z2439⟩,Z3500⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1873,(R Z5544 u93 93),Z1873,Z1873⟩,⟨Z2651,Z6892,Z2651,Z2651⟩,Z3787⟩⟩,⟨⟨⟨Z88,(R (R Z4274 u26 26) u90 90),Z88,Z88⟩,⟨(R u7 Z1148 7),Z5240,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z5753,Z2173,Z2173⟩,⟨Z2897,(R Z7302 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4772 u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5350 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z6720 u4 4) u68 68),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u126 Z3207 126),(R Z7763 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z679,(R (R Z4941 u26 26) u90 90),Z679,Z679⟩,⟨Z1724,Z5432,Z1724,Z1724⟩,⟨Z2472,(R (R Z6815 u4 4) u68 68),Z2472,Z2472⟩,Z3613⟩,⟨⟨(R u65 Z851 65),(R Z5122 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z5607,Z1937,Z1937⟩,⟨Z2670,(R Z6941 u104 104),Z2670,Z2670⟩,Z3859⟩⟩,⟨⟨⟨Z247,(R Z4314 u93 93),Z247,Z247⟩,⟨Z1201,Z5267,Z1201,Z1201⟩,⟨Z2212,Z5808,Z2212,Z2212⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7512 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z462,(R (R (R Z4798 u26 26) u76 76) u90 90),Z462,Z462⟩,⟨Z1554,(R (R Z5367 u26 26) u90 90),Z1554,Z1554⟩,⟨Z2339,(R (R (R Z6743 u4 4) u68 68) u104 104),Z2339,Z2339⟩,⟨Z3319,(R Z7815 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4989,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,Z5464,Z1763,Z1763⟩,⟨(R u121 Z2535 121),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨Z919,(R Z5150 u84 84),Z919,Z919⟩,⟨Z1977,(R Z5661 u100 100),Z1977,Z1977⟩,⟨Z2686,Z7055,Z2686,Z2686⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z295,(R Z4511 u100 100),Z295,Z295⟩,⟨Z1235,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1235,Z1235⟩,⟨Z2239,Z5860,Z2239,Z2239⟩,⟨(R u57 Z3019 57),Z7615,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z531,(R Z4856 u76 76),Z531,Z531⟩,⟨Z1604,(R (R Z5385 u26 26) u90 90),Z1604,Z1604⟩,⟨Z2396,(R (R Z6771 u4 4) u68 68),Z2396,Z2396⟩,Z3415⟩,⟨⟨Z758,(R (R Z5059 u84 84) u93 93),Z758,Z758⟩,⟨Z1817,Z5502,Z1817,Z1817⟩,⟨Z2596,(R (R (R Z6864 u4 4) u68 68) u104 104),Z2596,Z2596⟩,Z3737⟩,⟨⟨Z977,(R Z5184 u84 84),Z977,Z977⟩,⟨Z2041,(R Z5680 u100 100),Z2041,Z2041⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7087,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R (R Z4058 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1056 117),(R (R Z5195 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2052,(R Z5686 u100 100),Z2052,Z2052⟩,⟨(R u126 Z2815 126),(R (R Z7135 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4594,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R (R Z5320 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2244,(R (R Z5974 u4 4) u68 68),Z2244,Z2244⟩,⟨(R u57 Z3030 57),(R Z7633 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4869 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u30 Z1620 30),(R (R Z5391 u26 26) u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2409,(R (R Z6780 u4 4) u68 68),Z2409,Z2409⟩,Z3430⟩,⟨⟨Z777,(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z777,Z777⟩,⟨Z1824,(R (R Z5521 u93 93) u100 100),Z1824,Z1824⟩,⟨Z2611,(R (R (R Z6869 u4 4) u68 68) u104 104),Z2611,Z2611⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4255 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,Z5217,Z1121,Z1121⟩,⟨Z2136,Z5718,Z2136,Z2136⟩,⟨(R u117 Z2863 117),(R Z7270 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4739 u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1384,Z1384⟩,⟨Z2260,Z6614,Z2260,Z2260⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7742 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4908 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5411 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2446,(R (R Z6799 u4 4) u68 68),Z2446,Z2446⟩,Z3509⟩,⟨⟨(R Z810 u76 76),(R Z5096 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u117 Z1900 117),(R Z5580 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2658,(R Z6922 u28 28),Z2658,Z2658⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4288 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5250 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,Z5765,Z2185,Z2185⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7375 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1455 30),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z6726 u4 4) u68 68) u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7774 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z691,(R (R Z4946 u26 26) u90 90),Z691,Z691⟩,⟨Z1743,Z5442,Z1743,Z1743⟩,⟨Z2481,(R (R (R Z6827 u4 4) u68 68) u116 116),Z2481,Z2481⟩,Z3645⟩,⟨⟨Z877,(R (R Z5132 u84 84) u100 100),Z877,Z877⟩,⟨Z1955,Z5636,Z1955,Z1955⟩,⟨Z2675,(R Z6980 u116 116),Z2675,Z2675⟩,Z3864⟩⟩,⟨⟨⟨Z271,Z4366,Z271,Z271⟩,⟨Z1217,Z5295,Z1217,Z1217⟩,⟨Z2221,Z5830,Z2221,Z2221⟩,⟨(R u121 Z2955 121),(R (R Z7559 u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4836 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1578,(R (R Z5373 u26 26) u90 90),Z1578,Z1578⟩,⟨(R Z2347 u125 125),(R (R Z6751 u4 4) u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3339,(R (R Z7835 u104 104) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z733 71),(R Z4995 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,Z5476,Z1773,Z1773⟩,⟨(R u121 Z2547 121),(R (R Z6849 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z942,(R Z5158 u84 84),Z942,Z942⟩,⟨(R u7 Z1990 7),(R Z5666 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2757 117),(R Z7063 u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4142 u84 84) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R (R Z5199 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z5691 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2830,(R Z7168 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z322 71),Z4614,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1368,(R (R Z5325 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2248,(R (R Z5998 u4 4) u68 68),Z2248,Z2248⟩,⟨(R u57 Z3034 57),(R Z7683 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z550,(R Z4875 u76 76),Z550,Z550⟩,⟨Z1640,(R (R Z5396 u26 26) u90 90),Z1640,Z1640⟩,⟨Z2428,(R (R Z6785 u4 4) u68 68),Z2428,Z2428⟩,Z3439⟩,⟨⟨Z787,(R (R (R Z5078 u26 26) u84 84) u90 90),Z787,Z787⟩,⟨Z1832,(R (R Z5525 u93 93) u100 100),Z1832,Z1832⟩,⟨Z2620,(R (R (R (R Z6876 u4 4) u68 68) u104 104) u116 116),Z2620,Z2620⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4261 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u94 94),(R Z5224 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5736,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2868,Z7287,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z343 7),(R Z4746 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1391,(R (R Z5342 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2271,(R Z6702 u116 116),Z2271,Z2271⟩,⟨Z3107,(R Z7751 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4921 u26 26) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1701 65),(R (R Z5419 u93 93) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2451,(R (R (R Z6804 u4 4) u68 68) u116 116),Z2451,Z2451⟩,Z3528⟩,⟨⟨(R u1 Z825 1),(R (R Z5106 u84 84) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1911 117),(R Z5592 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2662 u116 116),(R Z6927 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4295 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5255 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z5790,Z2189,Z2189⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7481 u104 104) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4790 u26 26) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2322,(R (R Z6733 u4 4) u68 68),Z2322,Z2322⟩,⟨Z3256,(R (R Z7789 u104 104) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4951 u26 26) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1756,(R Z5447 u100 100),Z1756,Z1756⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R (R Z6834 u4 4) u68 68) u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3653⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5138 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1969,(R Z5653 u100 100),Z1969,Z1969⟩,⟨Z2679,(R Z6995 u28 28),Z2679,Z2679⟩,Z3880⟩⟩,⟨⟨⟨Z288,Z4434,Z288,Z288⟩,⟨Z1228,Z5304,Z1228,Z1228⟩,⟨Z2225,Z5844,Z2225,Z2225⟩,⟨(R u121 Z2962 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z496,(R (R Z4841 u76 76) u100 100),Z496,Z496⟩,⟨Z1589,(R (R Z5377 u26 26) u90 90),Z1589,Z1589⟩,⟨(R u126 Z2384 126),(R (R Z6757 u4 4) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,(R Z7849 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R Z5001 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1802,Z5486,Z1802,Z1802⟩,⟨Z2560,(R (R Z6856 u4 4) u68 68),Z2560,Z2560⟩,Z3715⟩,⟨⟨(R Z964 u84 84),(R Z5170 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5671 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7072 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4170 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R (R Z5203 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z5696 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2852 117),Z7219,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4666,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1373,Z1373⟩,⟨Z2252,(R Z6286 u116 116),Z2252,Z2252⟩,⟨(R u121 Z3048 121),Z7698,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4884 u76 76),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5401 u26 26) u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2435,(R (R Z6790 u4 4) u68 68),Z2435,Z2435⟩,Z3470⟩,⟨⟨Z799,(R (R (R Z5082 u26 26) u84 84) u90 90),Z799,Z799⟩,⟨(R Z1842 u4 4),(R (R Z5530 u93 93) u100 100),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2634,(R (R (R Z6883 u4 4) u68 68) u116 116),Z2634,Z2634⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5235 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,Z5742,Z2166,Z2166⟩,⟨Z2884,Z7298,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4761 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5346 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z6717 u4 4) u68 68),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7757 u28 28) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z657,(R (R (R Z4938 u26 26) u90 90) u93 93),Z657,Z657⟩,⟨Z1712,(R Z5426 u93 93),Z1712,Z1712⟩,⟨Z2459,(R (R Z6811 u4 4) u68 68),Z2459,Z2459⟩,Z3575⟩,⟨⟨(R u65 Z845 65),(R Z5117 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,Z5598,Z1925,Z1925⟩,⟨Z2667,Z6937,Z2667,Z2667⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4308 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1195,Z5263,Z1195,Z1195⟩,⟨Z2207,Z5800,Z2207,Z2207⟩,⟨(R u57 Z2940 57),(R Z7502 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R (R (R Z4794 u26 26) u76 76) u90 90),Z440,Z440⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5364 u26 26) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2332,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2332,Z2332⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7806 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4977 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u100 100),Z5457,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R (R Z6839 u4 4) u28 28) u68 68),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3661⟩,⟨⟨(R Z915 u90 90),(R Z5146 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1974 u104 104),(R Z5657 u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2683,Z7040,Z2683,Z2683⟩,Z3884⟩⟩,⟨⟨⟨Z292,(R Z4478 u100 100),Z292,Z292⟩,⟨Z1232,Z5312,Z1232,Z1232⟩,⟨Z2236,Z5854,Z2236,Z2236⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7604,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z514,(R (R Z4847 u76 76) u100 100),Z514,Z514⟩,⟨(R Z1601 u93 93),(R (R Z5382 u26 26) u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2391 126),(R (R (R Z6762 u4 4) u68 68) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3386⟩,⟨⟨(R u71 Z749 71),Z5044,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u100 100),Z5493,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6860 u4 4) u68 68),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3724⟩,⟨⟨Z969,(R Z5178 u84 84),Z969,Z969⟩,⟨(R u71 Z2023 71),(R Z5677 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7077 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5208 u93 93),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z5701 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2856,(R Z7253 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z331 71),Z4722,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1377,Z1377⟩,⟨Z2256,(R Z6554 u28 28),Z2256,Z2256⟩,⟨(R u121 Z3058 121),Z7729,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,(R Z4889 u76 76),Z620,Z620⟩,⟨(R u1 Z1663 1),(R (R Z5406 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,(R (R Z6795 u4 4) u68 68),Z2440,Z2440⟩,Z3501⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1876,(R Z5546 u93 93),Z1876,Z1876⟩,⟨Z2652,Z6894,Z2652,Z2652⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4275 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),Z5246,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2175,Z5754,Z2175,Z2175⟩,⟨(R (R Z2899 u54 54) u64 64),Z7303,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4774 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5351 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R (R Z6721 u4 4) u28 28) u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7764 u28 28) u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z680,(R (R Z4942 u26 26) u90 90),Z680,Z680⟩,⟨Z1726,Z5433,Z1726,Z1726⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z6816 u4 4) u68 68) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3618⟩,⟨⟨(R u65 Z853 65),(R Z5126 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5610,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2671,Z6942,Z2671,Z2671⟩,Z3860⟩⟩,⟨⟨⟨Z267,Z4318,Z267,Z267⟩,⟨Z1205,Z5272,Z1205,Z1205⟩,⟨Z2216,Z5810,Z2216,Z2216⟩,⟨(R u121 Z2949 121),Z7515,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z473,(R (R Z4801 u76 76) u100 100),Z473,Z473⟩,⟨Z1557,(R (R Z5368 u26 26) u90 90),Z1557,Z1557⟩,⟨(R Z2342 u125 125),(R (R Z6744 u4 4) u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3326,(R Z7817 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R Z4991 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u100 100),Z5465,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R (R Z6843 u4 4) u28 28) u68 68) u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3677⟩,⟨⟨Z922,(R Z5151 u84 84),Z922,Z922⟩,⟨(R u7 Z1981 7),(R Z5662 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2746 117),(R Z7058 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z296,Z4518,Z296,Z296⟩,⟨(R u57 Z1248 57),(R (R Z5316 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,Z5861,Z2240,Z2240⟩,⟨(R u57 Z3020 57),(R Z7616 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z535,(R Z4859 u76 76),Z535,Z535⟩,⟨(R Z1605 u93 93),(R (R Z5387 u26 26) u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2401,(R (R Z6772 u4 4) u68 68),Z2401,Z2401⟩,Z3422⟩,⟨⟨Z770,(R Z5063 u84 84),Z770,Z770⟩,⟨Z1819,(R Z5510 u93 93),Z1819,Z1819⟩,⟨Z2605,(R (R Z6865 u4 4) u68 68),Z2605,Z2605⟩,Z3756⟩,⟨⟨Z983,(R Z5185 u84 84),Z983,Z983⟩,⟨Z2042,(R Z5681 u100 100),Z2042,Z2042⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7088,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R (R Z4059 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4130 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,(R Z5687 u100 100),Z2083,Z2083⟩,⟨(R u126 Z2816 126),(R Z7163 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4598,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5321 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2245,(R (R Z5978 u4 4) u68 68),Z2245,Z2245⟩,⟨(R u57 Z3031 57),(R Z7641 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4870 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5392 u26 26) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2413,(R (R Z6782 u4 4) u68 68),Z2413,Z2413⟩,Z3433⟩,⟨⟨Z779,(R (R (R Z5075 u26 26) u84 84) u90 90),Z779,Z779⟩,⟨Z1826,(R (R Z5522 u93 93) u100 100),Z1826,Z1826⟩,⟨(R Z2612 u116 116),(R (R (R Z6872 u4 4) u68 68) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4256 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),Z5219,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,Z5724,Z2151,Z2151⟩,⟨(R u117 Z2864 117),Z7274,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4741 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,(R (R (R Z5339 u26 26) u90 90) u93 93),Z1388,Z1388⟩,⟨Z2261,(R Z6622 u116 116),Z2261,Z2261⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7743 u28 28) u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z647,(R Z4914 u84 84),Z647,Z647⟩,⟨(R u65 Z1695 65),(R (R Z5415 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2448,(R (R (R Z6801 u4 4) u68 68) u104 104),Z2448,Z2448⟩,Z3510⟩,⟨⟨Z811,(R Z5097 u84 84),Z811,Z811⟩,⟨(R u117 Z1903 117),(R Z5587 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2659,Z6923,Z2659,Z2659⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4291 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5251 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,Z5768,Z2186,Z2186⟩,⟨Z2908,(R (R Z7390 u104 104) u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1459,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1459,Z1459⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z6729 u4 4) u68 68) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7780 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z693,(R (R Z4947 u26 26) u90 90),Z693,Z693⟩,⟨Z1744,(R Z5443 u100 100),Z1744,Z1744⟩,⟨Z2484,(R (R (R Z6829 u4 4) u28 28) u68 68),Z2484,Z2484⟩,Z3647⟩,⟨⟨(R Z885 u26 26),(R (R Z5133 u84 84) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1956,Z5637,Z1956,Z1956⟩,⟨Z2676,(R Z6982 u28 28),Z2676,Z2676⟩,Z3866⟩⟩,⟨⟨⟨Z284,(R Z4391 u93 93),Z284,Z284⟩,⟨Z1222,Z5296,Z1222,Z1222⟩,⟨Z2222,Z5831,Z2222,Z2222⟩,⟨(R u121 Z2956 121),(R Z7562 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4838 u76 76) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1585,(R (R Z5374 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u126 Z2377 126),(R (R Z6753 u4 4) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R (R Z7844 u104 104) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z736 71),(R Z4996 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1787,Z5479,Z1787,Z1787⟩,⟨(R u121 Z2548 121),(R (R (R Z6851 u4 4) u68 68) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨Z943,(R Z5160 u84 84),Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z5667 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2758 117),Z7064,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4154 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R (R Z5200 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u57 Z2099 57),(R Z5692 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2831,Z7198,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z324 71),Z4650,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,(R (R Z5326 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2249,(R (R Z6002 u4 4) u68 68),Z2249,Z2249⟩,⟨(R u121 Z3045 121),(R (R Z7692 u28 28) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z553,(R Z4876 u76 76),Z553,Z553⟩,⟨Z1649,(R (R Z5397 u26 26) u90 90),Z1649,Z1649⟩,⟨Z2430,(R (R Z6786 u4 4) u68 68),Z2430,Z2430⟩,Z3441⟩,⟨⟨Z788,(R (R (R Z5079 u26 26) u84 84) u90 90),Z788,Z788⟩,⟨Z1835,(R (R Z5526 u93 93) u100 100),Z1835,Z1835⟩,⟨Z2623,(R (R Z6878 u4 4) u68 68),Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4263 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u94 94),(R Z5230 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5737,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2869,(R Z7288 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z344 7),(R Z4749 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1392,(R (R Z5343 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2274,(R (R Z6713 u4 4) u68 68),Z2274,Z2274⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7752 u28 28) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z652,Z4926,Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z5420 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2452,(R (R Z6805 u4 4) u68 68),Z2452,Z2452⟩,Z3530⟩,⟨⟨(R u1 Z827 1),(R (R Z5110 u84 84) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1914 117),(R Z5593 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2663 u116 116),Z6928,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4303 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5257 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z5791,Z2196,Z2196⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7483,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2323,(R (R Z6734 u4 4) u68 68),Z2323,Z2323⟩,⟨Z3257,(R Z7796 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z703 u94 94),Z4964,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1757,(R Z5449 u100 100),Z1757,Z1757⟩,⟨(R Z2503 u128 128),(R (R Z6835 u4 4) u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3654⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5141 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1971 u104 104),(R Z5654 u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2680,(R (R Z6996 u28 28) u104 104),Z2680,Z2680⟩,Z3881⟩⟩,⟨⟨⟨Z289,Z4446,Z289,Z289⟩,⟨(R Z1229 u84 84),Z5306,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2226,Z5845,Z2226,Z2226⟩,⟨(R u121 Z2963 121),(R Z7596 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,(R (R Z4842 u76 76) u100 100),Z499,Z499⟩,⟨Z1597,(R (R Z5379 u26 26) u90 90),Z1597,Z1597⟩,⟨(R u126 Z2386 126),(R (R (R Z6759 u4 4) u68 68) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,(R Z7851 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),Z5014,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,Z5489,Z1805,Z1805⟩,⟨Z2563,(R (R Z6857 u4 4) u68 68),Z2563,Z2563⟩,Z3716⟩,⟨⟨(R Z966 u84 84),(R Z5173 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5672 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7073,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4187 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1099 u54 54),(R (R Z5205 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2119 121),(R Z5697 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2853 117),Z7220,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4671,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1374,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1374,Z1374⟩,⟨Z2253,(R Z6310 u28 28),Z2253,Z2253⟩,⟨(R u121 Z3055 121),(R Z7723 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4886 u76 76),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5402 u26 26) u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2437,(R (R (R Z6791 u4 4) u68 68) u116 116),Z2437,Z2437⟩,Z3471⟩,⟨⟨Z800,(R (R (R Z5083 u26 26) u84 84) u90 90),Z800,Z800⟩,⟨(R Z1844 u4 4),(R Z5537 u93 93),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2635,Z6887,Z2635,Z2635⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4271 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z5237,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2169,Z5744,Z2169,Z2169⟩,⟨Z2885,Z7299,Z2885,Z2885⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4766 u76 76) u84 84),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5347 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2291 u76 76),(R (R Z6718 u4 4) u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3204 126),(R (R Z7759 u28 28) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,(R (R Z4939 u26 26) u90 90),Z663,Z663⟩,⟨Z1717,(R Z5428 u93 93),Z1717,Z1717⟩,⟨Z2461,(R (R (R Z6813 u4 4) u68 68) u104 104),Z2461,Z2461⟩,Z3579⟩,⟨⟨(R u65 Z847 65),(R Z5119 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,Z5601,Z1928,Z1928⟩,⟨Z2668,Z6938,Z2668,Z2668⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4309 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,Z5265,Z1197,Z1197⟩,⟨Z2209,Z5802,Z2209,Z2209⟩,⟨(R u57 Z2945 57),Z7503,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,(R (R (R Z4796 u26 26) u76 76) u90 90),Z453,Z453⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5365 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2334,(R (R Z6740 u4 4) u68 68),Z2334,Z2334⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7810 u104 104) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4979 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),Z5461,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2507,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2507,Z2507⟩,Z3663⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5148 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1975,(R Z5658 u100 100),Z1975,Z1975⟩,⟨Z2684,Z7049,Z2684,Z2684⟩,Z3885⟩⟩,⟨⟨⟨Z293,(R Z4486 u100 100),Z293,Z293⟩,⟨(R Z1233 u84 84),(R (R (R Z5313 u26 26) u90 90) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2237,Z5855,Z2237,Z2237⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7610 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z515,(R (R Z4848 u76 76) u100 100),Z515,Z515⟩,⟨(R Z1602 u93 93),(R (R Z5383 u26 26) u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2393 126),(R (R Z6764 u4 4) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3388⟩,⟨⟨(R u71 Z751 71),Z5048,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u100 100),Z5494,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2592,(R (R (R Z6861 u4 4) u68 68) u116 116),Z2592,Z2592⟩,Z3733⟩,⟨⟨Z971,(R Z5180 u84 84),Z971,Z971⟩,⟨Z2035,(R Z5678 u100 100),Z2035,Z2035⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7078,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4233,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z5209,Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z5705 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2859,(R Z7254 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4733 u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1378,Z1378⟩,⟨Z2257,(R Z6558 u28 28),Z2257,Z2257⟩,⟨(R u121 Z3059 121),(R Z7734 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,(R Z4891 u76 76),Z621,Z621⟩,⟨(R u1 Z1672 1),(R (R Z5407 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2441,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2441,Z2441⟩,Z3503⟩,⟨⟨(R Z807 u76 76),(R (R Z5088 u84 84) u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1894 u53 53),(R Z5548 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2655,Z6897,Z2655,Z2655⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4279 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5247 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z5755,Z2177,Z2177⟩,⟨(R (R Z2900 u54 54) u64 64),Z7308,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4775 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5352 u26 26) u90 90) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R (R Z6723 u4 4) u68 68),Z2295,Z2295⟩,⟨Z3211,(R Z7765 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z682,(R (R Z4943 u26 26) u90 90),Z682,Z682⟩,⟨Z1729,Z5434,Z1729,Z1729⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6818 u4 4) u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3620⟩,⟨⟨(R u65 Z854 65),(R (R Z5127 u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5612,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2672,(R Z6949 u28 28),Z2672,Z2672⟩,Z3861⟩⟩,⟨⟨⟨Z268,Z4334,Z268,Z268⟩,⟨Z1206,Z5274,Z1206,Z1206⟩,⟨Z2217,Z5817,Z2217,Z2217⟩,⟨(R u121 Z2951 121),(R Z7520 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z484,(R Z4806 u76 76),Z484,Z484⟩,⟨Z1560,(R (R Z5370 u26 26) u90 90),Z1560,Z1560⟩,⟨(R Z2344 u125 125),(R (R (R Z6746 u4 4) u68 68) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,(R (R Z7825 u104 104) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R Z4992 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z5466,Z1765,Z1765⟩,⟨(R u121 Z2541 121),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩,⟨⟨Z926,(R Z5152 u84 84),Z926,Z926⟩,⟨(R u7 Z1984 7),(R Z5663 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2748 117),Z7059,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R (R Z3985 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z297,Z4554,Z297,Z297⟩,⟨(R u121 Z1276 121),(R (R Z5317 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,Z5866,Z2241,Z2241⟩,⟨(R u57 Z3021 57),(R (R Z7625 u104 104) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z538,(R Z4861 u76 76),Z538,Z538⟩,⟨Z1606,(R (R Z5388 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2402,(R (R (R Z6774 u4 4) u68 68) u104 104),Z2402,Z2402⟩,Z3425⟩,⟨⟨Z771,(R Z5066 u84 84),Z771,Z771⟩,⟨Z1820,(R Z5514 u93 93),Z1820,Z1820⟩,⟨(R Z2607 u116 116),(R (R Z6866 u4 4) u68 68),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3757⟩,⟨⟨(R Z992 u28 28),(R Z5190 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2044,(R Z5682 u100 100),Z2044,Z2044⟩,⟨(R u126 Z2809 126),(R Z7090 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4060 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31764 ok31764)
