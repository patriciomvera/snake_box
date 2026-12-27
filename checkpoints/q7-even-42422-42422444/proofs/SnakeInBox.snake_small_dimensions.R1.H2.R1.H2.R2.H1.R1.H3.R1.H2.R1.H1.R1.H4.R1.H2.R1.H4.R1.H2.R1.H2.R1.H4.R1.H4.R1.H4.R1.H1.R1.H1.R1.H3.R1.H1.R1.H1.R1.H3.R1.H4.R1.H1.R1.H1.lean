import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s16623 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17047486560) (lf 155653) (lf 155653)) (node (lf 1351104630041640972) (lf 111063962566726) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 122610245066955) (lf 1105931)) (node (node (lf 81000834017446539126980612) (lf 123159933026400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 5033746499) (lf 15369781444) (lf 1008922873824018516)) (node (node (lf 10537312403) (lf 7674701293364533772296) (lf 10537312403) (lf 10537312403)) (lf 114912455598217) (lf 140204243271870) (lf 17047060524)) (node (node (lf 12819095707) (lf 118757322850326) (lf 12819095707) (lf 12819095707)) (lf 123709085573325) (lf 3522871) (lf 1035953265466703924))) (node (node (node (lf 1597587) (lf 8053768256) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 14832738461) (lf 94567060389932)) (node (node (lf 81605370723245044590002182) (lf 108862389141536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 55530505150469) (lf 15973761194) (lf 1080990363466727526)) (node (node (lf 1777801) (lf 5903633720499123699724) (lf 1777801) (lf 1777801)) (lf 1679437) (lf 3211529) (lf 1008926174841929772)) (node (node (lf 15100813469) (lf 104464342564896) (lf 15100813469) (lf 15100813469)) (lf 8265082710607389065360) (lf 3162443) (lf 17047437366))) (node (node (node (lf 13221666949) (lf 1026930674257133640) (lf 13221666949) (lf 13221666949)) (lf 11216124826914795126800) (lf 1144036915530023070) (lf 109960223064118)) (node (node (lf 2214731789) (lf 7969624018563054534664) (lf 2214731789) (lf 2214731789)) (lf 8412634141899923931268) (lf 17114718415) (lf 119857236852764)) (node (node (lf 18143888236557) (lf 122055186694156) (lf 18143888236557) (lf 18143888236557)) (lf 990904631520952460) (lf 3277077) (lf 983092)) (node (node (lf 55528894341157) (lf 7969885243834116915238) (lf 55528894341157) (lf 55528894341157)) (lf 119311307530437) (lf 3342687) (lf 125357748158536))) (node (node (node (lf 1187977) (lf 1080983771564343380) (lf 1187977) (lf 1187977)) (lf 12684992669) (lf 1013431976714764496) (lf 983051)) (node (node (lf 7674638256168252833928) (lf 7305631303900850290696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1035941177416278150) (lf 1859763) (lf 1026940572277702684)) (node (node (lf 1302559) (lf 122055723565076) (lf 1302559) (lf 1302559)) (lf 13893198023) (lf 3244321) (lf 139651667558452)) (node (node (lf 1368229) (lf 118759067680816) (lf 1368229) (lf 1368229)) (lf 53332287348821) (lf 3441009) (lf 14228062292)))) (node (node (node (node (lf 286739) (lf 17047519332) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 118760544075846) (lf 95119232770189) (lf 95119232770189)) (lf 999920078253867162) (lf 126452897726475)) (node (node (lf 95118293049477) (lf 1080989262948466788) (lf 95118293049477) (lf 95118293049477)) (lf 15235326147) (lf 1892455) (lf 14630838358)) (node (node (lf 14295474325) (lf 7674737322161552801800) (lf 14295474325) (lf 14295474325)) (lf 972891882211819656) (lf 3162371) (lf 900814489246040108)) (node (node (lf 14966841503) (lf 7305658335394219212826) (lf 14966841503) (lf 14966841503)) (lf 132506252353743) (lf 3408193) (lf 14227767350))) (node (node (node (lf 1409359877) (lf 125352379449408) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 1576312652513787934) (lf 425995)) (node (node (lf 1433745) (lf 1359910) (lf 1433745) (lf 1433745)) (lf 117111747322053) (lf 13503521126143398363182) (lf 7822194192156302082076)) (node (node (lf 10404098780955983101962) (lf 7305631306099873546252) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1495237412451287052) (lf 3326217) (lf 4295409716)) (node (node (lf 2617548835) (lf 114359947362336) (lf 2617548835) (lf 2617548835)) (lf 8855446076609772716176) (lf 3391821) (lf 13690830912))) (node (node (node (lf 188423) (lf 1008918473160179788) (lf 188423) (lf 188423)) (lf 16174686381) (lf 53332287299617) (lf 13422362635)) (node (node (lf 3288473609) (lf 7674512142180183867400) (lf 3288473609) (lf 3288473609)) (lf 47833655337027) (lf 202317723713616) (lf 10469687324)) (node (node (lf 1279039888305586188) (lf 91269397528596) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 6376005711) (lf 3227927) (lf 14630256692)) (node (node (lf 15369281699) (lf 7674755353052736733222) (lf 15369281699) (lf 15369281699)) (lf 990910679573217476) (lf 3514795) (lf 116561923440716))) (node (node (node (lf 221195) (lf 8855464092651374805076) (lf 221195) (lf 221195)) (lf 35738356211743) (lf 1013430876934635680) (lf 116557292929088)) (node (node (lf 12013707411) (lf 90169080578056) (lf 12013707411) (lf 12013707411)) (lf 48933166964805) (lf 17047675110) (lf 954857684640104492)) (node (node (lf 6375612447) (lf 8191048005539336503318) (lf 6375612447) (lf 6375612447)) (lf 16040714439) (lf 3162407) (lf 1026937269984591924)) (node (node (lf 1351817) (lf 7674737355146901635140) (lf 1351817) (lf 1351817)) (lf 66526963769431) (lf 3375481) (lf 15301640278)))) (node (node (node (node (lf 1138821) (lf 2080888) (lf 1138821) (lf 1138821)) (node (lf 846773498580123812) (lf 118760812511306) (lf 846773498580123812) (lf 846773498580123812)) (lf 14832853205) (lf 954848891969896476)) (node (node (lf 7526974222789667537028) (lf 111059801817096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 15235375299) (lf 135805726941383) (lf 131950455947350)) (node (node (lf 47832447049751) (lf 111059801817096) (lf 47832447049751) (lf 47832447049751)) (lf 1486229663507824650) (lf 3293443) (lf 8265060173910305767468)) (node (node (lf 53330676293649) (lf 7453376403172240179226) (lf 53330676293649) (lf 53330676293649)) (lf 132506252353741) (lf 3547567) (lf 116553870213174))) (node (node (node (lf 2483200005) (lf 8412670170690432434248) (lf 2483200005) (lf 2483200005)) (lf 11745452199) (lf 140202833862863) (lf 9060401204)) (node (node (lf 1433735) (lf 118760544075846) (lf 1433735) (lf 1433735)) (lf 117111478853765) (lf 16175194319) (lf 10469408796)) (node (node (lf 120407060603027) (lf 91268860657676) (lf 120407060603027) (lf 120407060603027)) (lf 114912724082829) (lf 3162383) (lf 524340)) (node (node (lf 15235063971) (lf 108862657576996) (lf 15235063971) (lf 15235063971)) (lf 14698569923) (lf 3342673) (lf 15301640256))) (node (node (node (lf 1237127) (lf 119860458618956) (lf 1237127) (lf 1237127)) (lf 12013813906) (lf 12986944728738332016672) (lf 14228217940)) (node (node (lf 5436219409) (lf 7969669054559328321544) (lf 5436219409) (lf 5436219409)) (lf 56630687883331) (lf 16175186128) (lf 131951865233436)) (node (node (lf 103914654638229) (lf 107762072190996) (lf 103914654638229) (lf 103914654638229)) (lf 7449731147) (lf 3162395) (lf 119860189790260)) (node (node (lf 125905692565637) (lf 122056931524646) (lf 125905692565637) (lf 125905692565637)) (lf 990910679573102740) (lf 3506533) (lf 131955086458956))) (node (node (node (lf 1269899) (lf 1080980466855444564) (lf 1269899) (lf 1269899)) (lf 17047216302) (lf 1892579) (lf 1008916276754251848)) (node (node (lf 14161240211) (lf 91268592222216) (lf 14161240211) (lf 14161240211)) (lf 48933166964745) (lf 25233924184) (lf 954857684640120876)) (node (node (lf 4228112407) (lf 96767089967126) (lf 4228112407) (lf 4228112407)) (lf 53331750395977) (lf 3244337) (lf 125351037157428)) (node (node (lf 11745468587) (lf 111063828348996) (lf 11745468587) (lf 11745468587)) (lf 66526426865737) (lf 3473785) (lf 15034171488)))) (node (node (node (node (lf 1204359) (lf 116554004594752) (lf 1204359) (lf 1204359)) (node (lf 846773498580074636) (lf 130856380121176) (lf 846773498580074636) (lf 846773498580074636)) (lf 15101305037) (lf 94567060111404)) (node (node (lf 385035) (lf 108861046964236) (lf 385035) (lf 385035)) (lf 46734412161093) (lf 1108016365720617126) (lf 1035951068658057312)) (node (node (lf 86871553228934) (lf 8781623031379431981064) (lf 86871553228934) (lf 86871553228934)) (lf 14698520779) (lf 3482023) (lf 8265096202707324796972)) (node (node (lf 10805829789) (lf 90170691190816) (lf 10805829789) (lf 10805829789)) (lf 123709085524113) (lf 3342663) (lf 1080980466318344246))) (node (node (node (lf 10000375941) (lf 1026930672914841672) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 1144037465621479630) (lf 131950455947316)) (node (node (lf 1695919) (lf 5903588682303826657288) (lf 1695919) (lf 1695919)) (lf 125907840311429) (lf 140203907735727) (lf 119857236836380)) (node (node (lf 981871590655615114) (lf 8191246158425383026700) (lf 981871590655615114) (lf 981871590655615114)) (lf 121510062301325) (lf 3326223) (lf 1785908)) (node (node (lf 8338730055520019054755) (lf 7674728331454972461094) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 186922882998292) (lf 3539285) (lf 116561655005256))) (node (node (node (lf 9740205138888510980100) (lf 1026937269984608340) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 34638307581975) (lf 123710025113761) (lf 15033524320)) (node (node (lf 14026940557) (lf 7453178234893030866952) (lf 14026940557) (lf 14026940557)) (lf 127007486189767) (lf 16174940336) (lf 139648446234652)) (node (node (lf 8117414157133615939732) (lf 111060607123476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14027448523) (lf 3440925) (lf 112155958018100)) (node (node (lf 56628540203047) (lf 7969885249331675054128) (lf 56628540203047) (lf 56628540203047)) (lf 52232641372183) (lf 3285391) (lf 14631469140))) (node (node (node (lf 42333143965709) (lf 123153356161110) (lf 42333143965709) (lf 42333143965709)) (lf 175926223028256) (lf 23891583044) (lf 112159246434380)) (node (node (lf 29139004465157) (lf 93467615510536) (lf 29139004465157) (lf 29139004465157)) (lf 48933703852041) (lf 140204310388927) (lf 14631141420)) (node (node (lf 10805829787) (lf 7969885235038023893014) (lf 10805829787) (lf 10805829787)) (lf 53331750363153) (lf 3473717) (lf 131956025983028)) (node (node (lf 1417261) (lf 118760409858116) (lf 1417261) (lf 1417261)) (lf 14564368585) (lf 3219847) (lf 2080986))))) (node (node (node (node (node (lf 286725) (lf 126459138850916) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 7969930297422576746566) (lf 97318390292645) (lf 97318390292645)) (lf 122610245066907) (lf 109960223064075)) (node (node (lf 95118293082253) (lf 1080989269525135460) (lf 95118293082253) (lf 95118293082253)) (lf 13356277955) (lf 15369781412) (lf 1026937272333533268)) (node (node (lf 14295408787) (lf 7969849198544423469064) (lf 14295408787) (lf 14295408787)) (lf 7969930299079227113608) (lf 140204243140798) (lf 119858310676524)) (node (node (lf 14966579355) (lf 122055857782806) (lf 14966579355) (lf 14966579355)) (lf 132505178595533) (lf 3309887) (lf 1080989262411497524))) (node (node (node (lf 1597603) (lf 125358956118080) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 1826911) (lf 119858311258156)) (node (node (lf 1187979) (lf 1310752) (lf 1187979) (lf 1187979)) (lf 125907571876035) (lf 15973564586) (lf 126452897874022)) (node (node (lf 972865490509791368) (lf 82472767504396) (lf 972865490509791368) (lf 972865490509791368)) (lf 44535388872717) (lf 3227913) (lf 1026940573351444524)) (node (node (lf 123705863938193) (lf 107762877497376) (lf 123705863938193) (lf 123705863938193)) (lf 8855378520966094717072) (lf 3195211) (lf 1035951066443415606))) (node (node (node (lf 13221798021) (lf 954875276960628812) (lf 13221798021) (lf 13221798021)) (lf 11879702701) (lf 1843297) (lf 1105984)) (node (node (lf 3288473613) (lf 76974940848136) (lf 3288473613) (lf 3288473613)) (lf 8412670170696942895236) (lf 17114718383) (lf 109961632350236)) (node (node (lf 15944730714125) (lf 82473304375316) (lf 15944730714125) (lf 15944730714125)) (lf 990906280989720716) (lf 3293461) (lf 2080820)) (node (node (lf 55528894275589) (lf 8191246172719034187814) (lf 55528894275589) (lf 55528894275589)) (lf 121510599237829) (lf 3408225) (lf 131954818023496))) (node (node (node (lf 1646729) (lf 119860995489876) (lf 1646729) (lf 1646729)) (lf 12684984476) (lf 1013431976714764448) (lf 1138808)) (node (node (lf 1543675923) (lf 7674566185375712411656) (lf 1543675923) (lf 1543675923)) (lf 1035941177349128326) (lf 1728691) (lf 8855464061865049227292)) (node (node (lf 2214846491) (lf 130851816718356) (lf 2214846491) (lf 2214846491)) (lf 14966972619) (lf 3277089) (lf 116554004594740)) (node (node (lf 1450151) (lf 107764890763326) (lf 1450151) (lf 1450151)) (lf 48934106603593) (lf 3457393) (lf 17047388244)))) (node (node (node (node (lf 548883) (lf 15436021862) (lf 548883) (lf 548883)) (node (lf 103915460059277) (lf 122059079008326) (lf 103915460059277) (lf 103915460059277)) (lf 999920078253801626) (lf 131950455947275)) (node (node (lf 112710479093893) (lf 82472499068936) (lf 112710479093893) (lf 112710479093893)) (lf 13624729795) (lf 61029808136231) (lf 123154362794070)) (node (node (lf 14295408773) (lf 7969885227341442498568) (lf 14295408773) (lf 14295408773)) (lf 972891882211803272) (lf 3195139) (lf 8265042159511796252716)) (node (node (lf 1318945) (lf 7305676349792728727578) (lf 1318945) (lf 1318945)) (lf 123709085556937) (lf 3440961) (lf 15033172022))) (node (node (node (lf 2483101701) (lf 918844283200045128) (lf 2483101701) (lf 2483101701)) (lf 11879702699) (lf 12913153249393488019486) (lf 9060220980)) (node (node (lf 1695889) (lf 114361021104176) (lf 1695889) (lf 1695889)) (lf 125907840344261) (lf 13503521126143398363182) (lf 981879287236100124)) (node (node (lf 1270031589404983306) (lf 8191075021639542636556) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 1495239061920055308) (lf 3178765) (lf 5771804724)) (node (node (lf 2886000675) (lf 118757993938976) (lf 2886000675) (lf 2886000675)) (lf 14698586323) (lf 3457357) (lf 14227767360))) (node (node (node (lf 319495) (lf 112158239801420) (lf 319495) (lf 319495)) (lf 132503030833297) (lf 1585320401457315920) (lf 13690830859)) (node (node (lf 5435957257) (lf 7969660047360073564168) (lf 5435957257) (lf 5435957257)) (lf 56629748359235) (lf 202317723713584) (lf 14631010332)) (node (node (lf 103914654638235) (lf 96766955749396) (lf 103914654638235) (lf 103914654638235)) (lf 7449747535) (lf 3277079) (lf 125351036977204)) (node (node (lf 125905692565667) (lf 111061815083046) (lf 125905692565667) (lf 125905692565667)) (lf 990910679573217428) (lf 3391845) (lf 14631403596))) (node (node (node (lf 352267) (lf 1026937271326900308) (lf 352267) (lf 352267)) (lf 11732417495893667069982) (lf 1876195) (lf 9060401216)) (node (node (lf 14161191059) (lf 7305658325498614562824) (lf 14161191059) (lf 14161191059)) (lf 40136939708425) (lf 25233924184) (lf 119858310578220)) (node (node (lf 2080595991) (lf 7305631311597431685142) (lf 2080595991) (lf 2080595991)) (lf 16040845519) (lf 3260711) (lf 1080980466318344244)) (node (node (lf 1450121) (lf 7969885260326791331908) (lf 1450121) (lf 1450121)) (lf 66526426882121) (lf 3408249) (lf 16107044950)))) (node (node (node (node (lf 1204357) (lf 954873077803057216) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 118761215164496) (lf 792728653582860428) (lf 792728653582860428)) (lf 14832853197) (lf 85770967367708)) (node (node (lf 7527046280383705464964) (lf 118756383326216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1613893) (lf 1108016365720846534) (lf 9060679766)) (node (node (lf 10256632915856606773254) (lf 8191291192222633558024) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 120410416455883) (lf 3318163) (lf 1144026467081486380)) (node (node (lf 10625612834976808796176) (lf 8191246166121964421146) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 123709085556881) (lf 3211591) (lf 14630256694))) (node (node (node (lf 4630683653) (lf 8855392028460266979400) (lf 4630683653) (lf 4630683653)) (lf 12819226795) (lf 140202833862815) (lf 14630838324)) (node (node (lf 1695879) (lf 1622086) (lf 1695879) (lf 1695879)) (lf 125907571875973) (lf 16175194287) (lf 918820090991247388)) (node (node (lf 120407194820755) (lf 104463000387596) (lf 120407194820755) (lf 120407194820755)) (lf 112713566560397) (lf 3211535) (lf 13422362676)) (node (node (lf 11476983971) (lf 114360215797796) (lf 11476983971) (lf 11476983971)) (lf 14698569875) (lf 3391829) (lf 983104))) (node (node (node (lf 1368199) (lf 1026932873280389196) (lf 1368199) (lf 1368199)) (lf 20669964324) (lf 1585320401054597152) (lf 1106006)) (node (node (lf 9731940489) (lf 82472499068936) (lf 9731940489) (lf 9731940489)) (lf 56630687948871) (lf 16175186096) (lf 10469965852)) (node (node (lf 103914654638221) (lf 7674737328758622568468) (lf 103914654638221) (lf 103914654638221)) (lf 6375989319) (lf 3244315) (lf 1008916274136809524)) (node (node (lf 1026915284114751620) (lf 108863060230186) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 52232775721031) (lf 3539301) (lf 13691191372))) (node (node (node (lf 1400971) (lf 125358956118102) (lf 1400971) (lf 1400971)) (lf 17047216286) (lf 1859779) (lf 1035937874518523976)) (node (node (lf 1220629) (lf 7305676339897124077576) (lf 1220629) (lf 1220629)) (lf 48933703852101) (lf 1810621) (lf 109962706092076)) (node (node (lf 6375596055) (lf 8191210135125922136086) (lf 6375596055) (lf 6375596055)) (lf 62127843418185) (lf 3309873) (lf 17046356020)) (node (node (lf 11611234467) (lf 7969930296323065118788) (lf 11611234467) (lf 11611234467)) (lf 66526963769417) (lf 3506553) (lf 15302606948)))) (node (node (node (node (lf 1335431) (lf 1008922871206674496) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 130856782774366) (lf 3288719399) (lf 3288719399)) (lf 15101304989) (lf 11543085063)) (node (node (lf 385055) (lf 114358605185036) (lf 385055) (lf 385055)) (lf 55530505183301) (lf 16040878283) (lf 1080987064931844192)) (node (node (lf 1319061) (lf 122054918258696) (lf 1319061) (lf 1319061)) (lf 14698537163) (lf 3514795) (lf 954857687056285740)) (node (node (lf 123705863954589) (lf 91270202834976) (lf 123705863954589) (lf 123705863954589)) (lf 132505178546321) (lf 3408201) (lf 139652204494902))) (node (node (node (lf 11074117765) (lf 1080973869248593992) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 1008928926708908190) (lf 9060679732)) (node (node (lf 7600842271574581133446) (lf 6272523563778688778248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 125908377182341) (lf 17114718439) (lf 1026906483658752028)) (node (node (lf 981871590588432522) (lf 108861046964236) (lf 981871590588432522) (lf 981871590588432522)) (lf 121509793800333) (lf 3178773) (lf 15033172020)) (node (node (lf 1351717) (lf 8191237165519779430438) (lf 1351717) (lf 1351717)) (lf 1531272257522401300) (lf 3359063) (lf 13422477384))) (node (node (node (lf 9740205138888510980100) (lf 1080980466318360660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 170428463505446) (lf 123709890961617) (lf 15301927012)) (node (node (lf 11879587985) (lf 7674539163777948139528) (lf 11879587985) (lf 11879587985)) (lf 927851487757353094) (lf 2023651) (lf 8265060165114212745244)) (node (node (lf 8117414157133615939724) (lf 7969930269934786052116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14027448519) (lf 3490079) (lf 119860458258484)) (node (node (lf 10846928735012479320070) (lf 8191246178216592326704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1540282755513507910) (lf 3309935) (lf 123159530176596))) (node (node (node (lf 42334217805837) (lf 125352379449430) (lf 42334217805837) (lf 42334217805837)) (lf 175926222913568) (lf 23891583012) (lf 1008918475777507404)) (node (node (lf 46731190509573) (lf 7674638242969750470664) (lf 46731190509573) (lf 46731190509573)) (lf 12101460473106039095364) (lf 140204310257855) (lf 123156845821996)) (node (node (lf 12819112095) (lf 8191246163922941165590) (lf 12819112095) (lf 12819112095)) (lf 101553901283135817486237712) (lf 3506485) (lf 17047437364)) (node (node (lf 26941055131661) (lf 122058944790596) (lf 26941055131661) (lf 26941055131661)) (lf 15101272265) (lf 3416479) (lf 125359358771296))))) (node (node (node (node (node (lf 155659) (lf 131956697071716) (lf 155659) (lf 155659)) (node (lf 103915728511147) (lf 114362497499206) (lf 103915728511147) (lf 103915728511147)) (lf 122610245001371) (lf 9060401163)) (node (node (lf 112710479126669) (lf 125358956281956) (lf 112710479126669) (lf 112710479126669)) (lf 13624713411) (lf 125909249589412) (lf 116557293224020)) (node (node (lf 117108525670547) (lf 104462731952136) (lf 117108525670547) (lf 117108525670547)) (lf 936859236700815496) (lf 140203706269886) (lf 139649519976492)) (node (node (lf 12819095703) (lf 7305631313796454940698) (lf 12819095703) (lf 12819095703)) (lf 123709085573321) (lf 3350935) (lf 139653278367796))) (node (node (node (lf 7158066364012550996100) (lf 126458467762240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 4228243495) (lf 53332690001999) (lf 94567060668460)) (node (node (lf 1187975) (lf 96768163708966) (lf 1187975) (lf 1187975)) (lf 117111747289283) (lf 15168258218) (lf 131950456012912)) (node (node (lf 1269787) (lf 7305604284502109274124) (lf 1269787) (lf 1269787)) (lf 1495239061920104516) (lf 3260681) (lf 139652607868972)) (node (node (lf 15100813457) (lf 8191246169420499304480) (lf 15100813457) (lf 15100813457)) (lf 8855446076609906966672) (lf 3244363) (lf 1080990361923141686))) (node (node (node (lf 1105927) (lf 8265096220299510841420) (lf 1105927) (lf 1105927)) (lf 132503030849709) (lf 53332690018337) (lf 13422362631)) (node (node (lf 5435957261) (lf 7231790284410349322248) (lf 5435957261) (lf 5435957261)) (lf 8412670172895966150788) (lf 9372026984762097385646) (lf 112160655638556)) (node (node (lf 18143888187405) (lf 84672327663636) (lf 18143888187405) (lf 18143888187405)) (lf 5436465227) (lf 3162391) (lf 112155286831156)) (node (node (lf 10773348923200854310916) (lf 108862791794726) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 119311307415701) (lf 3440993) (lf 13422755912))) (node (node (node (lf 1138699) (lf 8412724220483030745172) (lf 1138699) (lf 1138699)) (lf 1564735) (lf 1013431976714698912) (lf 2080903)) (node (node (lf 1812127763) (lf 7969714090555602108424) (lf 1812127763) (lf 1812127763)) (lf 1646665) (lf 135255098540210) (lf 1026906485001322524)) (node (node (lf 2214846487) (lf 7010456384819777716246) (lf 2214846487) (lf 2214846487)) (lf 16040714443) (lf 3326241) (lf 119860995194932)) (node (node (lf 11879637129) (lf 108864402407486) (lf 11879637129) (lf 11879637129)) (lf 66526426882133) (lf 3482023) (lf 1785942)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17047535718) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 130855172161606) (lf 103915728511117) (lf 103915728511117)) (lf 990912328639266970) (lf 85770967089180)) (node (node (lf 112711552966797) (lf 87970057289736) (lf 112711552966797) (lf 112711552966797)) (lf 14161600707) (lf 196819964190758) (lf 125353386082390)) (node (node (lf 117108525670533) (lf 108860778528776) (lf 117108525670533) (lf 117108525670533)) (lf 1663051) (lf 3227907) (lf 7822338316140471222316)) (node (node (lf 53330676293663) (lf 8191210137324945391642) (lf 53330676293663) (lf 53330676293663)) (lf 132505178579145) (lf 3506497) (lf 15301640246))) (node (node (node (lf 1409392645) (lf 954873077937373256) (lf 1409392645) (lf 1409392645)) (lf 12819243183) (lf 140202833862875) (lf 109960223064116)) (node (node (lf 1695883) (lf 1441840) (lf 1695883) (lf 1695883)) (lf 112713432342661) (lf 16175194343) (lf 1144008873821437980)) (node (node (lf 87421711769747) (lf 87970325725196) (lf 87421711769747) (lf 87421711769747)) (lf 114912724082885) (lf 3195149) (lf 123151745204276)) (node (node (lf 11476967587) (lf 7305658340891777351716) (lf 11476967587) (lf 11476967587)) (lf 14295916739) (lf 3490125) (lf 704576))) (node (node (node (lf 581639) (lf 1008926176989413452) (lf 581639) (lf 581639)) (lf 16174686353) (lf 1585320401457315872) (lf 14228185172)) (node (node (lf 3288604689) (lf 81372987424776) (lf 3288604689) (lf 3288604689)) (lf 47834058006599) (lf 202317723467824) (lf 123155772080156)) (node (node (lf 103914386186389) (lf 7305793440084505690132) (lf 103914386186389) (lf 103914386186389)) (lf 5302214727) (lf 3293463) (lf 954873077803057204)) (node (node (lf 15369347237) (lf 114360350015526) (lf 15369347237) (lf 15369347237)) (lf 972894631594852500) (lf 3424613) (lf 123158993305676))) (node (node (node (lf 614411) (lf 1144039663905570900) (lf 614411) (lf 614411)) (lf 1432179319744348190) (lf 15369789635) (lf 9060679744)) (node (node (lf 10403111059) (lf 7674593206973476683784) (lf 10403111059) (lf 10403111059)) (lf 48933703852103) (lf 3080313) (lf 1026915279751774252)) (node (node (lf 4228112411) (lf 87970996813846) (lf 4228112411) (lf 4228112411)) (lf 1712209) (lf 3309863) (lf 139652204494900)) (node (node (lf 96768164659336) (lf 8191246189211708604484) (lf 96768164659336) (lf 96768164659336)) (lf 53332287332425) (lf 3424633) (lf 983126)))) (node (node (node (node (lf 1335429) (lf 109956934729792) (lf 1335429) (lf 1335429)) (node (lf 846773498580123788) (lf 130855843250256) (lf 846773498580123788) (lf 846773498580123788)) (lf 14832853149) (lf 1026906486007955484)) (node (node (lf 7527046286980976582794) (lf 1114120) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 55530505150531) (lf 1108016365720846502) (lf 9329115222)) (node (node (lf 10256777031044682629126) (lf 114358336749576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 13893214411) (lf 3326211) (lf 954857684774584364)) (node (node (lf 10625756950164884652048) (lf 108861986488346) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 132505178579089) (lf 3227975) (lf 116554004594742))) (node (node (node (lf 9463472261) (lf 954873080219074632) (lf 9463472261) (lf 9463472261)) (lf 16040452267) (lf 140202699612367) (lf 14630871092)) (node (node (lf 1433759) (lf 1769560) (lf 1433759) (lf 1433759)) (lf 125908377247941) (lf 140203907735783) (lf 954848888547082268)) (node (node (lf 711654513434574986) (lf 107761535320076) (lf 711654513434574986) (lf 711654513434574986)) (lf 121510062301381) (lf 3244303) (lf 13690830900)) (node (node (lf 12013887651) (lf 118758262374436) (lf 12013887651) (lf 12013887651)) (lf 1744981) (lf 3473749) (lf 2080832))) (node (node (node (lf 1630343) (lf 1035940072535146572) (lf 1630343) (lf 1630343)) (lf 20669964308) (lf 123710025212113) (lf 1785995)) (node (node (lf 10805715085) (lf 5903651732698609958920) (lf 10805715085) (lf 10805715085)) (lf 98530627489893313900199942) (lf 132507124760752) (lf 17046929436)) (node (node (lf 6936696433977169445004) (lf 7969885233938512265236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7449731143) (lf 3277083) (lf 139651399090228)) (node (node (lf 1368103) (lf 8781541985277836836906) (lf 1368103) (lf 1368103)) (lf 52232775720983) (lf 3359079) (lf 17047322700))) (node (node (node (lf 1663115) (lf 14630715478) (lf 1663115) (lf 1663115)) (lf 35738356162593) (lf 1859747) (lf 109960223457352)) (node (node (lf 29139004465171) (lf 7674611221371986198536) (lf 29139004465171) (lf 29139004465171)) (lf 44535120437257) (lf 1802428) (lf 112161729380396)) (node (node (lf 6375858207) (lf 107762206408726) (lf 6375858207) (lf 6375858207)) (lf 62128917192781) (lf 3391797) (lf 123159932829748)) (node (node (lf 11745452195) (lf 114362363281476) (lf 11745452195) (lf 11745452195)) (lf 123709622493385) (lf 3539321) (lf 16107913328)))) (node (node (node (node (lf 1597575) (lf 14630436928) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 14832804045) (lf 11543085067)) (node (node (lf 647199) (lf 108861583835156) (lf 647199) (lf 647199)) (lf 55531042054213) (lf 16040681643) (lf 123154362990688)) (node (node (lf 1777813) (lf 130851011411976) (lf 1777813) (lf 1777813)) (lf 14698504387) (lf 3547567) (lf 1144030865128063020)) (node (node (lf 15100813471) (lf 93469226123296) (lf 15100813471) (lf 15100813471)) (lf 132506252353681) (lf 3457353) (lf 123151745466422))) (node (node (node (lf 13221601413) (lf 109959216545864) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 1144037465621479582) (lf 17046757428)) (node (node (lf 1187857) (lf 7305541231908302716936) (lf 1187857) (lf 1187857)) (lf 8412670172896167502018) (lf 16040911055) (lf 139648446136348)) (node (node (lf 1286173) (lf 114358605185036) (lf 1286173) (lf 1286173)) (lf 990906280989769924) (lf 3195157) (lf 15301640244)) (node (node (lf 55528357404707) (lf 107763280150566) (lf 55528357404707) (lf 55528357404707)) (lf 186922681532436) (lf 3244383) (lf 14631370824))) (node (node (node (lf 1188989884648439812) (lf 116556286312532) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 170428463505430) (lf 123709890896033) (lf 15301640203)) (node (node (lf 14027071633) (lf 7969687068957837836296) (lf 14027071633) (lf 14027071633)) (lf 8486430125394151096454) (lf 2023635) (lf 954848890963263516)) (node (node (lf 8117414155484147122316) (lf 114359142055956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14966989007) (lf 3178785) (lf 1008918473160097844)) (node (node (lf 10847144907794593103878) (lf 108863462883376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1540282755513507862) (lf 3342703) (lf 125358553464916))) (node (node (node (lf 80999653353768227677749252) (lf 131949449314390) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 4765294659) (lf 195719848296484) (lf 112159246712908)) (node (node (lf 46732801187861) (lf 96766150443016) (lf 46732801187861) (lf 46732801187861)) (lf 119310502125765) (lf 140203773386943) (lf 125355869110316)) (node (node (lf 14966595743) (lf 108861718052886) (lf 14966595743) (lf 14966595743)) (lf 101553901350691461298487312) (lf 3522869) (lf 1026943867054456884)) (node (node (lf 26941055082509) (lf 130855037943876) (lf 26941055082509) (lf 26941055082509)) (lf 123159866671304) (lf 3383707) (lf 131956428636256))))) (node (node (node (node (node (lf 286731) (lf 15301804132) (lf 286731) (lf 286731)) (node (lf 103915460059301) (lf 8191327255104513048646) (lf 103915460059301) (lf 103915460059301)) (lf 999920078253867210) (lf 123154362793995)) (node (node (lf 112711552868493) (lf 139653279334500) (lf 112711552868493) (lf 112711552868493)) (lf 14161584323) (lf 15369535652) (lf 139652204912724)) (node (node (lf 10537312389) (lf 107761266884616) (lf 10537312389) (lf 10537312389)) (lf 972888033719779464) (lf 1148553160883421374) (lf 7822320301741961707564)) (node (node (lf 14966579351) (lf 7305649328194964455450) (lf 14966579351) (lf 14966579351)) (lf 132505178595529) (lf 3375425) (lf 13690830902))) (node (node (node (lf 872488965) (lf 139653009899584) (lf 872488965) (lf 872488965)) (lf 7449468967) (lf 1576312652513853470) (lf 1105972)) (node (node (lf 1302673) (lf 107763280150566) (lf 1302673) (lf 1302673)) (lf 125908377182403) (lf 1957999) (lf 7527046286976412385308)) (node (node (lf 10404098780955983101962) (lf 6493974566855176880140) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1495239061920104460) (lf 3293449) (lf 1144037462197927980)) (node (node (lf 1008894837821505680) (lf 108862389141536) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8855446076609906933904) (lf 3293515) (lf 13422362688))) (node (node (node (lf 73735) (lf 954875279242330188) (lf 73735) (lf 73735)) (lf 16174686383) (lf 53332689952801) (lf 13422878792)) (node (node (lf 2214731785) (lf 7305577260705321746440) (lf 2214731785) (lf 2214731785)) (lf 8412670172896167501956) (lf 1974385) (lf 116558702215196)) (node (node (lf 1279039888305635340) (lf 87970862596116) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 5436465223) (lf 3211543) (lf 116553870213172)) (node (node (lf 11611185315) (lf 8781541983078813581350) (lf 11611185315) (lf 11611185315)) (lf 121510330671253) (lf 3490145) (lf 17047289928))) (node (node (node (lf 106507) (lf 1008922872817385556) (lf 106507) (lf 106507)) (lf 35738356211759) (lf 1013431976446263456) (lf 109960223064128)) (node (node (lf 10403094675) (lf 87970057289736) (lf 10403094675) (lf 10403094675)) (lf 44535120453701) (lf 17114783975) (lf 11543150636)) (node (node (lf 4228128799) (lf 7305604289999667413014) (lf 4228128799) (lf 4228128799)) (lf 14966972615) (lf 3309861) (lf 1008922871206674484)) (node (node (lf 1450149) (lf 118760007204926) (lf 1450149) (lf 1450149)) (lf 53332287348809) (lf 3252619) (lf 15033172054)))) (node (node (node (node (lf 1106053) (lf 16107110512) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 114362765934666) (lf 103915460010125) (lf 103915460010125)) (lf 15101305051) (lf 918820094950866972)) (node (node (lf 6346382602072256233604) (lf 108860778528776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 14161633475) (lf 196819494158374) (lf 126452897726550)) (node (node (lf 954848892909928580) (lf 7674755336560062316552) (lf 954848892909928580) (lf 954848892909928580)) (lf 12175202411205714526218) (lf 3260675) (lf 981896880496148524)) (node (node (lf 53330676293661) (lf 7305793443383040573466) (lf 53330676293661) (lf 53330676293661)) (lf 114912724066449) (lf 3522881) (lf 983094))) (node (node (node (lf 2483134469) (lf 8265096218100487585864) (lf 2483134469) (lf 2483134469)) (lf 16040468655) (lf 123710025195679) (lf 116557292929076)) (node (node (lf 1302663) (lf 108864805060676) (lf 1302663) (lf 1302663)) (lf 125908377215173) (lf 17114734831) (lf 85765531271196)) (node (node (lf 120407194837147) (lf 7231871351402665394188) (lf 120407194837147) (lf 120407194837147)) (lf 121510062301387) (lf 3244301) (lf 131948911968308)) (node (node (lf 12013838499) (lf 8191246171619522560036) (lf 12013838499) (lf 12013838499)) (lf 14295916691) (lf 3178833) (lf 1785920))) (node (node (node (lf 1122439) (lf 1026940575498928204) (lf 1122439) (lf 1122439)) (lf 1080961229026328720) (lf 1585320401457250336) (lf 14227767307)) (node (node (lf 5436088337) (lf 7305586267904576503816) (lf 5436088337) (lf 5436088337)) (lf 56630687899719) (lf 132507191877809) (lf 125354795368476)) (node (node (lf 103914386186381) (lf 7969876226739257507860) (lf 103914386186381) (lf 103914386186381)) (lf 6375989323) (lf 3326231) (lf 109956934729780)) (node (node (lf 15369281669) (lf 118758396592166) (lf 15369281669) (lf 15369281669)) (lf 990909030104334484) (lf 3457381) (lf 125358016593996))) (node (node (node (lf 1155211) (lf 1035944470581657684) (lf 1155211) (lf 1155211)) (lf 12819218590) (lf 15369789603) (lf 109960223178824)) (node (node (lf 12013756563) (lf 7969741112153366380552) (lf 12013756563) (lf 12013756563)) (lf 44535120453641) (lf 25233924184) (lf 139649519878188)) (node (node (lf 6375596059) (lf 7305658333195195957270) (lf 6375596059) (lf 6375596059)) (lf 53331750412361) (lf 3391789) (lf 123151745466420)) (node (node (lf 1400875) (lf 108864805060676) (lf 1400875) (lf 1400875)) (lf 66526963769429) (lf 3449251) (lf 2080854)))) (node (node (node (node (lf 1597573) (lf 139651667558464) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 122060286967896) (lf 846771849111306380) (lf 846771849111306380)) (lf 15101305045) (lf 85770967646236)) (node (node (lf 7527046286980775231620) (lf 81373255860236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 55531042021443) (lf 1071983720075411622) (lf 14630838392)) (node (node (lf 10256777044239291965446) (lf 118756383326216) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 13758980291) (lf 3449251) (lf 981901278542725164)) (node (node (lf 10625756967207516225552) (lf 118757591285786) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 132506252353737) (lf 3260743) (lf 1008922871206674486))) (node (node (node (lf 13221568645) (lf 1008916274136924232) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 140202699612319) (lf 125353386082356)) (node (node (lf 1695903) (lf 5682227753418909384712) (lf 1695903) (lf 1695903)) (lf 117111747289221) (lf 140203907735759) (lf 85767678754844)) (node (node (lf 8043492070650799079562) (lf 7969885229540465754124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 114912724033677) (lf 3260687) (lf 14227767348)) (node (node (lf 15235113123) (lf 7305676356389798494246) (lf 15235113123) (lf 15235113123)) (lf 186922882998340) (lf 3490133) (lf 112163608428616))) (node (node (node (lf 1188959098322862084) (lf 1008922871206690900) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 169328347742228) (lf 123710025179345) (lf 15033491552)) (node (node (lf 11879456909) (lf 7305604282303086018568) (lf 11879456909) (lf 11879456909)) (lf 98531217821735768159698950) (lf 132507124760752) (lf 119857236934684)) (node (node (lf 8117288054694580748428) (lf 108861583835156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7449862223) (lf 3391773) (lf 954875276826345524)) (node (node (lf 30239724199971) (lf 107763951239216) (lf 30239724199971) (lf 30239724199971)) (lf 48934106488855) (lf 3457383) (lf 14227783764))) (node (node (node (lf 1155085) (lf 1026943867054456918) (lf 1155085) (lf 1155085)) (lf 175926223028272) (lf 1876069) (lf 139651399606344)) (node (node (lf 46732801122323) (lf 7969759126551875895304) (lf 46732801122323) (lf 46732801122323)) (lf 48933166948361) (lf 140204310388959) (lf 116559775957036)) (node (node (lf 86441664369572614550798358) (lf 7674737329858134196246) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 62128917192777) (lf 3424565) (lf 125358956118068)) (node (node (lf 783720904639398026) (lf 8191327254005001420868) (lf 783720904639398026) (lf 783720904639398026)) (lf 15101272277) (lf 3187075) (lf 1785976)))) (node (node (node (node (lf 1597579) (lf 123151745466432) (lf 1597579) (lf 1597579)) (lf 7449485359) (lf 14832803997) (lf 954857688062918700)) (node (node (lf 647215) (lf 96767089967126) (lf 647215) (lf 647215)) (lf 55531042086981) (lf 15973761226) (lf 125353386246244)) (node (node (lf 1777825) (lf 81373255860236) (lf 1777825) (lf 1777825)) (lf 8043708269824413548682) (lf 3178761) (lf 1008900880974135340)) (node (node (lf 10805813393) (lf 96767761055776) (lf 10805813393) (lf 10805813393)) (lf 8855446076609906966728) (lf 3490121) (lf 126450683002934))) (node (node (node (lf 11074183301) (lf 1008916275747618888) (lf 11074183301) (lf 11074183301)) (lf 62126769446957) (lf 1144037465621381278) (lf 1105974)) (node (node (lf 1140957193) (lf 7674476113383164837896) (lf 1140957193) (lf 1140957193)) (lf 7822338331541218279556) (lf 16040911023) (lf 954848888547098652)) (node (node (lf 18143888236565) (lf 118756651761676) (lf 18143888236565) (lf 18143888236565)) (lf 990906280989769868) (lf 3227925) (lf 16107044916)) (node (node (lf 55528894275619) (lf 7453376409769309945894) (lf 55528894275619) (lf 55528894275619)) (lf 1531272257522401300) (lf 3318163) (lf 123158724870216))) (node (node (node (lf 1188989885118226438) (lf 1026940576035799124) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 170427993604118) (lf 123709622460577) (lf 1106040)) (node (node (lf 14027202705) (lf 84671522357256) (lf 14027202705) (lf 14027202705)) (lf 1035937878814244998) (lf 1859795) (lf 85769960734748)) (node (node (lf 8117414157133615890572) (lf 118757188632596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16040730831) (lf 3211553) (lf 1026932871938015284)) (node (node (lf 1035923583015338118) (lf 114361021104176) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1777753) (lf 3408241) (lf 131955623329876))) (node (node (node (lf 81000833945388945089052676) (lf 1026943874973335648) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 5033730115) (lf 125909316706469) (lf 116557292945492)) (node (node (lf 10182981046450943836164) (lf 7305766411889671651336) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 119311039013061) (lf 140204243271902) (lf 11543707692)) (node (node (lf 10671579287) (lf 114359276273686) (lf 10671579287) (lf 10671579287)) (lf 101553901350691461164236816) (lf 3359031) (lf 139653009899572)) (node (node (lf 1351106279510458404) (lf 7969903275824812474438) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 122610379350219) (lf 85770966892555) (lf 15033368672))))))
set_option maxRecDepth 524288 in
private def p16623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2a194c29306512b4e2e5847895a30a7c1944acf87560f3a566c2af07a12b2e1cb846895930ad42424ac787ca2b0c1dc4ac588d6127a555c41315550ea622983a909dd2b0e2db85f309dd2b062f584ee957f0a4c23c4abd821a0f3a55dc46f08da009255cc3e909dd2ade0c5836d08a52ad61d58406849713742034245848a092a25cc4b9096e02ec0cd839d08c92ace25c80ba956312bc27f4aaf89de068e53c82788337068c0cd80ba955b04241e54aab8632101a554c46b09052a9e25784d0864f01b40338375064d2a460348067028f063c0a3498d86ba0e7405d40078a6a001c0ee496980da0d442b844f389e60cf24b2c413081905be4b2816b02dd25964b4896502e626324b4c17102da05d44b4497381ba2a420b7c16f02da25ca13ac5450a5509ae10e827504d52a96238849e95470fec233405784ea059c02b4aa182e209640894139826a04e4078840694d711d45354a9f86ba10fa54ec41f09e916be12c80e30b5e152c0894a9b896e13fa54cc4c109fd15762a2855c952f11ac2404a95895e128a549c32100fd2a4622c81a6951f06241374a8d845a06245334a87896202ea2afc19500fe14b42af436786ce0b82540c46b094914fe29f852e94df29bc0ca4a6986b6297a530c20f09e9297e14182da94bb008c16045398ae214e22fec5fd04dd292e20e84f494870da414182dc8bfb08ec27f45fb86b60b8a2fcc39709b117de01d80d5041e054c04745ef89fa10fa2f3c5231515179652e8a8a851310640d3428785120a1c27245dd818229a22edc16514c117660338a808baf059454345d582ca297a2e6c2f914850176023805c80b3011c02c41db8096076a040c067010104a60348128825701a4095407d80ce01f216ac04d05a90b5e02682d6822b012408a41178092045a089c04902250c3e036830e862301b4188407f80ce01fa2e4c375064916a62f785cc8b4317ec2d4456f8bf615ba2abc5fb0aad14362f3850c8a7f179c29f45718bee15c2284c5f70a1116462fb85a08b1f16442c7457d8b2215f20bbc5c902ed171e2e485c68b6f17242db45ad8b9216b22cfc5c90b3d173e2f285d68b5717942d5459d8bca16722e0c5e50b9d16fe2fe85d48b0b16142ee45b18b0a17022b3c5850b61158e2df85da8ab716fc2b345158bb2158a285c5f90a1505de2ad8176801b145400645118a220032287c50f00191436286800c8a17142c00645098a12003202bc0c7008e015a2d7c04b0b5d29160398a4a948301cc522431f80ea0c7a04bc06f012d024e037809283bf014c0ef41f780e607da0d9c07303650b7602a82dc8233014408c409180de0242047c06f011d02560378094826f01c409b413580e204d216fc05505bd0b8602a82e094430a2c520419380a6288202bc19300ad29ae239802482af0324535415582ae13cc0aa4a8b808e015a171c05505c52a2625785048b0716fc2c14a7789ba140a2a8c5f70aa115b60068a770ad92a1e071811283bb012c0ee41278096049a53ec3fb08d1299e06f835d0175178e12380ba8a8317642a045af8442178a2c9c5930b4717e42d1457380e608ac05d424b849602ea050c0a10ae60452001c259000514e62d7837a8a6314e4050405b814214c42fb851f00b5297e02381148ae314c40504009808e00222a9c5230ae1017e023805e801300ac02b4003808e154c2df856d03b600240018a5e8aa7011c293854d14cd049e072816b00d609640938a7d0a92154a2ccc5850b3114ce29980a0950b08bc2684a8394f209ea0c9ca6f03252a0602380bf00fa016453fc5230a5d29f6072811294f70f7c0914a798bda162a53bc5bf0a21146e28d85b694eb0ea422645ed8bde17b22d9c5fb0b6529ce1c884d494e30d7c05d4a6f8ac2148e2f3852294d7012c5354a6d84a6295e52b84ec94d700a402b452d8bf214b2534c1630282028403f85310bee14aa0fec0c303fa090229ac535014116562f3859494cf015c000811294cb01d41ac80ba94c715cc05045378a6e02822a4c5e70a9115ce2a485e70a6914de29b81b10225144e28985728a8b17dc2a24a61809200ac063851980ae028428c851e8aab17642aa45698bee15a22aec55d032915ae0668193014214642ae413980e204e22a5c54b0bb215aa52fc11300ae29762a285f70a3d14f62fc853c8bc706ac0ed45198bee14c2139c5190bc504ee038813a84e309cc05a827094b712d42804581855210741e4451d8a3a160228dc51b0be52966079812294af17ac2bac5fb0ae9145e2f685170b1609da52ac23d04ed294e16783da8b0f09e412e85870aff17f42bf4a51831e09e2527c41309e929361ca84d48b7717f42dd45598ab215de2f78576949708cc0fb4a4988260c6419e45c589d6112c1d4c5ed0bde17121cfc39f01560ea2523c3e3076d29160d6820703ed28de1458a3694870bb448642db80aa0b6a0d8c5d90a9506be0d781b109c9290602a836105b528fe20c833e947b10641a14a3b814a02bc0d34a3981b6093a51bc07506c20c7a51ac45d09e928ce22a84f4887b01d41428a32887310f405b843894670cb41ac831e94631084517c26109e906ce0d981f6945b13b4515c47b145317ac2e5c5fb0b95289e20c84f4870b0e141cc80ba944b0eb41d78024944708fc2664a21836608c40ef4a1f87ce0dc450e41ff847e07fa50ec2cf05f5) (ReplayFast.packedGroup 6 0x12ae28c811d00aa013c255853f121512ae2cb82e5016602bc05280550a7e281c4f582f514060e8420e84ab0791165e0d8869d05ca165c34083f107fa2dba2cbc51900aa0f14504853f836214fc34e4595940a0be450445198a32126229fc3eb0d1514660d882e501660294029805116be0bbc17582f112be25744a889491286258422b8607074e0e84196833712b2247c1a6853f004e02fc34c848b0a32258a1bcc14106f1125e46582ed119106c622184970c162d7a002c5970b2a06c429a80050229182e221860b023a125c2eec04f122d00be01785dc924b1084087489d809e07b2351c617031e19b22c3c06d0bb515061128002892f150409b82e50b0e04742f7860b092d17be17280b3014a0bc45098a170a7e0e9a24bc0b3015e029402a8a071406125c1d345878a82161c3058b588b0f150417582f10b0e04744fc458785e2150408e8587023626aa2c3c2f105ca150408e80b3014a04dc50983a1066e24fc05f832d14220d340368053139e285c0288587015e011435182cf09161a8450c85ef13cd1a8e2e286a28b0f04744c04541826e0b9405980a500a6126417582f112ba25244a883a707420cb419b84c70642256448f806d069a0a0401380bf0a82258c136c227091609b22a0c95f00a2250c02989490a33133c4a5821b0a32047c4a34519808a059428c453f816602bc24b449980aa227224bc531087d0f0624c84db092d0dbe07f83b507f904de1b7805500a204dc492897a826f0dbc5b58055026e255a1bcc02714fe01fa09bc2e506f20dc41b7858716e20ff41da811f05ea02bc05280550032003c01480e3124a26944f683c1078614fc49c8541027a04fc04889930666101c09b454180a601544e1802901fe1504292800902ae26bc0f389da8a7f051429f49258b0e0b941b8836f16d62dc41fe82f906da02cc057843b082213d4492867d0cf213c42f485bb07b524961d58411079e24941998b66924b0c6419f4143924a26140a18928924b051409f892496e30be45b7c05514112db6278851b148d2dae2c382f906de2d6602a811d1411298e5a684f0911f0c6424f46a184b20894531460b87e60f9c349458786de16160278055111d13f6046834289570eac21d436f86ee161417682ef06de0de40278b59122e2d7408e88cd01c6013c02982ef11e22d7417689170c1602cc0578055023e1a4421f8b5b059e059435084ab09ce126411284fc8b0b0dbc1bc858516b113f627e89048b0b013c02982ef11e22d74176891706da02cc057843f023a047c4668b5b01c605942988585120a13f42684585808a0964112853716c20b3c304453189ce161a255c04f00a623c402285370a6209642c28905095613f448e45938b260c3a5b4c2e507f92d9e20980af0032259419f814f829e04d25b2c6250c76070434f4b638bd623562ba825291732d8c45c814311a92d8e0a2813f116d11f60e0847c8a7f01fc29f80fe96c318140504b5f809e23325aec051009e234a5adc04f11cd2d6602a804f14160bbc48d4b5780aa013c18446718ce20f841f6866e8ce319c41f1868a8ba7174c23d491980aa013c48c848b1215154e2a9824094372744505848b14352bde1308af696ab08f40f6416d961a05b42b8458780aa014c25a849884d7105427a416d84ce096a0b3c16704d505ae0b5816d0b0d2d4e26f84e303712d460d4822703b9007e00b801d003e008c51283cc85bb0da416e45a7897a11c42494563866612a6142831e8807100c09d426d861e12a42b185a6845305d4114826c969f05345754b4d95a617aa5a5c4b50bf7139c27f430b860e17ec1854b49875a0b0212bc5b90afa095a5a3c41b08c92d1614e8ad2948311ac5408a41093d2d0e18c83408b5b0c942d685d095b7120c240804315b52d062358b3f83e2128259ec261011a0852151c2a30566009259dc3f715a92b5e01e80968b5316a42f045d395ae174a59cc07500e62a0259bc2af060d296e2738a5a965f09942804b2388322c8a008c07500e62a04037801f00222cba59ac29f08f12cce210833e96630a7c1db4b21881e2c82597c341067e0e2c1614b2d81fa2cae12a857d165317d42774b2787ea0f22592c1c114592c8e03a806f07220cfa590c07500e210b42054b1d80ea01c42088b1c963f09542be85b8963b0eac2064b1b86da0c2258cc07500e62a5212ec25d09de14742fa4b17874e0cfa58ac06f00e2106c0d0815a962712bc26a4a2b945613aa588c03d012506d60da81b709c92c3e56f826101212c3602581a90a112c2e1a8828109160b5a072c0e501410d3e036834f0ae1030e06180cd11711126222844912252c260bd80ba960f0da417042038456080c582c1ad03ed2c0e0bd8afa960311f4514ca2909d92bfe2658afd84e617c257dc22d04dd29fe2f3852e80fb29fc03e4a93817e009c4b98459074204f45494af980e608cc05d417f8a161482050c049014103b60bf80ed02310b1e1b082c694c7059453181168b170604119826e8aef15dc2c54af7884202340af4af588c611941fd83a295e70f841dc4af18b9611ea577c41709e92bb620b83c895d7039c09a4ae985561202573c293076d2b961d5858095c70eac1e44a41846a2902570c0d907490b1e14582dc857b0af400b82c695bf03640494add807a0ccc56dc285057d2b662dc8ad78afa094a56ac4110756)) (q (ReplayFast.packedGroup 6 0x88c1a885da8287161400080c7005206ac0a1427f88b613d20d5c5e70ac1050e22185850002031c05780550032065409e81ab026a050a0d5c13d014a003c0488419066e0cc427a80a5027a003c047813f018e00a4057805500a6014402280190416083c09a8991130e262c4c7898912ce09fc00480e303561482233c447026d115613f81aa80ff051403f41ab80d606ac2854449805a01fe060807e888b1a241ef8ad50cfd00be00e800f082e00ba215c1450abd00ae02a804f121a241c1738914800300ac000804f023a233216bca6f15150006215802b00020bac08e8950800701444ba400180560b9405980a5003a003c2158001057e0f1416b82ef0006257216bc2e5003a003c15f83c516bd000e1fb83a0800300ac08e8321000610ac1a9802b084602c405780a500a601142228449083211540b983d916be25744a4832d066e0e4422f8959123e251c03682d7000225144a5824f15ee04e222ac05112851126215800300a211241ec894288931114001842b05ca2d7c1908353016602940298051008a25744a48943065a0e9c0b9895900da0a042c98b0b12c6133c000894a888b10ac02782ef119910ae02a8957023a00aa1bcc3f7057d0ba62d1830e840f153c2d8842a8057081c172801d0032003c01584190836105c15f82e9021e112219ac51b076d0ba600c800f021e015402782e9118e0bdc4a642e985e20ba4462402b8056081c17280b3014a0e8419a841d088a0de4224c055009e232c4aa82eb129d111610382e5005602cc05283a10842107400c800f021d0f1e0c7845286f30b9433885ef0cfd0b5e06383788057081c001842305ca015400e8019001e115416b811b01ca00ac2228a0305ea27ac1e38925057d1116172805500a219c417b82f913d225dc1e383d50cfd0b5e08d8466840f00140288207088a0bc44c0800305ae081c22282f1092e11244f0449780a6273a222c05500a225f4103800305ae1114211849707aa1a4c3058630892f015424b895488930d4c022817307b21814000c0c9043615c4050851f00022a2a222c44505ca02cc05283a100a601440228499028227844e78981065a0cdc064821b02e62844224893e8933111417280b3014a0e8402a805300a201144ec8979138206c4064817304360cb419b89ff126e11261a780270a3e2a2a222c05505e21124345844512ae046c4d3444987ce0fac34e420796be000c24c85dd0236081c02a8051009e112224cc00308462d7c24bc11b08c50b5e02782d7119a0b5c24c82f112bd115602a8455092e255417c8952892f0bc4177895a88ab01540278497118d0b5e001800505ae108c17280b3014a0154029805103ce046c23183a70742133c1e0845505e2273c4c08a1907b2122c347445580aa06c4196805500a6014450689b1138a25f44d38a0106ae089c2c342d788460b9405980a500aa0144027811b08c60e9c26782d71216112646788e107aa111434542d780a601541e08051009e081c46888ef12320f643474207809e0f4c345844511cd0396027889d01c906c64f782f71411050617582f113f1030e1ec868a8057108c02a8051009e23844858449119e0f54345400580aa013c00285cd0056081c484402b85e22452002c5dd0a82081a001c1b10a3212ac29f800505ae0bbc178800314260b9417782eb05e2030c27a811b016202bc052805300a2079c4da89ab139e260401580c702ca2a2c28f85250ad214540ca8141049e133c50c848b16a105061068b4f127e05044cb40c3818627dc22a89f28007146429f800505ae0bc408d80b1015e014c02889ab139e26044f080c702ca086c001826f13cd2276178854185de284a16bc53f000a01542ca800509560b5c22c8055134e150433689e48a83014402a897d02ca031c0298541138919b605880af04dd17be1f583e30d090bb6352823f0cd90b5e02a8a0a840f01542ca40058a7e01540278005121a013c072c917009e0bb448a40c3803a003c1e3802f88320afa002c4ab0a3214fc2f7802f0009002e029889c800b1154002804f0186230a002c053009e23c42ee8055009e243417280a501660e8c519806708b20144027804511a6239c1eb81650182002c267891d044e0d5424580048017013c02888d307ae23f400580e511f207ec31040e58162006c0fb400b809e1164473805111a60f5c0578261169e237c0a08612800b0284002800b05ad030e052800f161e13d2017c53f009e245c0178055009e243402782e9120d00be25585190a7e17bc22c80af0032003c00d832d066e28cc01781e71192039408782b503a6081c5a780c281cb02c400d8261029a07dc061c04f018602c4057805300a209bc45e80e511a223bc47288c111ba23dc49c8902805f146425585ef06420cb419b8a330722116405880af014a19ac5a788c9049e081405880af04de00bc45ec05500a6014402788cf11d6238445e88d711e623fc49cc141024d00be029804f008a23c44738911118623a446f8905044a00ba464c04f11f919ae029804f16a900be036834d005d03960298051009e234c47888e71222237c1eb821b02ca01b41a680e48c17295c12a46078d2219ac11f86208bdf013c48d453f823a1462255c519023a12ac0d8853f0b2f0bbc2cb85ef0d3114fe027853f122d165e167868a895706c434e805509561a041f88b691411) (ReplayFast.packedGroup 6 0x10aa034c007026900ae19681408013001c0028001024e0024015811f00d219b4071804f02e6027416681150a9a160c0d888c911ce014c027816711e106c6027890482cf09640b34173809e239c02788fd00a6013c47880cd02ca038c0278045043614dc12c890482af013c488414f85d2026a034c14300da013c0348331122101a603482e50166029413f83a08287019c09ac04f118501a6034806700d602c4057804f0032006c0a188b7117607dc1308134828701a403680a5009e003c0a78b0f0662236204dc547013614ca015c0070055030e07185710a760dba04dc2cd022900260038005024e0004015804f0012133c48e805300aa0f0402780e300a601140f388f1120e23a4245827d006606a4304856d16a10026172811f016602941d3845b08ae0022040c0b1014a093a004c0b1015e0294027801909ea093c130820d026a22e430983d91235001e002811f024e0b94175809b000e002401789a28013001c002811f00a6266c0038127000200a400280e30102047c022892d017e00240f389988103001c04d8005023e049c00080c3010202fc064892681030b940a08321023e038c05980a5133e055c28f8545027e02040a1892b098e115c1d341418166029400e800f06f20e82040c1570a4214b401481410101050e0ab821b0a4e144c120892d028307e407181570a3e1514550801b03f62684522899c8187001c09382eb000a047c4d140078136049c1758001000a0b9405980a5008a030c003814107420e9c19084c7028600bc1988173099e27c44fe834d050209b20b9c2e5005e275a0a1c0c70052179417280b3014a0e84190804501c6175455082c9059a0714336893282830594063802901c60074007844308ae0fdc0b98141057e0c842158143027e25020a0c16501c605042a48561032a051449a4173818e00bc2f28141827e27ea061c0c70136049c17580010052001407182e500a6030c22b83f70282050c09f802f1375050e06385e48283001422b844302ca0004071812700a6050449789bb028a157409f4141800a115c000812705ca014c00e800f057e0c84071893113a201fc13a813e818700a405980a500a60e8419080c302820cb449889cb00fe0d34140852b0b220c3a0a0c0531379030e05980a50742014c19b89bc8137049c0008029000a047c04d80c70186050454582ef05d6014c4dc802901c60b9428f85210a8a164429e85d502860b24166832106660c3c4e441418282031c17782eb0052038c172804513ea26cc54581a90a3e14840d885450666175450782c900da142a0a0c045000e0bbc072c1e713bd001e0b280c701c6055c10d851f0a4615142b485d5059e0b3400340c385de24f4063802905ca2a2c0a282228013019c004409b85de26a2004c1a901360024164817e813706a403380bf0012147c2a28569161a0454165809b03b9001609380e50002013c07980510246000400284590886049c10780e302e6049c1788a16800b197c09380050186165c107400585ca02cc052800507420c84093820f05e2000417780f300a6011427885f30b8e05044e7845d005e284449f834d05020714229420f8002177409383d701e61a4c1f8844482e705cc1a9820787b2081c09f41c5805a019c071816500fe0304297852b0a9214342b881d7022500be05980a5001e0cdc1d08b0f005e13d20d8c0a5003a003c1608093028611dc0fc85430ab607120d5c01d001e0cec1a8413f82e60f6408a4127827e16140008055024e277414481b1027e00042c2820f0355050e052801d001e024415f813d0285083e02a82e501660294007820f0b2a0e845878a34835706ac06480f305ca02cc05780a500aa014c0228595127611744e28a010436055c28f85210a5a2a4c1a78a0a88bb0074007832d087a2b5415f434f82e60d3a144c11f027d06c609f858500aa047c0d84205847e09ea0b7c9ef05ea2812093c05501e60b9405980a5003a003c093811f0b2a06c41d082bf058211741e584df0297079c24141278512015405880af014a014c0288019023e165427a8127034e25cc1c88a39040a04d4137816f138a25f44e985af13c9049e130813d00aa0a2405880af00a6014400d84f5029607dc13789c512fa274c4ca812713c90a2605780a508420a22107c595066e06c209fc13f00aa22820a1c3b501fd04fe0a184550b0a04fc00080c70052083c0d544558886119a0a1c13f02861614000805100aa25dc0b280e3018e00a4172800515160b5c29084430a7a0dba111c16501c6031c01485210a4a14f428a80ff032a0ed422183fc827f000409e8223027d0d461e182be8673104c19f4223803202bc09a413f827e01544ca420f82ca0b5a0a7c0af0032053a0a1c14302ca06ae028805512f9050e2c2800100520b9405980a500aa050c1d083210356088c19c852f041d0ce606380290bcd088e05980a505ca0e8419c84f4844329fc03f41ab83560b9405980a502860e8419085850002031c014805515161484296820f80fe22620d5c0b3014a0b940a183a70742161400080c700520154058801b066e0cc4545851f0a4206ac10781f7115e00a402a805300a201144e2897d1402274c07184548357031c02a80b1008a006c0058249099e07dc0d58221141a25a45004221844e08844ea41ab80aa014c028896f137e26dc4d689c700da))) (q (q (ReplayFast.packedGroup 6 0x15de1cb83088ac30a7c2b0456987f62b2a2b0c29d1055157e1c58a7c8abb0e4c1c080ba8ab70a4c18342a5854a0f3a2acc3e907de1c5225ac4b51696134c54684d089af09341cd84d68007022c00145518382174a2a7c59f0ba115361f08b308a970aa429545398a7210322a4c0b70741151e01e815c899708fc26545438532291a2a0c4230a0514fe1f2884888cf0fa44214037806e07b2215c1cf090d0c4e11f8466815b0d74189833c814701bc03a80a3015a2c5a0b9c42b02e609d429f4447942626ac2238a168857150c21585408a87215c43383eb105d150641f83e310f114fe42e83e7106914f61f4874e8a730d8c21f4537809e015405280b3074a0c12299c07100de0572297c377144514b605c843a8a57107c08483f907a1149e13285048a4b03f412a447d88fa16a4511451b81e60f7c5954519831e113228bc2b50901145608483ce8687107404582b7068509060c782408a1329d427744fd87d621da16bc2930aea0b5c1e744ab88de072424143c194420f0224cc29301e60f3a24bc3f90795119e28b84ec878708f41e143ed87da0a741db445f853e2b4a22ec18f0e31116e2df85e888b3099452a42cb8596219222ac3e90ec511260c7827a888b2a1426c442b87ca0fc441b440383820f5e5b184ee8787062c13d43bf849a178a1dcc38d09a10df61f2876e86f30e44268436f8382094a1b5c3650175024606c809086a306ec129422786b2089a19ac33509dd0d3e03181ec84fb03f412a827d0af50d3603a8a2507920f2c142810500490cee20e82b715790cce0c7837708a50c3e000867685e3000433342e987ca0fbc43b42d781e60952166ca8309dd0b2e1f488588593092410c42bf833202ea148c5b70ba109fe148827e85130f941f8883a850306ec149848484ff0a142404149831e052213ec5b70779095e12b83b884eb0fa41f9882c84db03f412a857704f5090e0688538848309ec118ca7909d9089e1b284d484470a74523400787c203f40c7800715e508861558484841f0e4426c41fb963e2bca0f3c3e5165907761f78b2c83af063c55741d183a212120e9c2ab060907160bc80ba8367000431641b1839a121a0d5c3ef07c21a4a0cbc1cd090505ce1f683ef07c220f20b7c0fd163e0efa0b3c3e10fd902761b6809c82cb104c5a14157804e17620a7c417164d050e21084fc80231064008414181b22c3a09fc17d12e502660c18098826f08c40d9413586d608d405d41278ab2095208bc375089504560e0820081f717b427640f187ea03c207cc293060903c61d58aec819f133457e84f0819b00a402b40c581b20252061c03f021d030612181d28143105c1e5409d85de05ba04dc09b122a173448b409b913a1652017c027005d02660788402811f152c08b407f835208940ed407d87561022034c18315d500be05f807d151500b62398317093d00ae20d8a2e803700f4047400980121a041f4867e80130fbc1f2868a800b2d34276400180a2049c002800116ba0bc44c040038842057a000c005024e0144027800105d6234a000c009000a049c000801b00a20bbc4bf8051023e000c4b682e500a200bc05980a507420c8401480c70442248a004c005024e0004004801b08ae117c028802b005a05a44c1402d80a225b2015c45f00a225b417582e500a200ac4ba8051005e248a015c0c70052110c0a282d68037013c0028051111500260028b5d024e001402882ef12fd001e2d985c308a500160038053009e23c40028007023e2d6c1728009003a003c002802d07ee0afc1908001024e001c015801b068e0f7c0718069059201fc0008127000a001c004802b0036033c0b2834701c601140ab806d029d01fe093800101c600141ef8007001200ac00d8347005a0b9400e800f07ee0afc03482c9019e05942218293008a026410d822700fe153c2b285d7032a075c00680fb01f218ba03fc127019e0c8422183470ace0df403f86850996177c2d98a4680ff2bfc2754069819e059422180450c0a1a4c08a85490d4202842b0821b032e145c278402d800a001c08f8b5b0002049c0028007001200ac00d84550cad006e08f80e305ca014c0278045003a003c00d8067005a01fc48788ed11c60d341408165028a03040348321057e0ed41fb80ff018614ec2a2850903ae175a03fc01b05ca047c027804502820c8403f8069111901fe029804f11e101a6016806701c60594060809b00fd006e00d82e5009e00bc461401b85ca047c02788e3117e01a447d81ab023e013c471816500a623b405880af003613d410681f704de23d42d7890080d30594027890f069a01b402988ed01c60114066821b0a6e09643368900805700240038005023e0004071812701e60b9405980a500a6013c00e800f005601a415f831f076a0f0c1fb80c511da238c0b2813511f6027410d80cd117e024c048826102b21014489835307b22d8209ac069001e0b94004801d058204a6235814a818b049c062867b0cf20f6409b40c580aa014c1b883730d161a6c1678699013f12b41e0409d805a038c4718165028a03fc29d85450aa204fc0948913080a236a034c2e5000a00240158007023e0004071812700a6013c02283210666050c034809d11da238c0b281450182112404dc52f0a5a152404d8115013e0b240e2409d800200b40038005023e03145ad816508aa) (ReplayFast.packedGroup 6 0x7dc11a802c88570c6454a430f86ea1322151c30f09562aec151842a896712cc54346a1895a0ee234ec1a515450dae03a805304720daa34dc38b14791a66154859a8d1f129c178468b87ca2cc228ac41f0a291a2604681648cff0c6425244cf84762c22127c1810cfd08be11784cf049d1a1e1f483ef10310da606f836883b709640ed468189fe136c24f4369845e29c2171c36905c519de1e585d915d5123e257850088b713b422d848e8ceb098c27a45e3882a178a339c421067919be2188a9a833b0674231466d85d6268a334c66d05df12cc26942e785de0b9c483465395b60af22b4c41b034215a2320c41b0ad118f61ba83a88c570dd4229412d883a0ad40964627882e0fd4566432b80f60caa304c577034d179e0f4848288df01d403984a48577139c23885e683a30aec0e841cb88de072c564460381ea09521d1c33101b20d641d1460188e212ec25045ef84c22a72034c96500d2101a2f6c277094e2cba2f3c4bb0925178600a8a5c8bbb06ec51645db883a0ad41e4409387ee0f4201ac035012503ae23885ee81cf039c07584088b53107c1e7435b895a2a92170c35b05c1166e20e83d08aa70a6c23c40fb81f613322a0c46b0cda299a0dac1b503ed11b60c081388697250c4b083d912ad0a1e0da8a4484a3029c05b83a28043008c0108251050d0a2e1b0828b05c5097e1ab834b08950126024804b04bd0326207842d08110166064855300b111660dd83d688a30f9419a43e786c60c7a1eac4c90b5211e21e9c31d080d0e260218604869b0cc4570405b808e016a0dbc1f7036e127a178c46b09410b4e22c84d484bb12bc26941b3895e12820b6c41100f904462d9859a81a309942a0400981a2002406884dd0cae05b408886a282db18ec32b80d107be0154028804f02da28ec34983e70cea048c079825508da15ec2e3844f07aa0f4c4b5416d81a21374088c69307be17640d440d18cbe190c32981110c4e034431f8657084a13bc2f5857504a618042fa858f0bd215fc05880af00aa013c137816d04b609dc12e821b0bb60e220b6c65716560144027842509de17ac2ba8253006206440b4800100aa011413385710a3e01642eb40d18222189c32b84ef0bea163c13c827b043a05d430085f30b8e0004027804508a60d2406885710a3e0f5c595803100b2223408f889282230444273863d0222139c32b84ef0be6171c2f585b30002137402a804f0cee17841a686868223195c27785f30b8e0bc428c86530bd216ec2bf85eb0aea0004028804f0bba06cc32086730c06094c59580f305a204440bb816d076a11341fe818b024505de2fa858f0be6171c0c8845102c7034413d4111831a0444134816302ed0b4607183dc82db00c402280ff0a760f6c16982d102d9177632b84ef0be6171c17885190bd616cc26e85e70c1a177424b862e8bcf195c27785f30b8e17ac2d98055009e0d3426e864d0bc3014402785e685e3195c26e8051009e18ac17885e10cd2179e1fc85d91476296459545e185e213bc2f985c70bd616cc2eec055009e0d361a683b68bb3107c556459786322592004c65707d2002224bc41f0212125a004c0010cde015402783df00120c1c000866f05260abc002868c869b0d34225456d85d627d225bc3a5061111b602a804f16350ffe1578480878b0fbc284417f82fe01621d0c3ff093d0e261ec88fe869b0a4c1b683048353002434283e10d3901fe0d4856d00fd0cb620a859682d71044571416382c605aa069c40f01a50c3e24084ab054503ee07d85e0859310cc23240a187ee02820d1c1a309d90ae625b8ab281a710b4232406181a60184130808d039a0b22096c06f00ea0d02070c07100ea1032030c0d308d6145c06984ab08d6120424182b90bca2b741968315088a0c3c03a8605025a02ec15f824d00c1034e2cf80e08127034c049427f88da0a9c24040e1952e18241538689069a17b426c85e7073a0e2426984ab08d6177425980e104fd0d363048689083e17b4255868109a613642ec846b0bba05041d080dd090210f41a68605078a04c40aa4689857610aa340ca9d0c1119ee20f867a8bdb091c126860908d6120424182a705762c440e485ed0bca0c6c070c30f163a107c082860501760f142cb813102fa0552030c06101c104ee0bc813a8cff05ec0aa43a1814a02cc1d0467b821206841fb846302aa02641e545878b0e0f941f888148ce3042459d45ef895a12822f6c5e50bda09fc0d685ee878304dc1e0460580ea18122cbc1310b2d19b6115822f0941199e10184a08c131824554462d845607da2a4c0a70a9118262358adb0bc918161428024844f0a14113831e84eb09d43df83f10fb509d61f782748bdf02e40fb45ed88d6128425284b104ff09fc18f428f851e0c7a2f3c39115bd17962358ac5094a06b42ee45e3825e10222ecc4d90bb2134a2eec4a5096607da2ecc35f0741175e46983d9121917564b883d913b917461b88452825b04b4080819902a9041620f8a25004a04141e545cd883613d20aec15f02ba066409d45bf811a2cca2d7c415025e1032074c0e901d6139215fc19f057d055e48b8157127d168e20a84068b3f11ac0cb4597876610222cac3f10ed9164e007801d009e015416283068b2316441f883e50e11164638a83eb0e0d161e40983eb1031066e23084690862066a2c2c28305bd)) (q (ReplayFast.packedGroup 6 0x5ac3194045806602bc052811f0236069c0228ad50c4e1a741498697000a196a022c18b0002002e342864300a613b42fa858f04f608f41a740098066000400486850c8618442bb8657031e190c00c800f0016043c11e80d107be0b32004c08f07f200cc3218055009e002c18480d1047a0db41cb822f01e6195c00486650a0213fc132842304ee16242c685750b8e0954225863b07d218c2019c0b3015e015402780330ad201141fc883b0bb210ec26e86650016023c184822f09fd01160198045011f0924005404580021a14022862f15522c943414033800202cc052805500a2013c019864c808b187c41d862280670fe4084854b0246068425b401d84c20112000c0010cd600ca000c001003a15a4047401d803a06ec05880e50bd6172c32180330c7208fc30c81cd08f618da072c4ef07ca18c2058c01d006608f41da83d707be0fbc1f2865701f2181a00ec033047a000402a804f003a062c08f81a10cae18ec00581bb04a60c242bd836d016101160468218803b0144027801d024603cc022401d81ca00cc11e8001076a014c00e800f07f604741768625069e2bdc0e682c50a6d0396019823d04ba1992019c0010c86015402780330316047c0d083090cae0db413d858d0163171c0d58452806700cc0008641011f002433280b1015e09bc24740338066000405980a5011e195c0de811d023e06a435281d3074a19f41ba82910d3e039455441d395ee215c31d869f16ca174a0d4c0330002023c0de8657076a06a402a804f157217ac2d983b705260c1432b811f023a02cc052805500a20db41d285c515ee02042ea41bd8cae0ed40d4805500a2013c0de8ab90bd617cc2d985c715e60edc079829302462adc18141bd8166029402a804f06120c1c1d2829305560edc416869e811f014402783fb0342048c079808f008b011431d408f80aa013c1f284ef0bd616cc2ad83ba808b09542bd85b700aa013c1de40338d260004321805300a200cc1ef83fb023a047c27786570d2217ac2fa85cb0b1e03ec1b683750cf2011457b868d0102188423d81bd04ee2294047889e808b015402781d280671a4427685f104e6153c5ab40018cbe011400086130c860ed402d803304da18c2019c3df076a01440278019001e062c019405b8c8601440278019001e0b340c5818f0cae0fec019c10f0245000602286430cbe18fc1f284ef0bea163c0fd865708920f9427785eb0b66195c57983b700660a4c2ff86570c8613bc2fa858f0be6171c000805500a2013c182836d08a6112c13b8191031a108c212826700b6076a0fdc65f07ca13bc2f585b300aa013c1fd8ae7060d011611e865f008a014c02781fb07be07b40dd83d70c6228ac228863704870a4c54b41fb876a003c00c810f047a02bc0528051009e048c0d380f9009e0154183829308a2181a07cc05500a6013c18481ed071607342c940d1815e029402a8051009e090a022c0d1098e0ed431f80af014a0154028804f0032003c07c81fb008a043c121c609024501163218001008a0f7c1fd84ef0cae17ac2f985f5031e0f142ab85c70b1e09e413d8a9108a609a41338349048507ee07c80d10cfa0e3402a804f0c7603f40fd830881f3185c02a804f01a2183c1c6830900aa013c068860f09da17ac2d9838d07be03e2068c3b50aee28ec32b8051009e0064007810f01a2048c30b863b01fa07ea2bbc3fb0aed034644e864309de17ac2d9844300121994068818f0c1a0f5c1db8b3103760a4c243861481a30f140688aae91430994544457780aa013c2bb43bd8ab60ef20fdc69307f607ec32b46478002191a44ec055009e0f7c1f78309072e195a2b6c2af152d151e44784df15550b9e0208546813b027448a856d140908d624f84a5046a06d204ec09d05ce24323e8c7d10f6e0dd43e147d186e20ddc3e84719883e0f422acc5590e3e0f9438c41c580e20712200c40106c60a3a34ec3f5082e0f421e6c10307990ec61d983b10049110628084408baf11a40be846084b31a7426241db8bae246a0b8c47503e61282047c17104b2023c0ed413580e604d244cc10102a9224e26d84a08ee71dcc1f2876c85f7031c05f892881af10641c884d9067e035c00dc33f00360cf2088c3e3148e044417d488d86ca12a2445c3f90d3106e60f98475037122261fc8ae490cf0dd4266485785562a5a424c77507de1d921f6cac307d9210e1b2831e8d3b12fc55244cf8e861b5407e87e284731df435d818f0e9508963ef86d101fa1cfa0efc19303be08e4178410b8dc61e0c4348b2d1111040e081810b0049037606e84ce83b708940ed44b5896a296a1ccc3990d3908be06f822e854b1074152434d86b20d32298c411156912e620d84b8896b14c425a455f8832157a056c413015920fe5108a69067d126627885eb0b962cac24c8478907b0a7c1f78a628a9f0db4266454d8a9e287a148c54d05222cd241dc3ab092d088e4168222906f0fdc2ec482f83422d1a07cc0f9076d133e1af84ce905b0a4423c482b857a0b0c01e8a3e903310dc3404815817610d42608680827304e4205481389762a9238ac46b15d20182262c4a5093e08d4262470983822bc233fc67f09be165a383ca6b094901a61d5831900d20f3a11bc237151d17f62fe85028d470d6418f415b82b600e40ac4091807202422b1c4a5042e0d942b1402d8046) (ReplayFast.packedGroup 6 0xa4c0024081895e020427f40ff885a08bc07f8a76826f139c25d8136862f0a4c0344041826202ba01cc04100721a6a09bc471094204dc24a42c7858e290c24f42f78606072a016c473005a0bda17cc2f910d60a6414e885285f30a6c14e884681d703ac1ad84ad07810bde18b84a485eb14e4204428385060bca161c29b053a1c32141c28305850b7616382dd15890bce17a82f905ee0bcc48a42f9920e0be44fa42f593f2284c17a891688f728845838ac488db12842518075015d0a0e141809a804f00a4013889686e70dcc088c299059e0442233c39102aa11920afc10902bd118e3c4878b0f1a20f43c3425f859e22c202ac40f00a9087e1f7845282d30dd4187862b022e133412f821f02d215aa22fc3f102ed0f461e883f107d61d8a1e1c7b907d61f5a1c3c46710890ade42d83eb106506361e1818c83970c9426a412d825a072c15b85da82bf068420d826102be022457b883707ee2d2438c42bb82860aec2df40c5870e136200bc0c5002d115615a848688a3129c2168526854b0eb4152407f8ac61282025c04b00fd05fe023817e80d3104c03442cd96720b32226c54310e50bae4fd8a0b05d6246a224c9e5120a0bac4f1443f853a0a6c3e4443b8bea163c2f88273047e17b4265442b825e17f2174c42b05d21e5a215c3ef08550df621d837d0ecd10ee1f7845488570fa43ca437d87de0df210dc24b09fd016610d805887bb1df41f7876885d30f943ce42cb85d20b2a1edc42f06490b6616c843a87a70fe40b543d18e9a0f943a743cd87e2014a1e1c3eb07e221621dfc0b50a590ef61788a8109820c7a01fc03b007e057a1ddc1cf03920092050c233020602821dac3ef0a7d0e0e25884a885c71f5c1f487da815b1a1c40f83e51035025e0c785d0812b02b421f4035872a0e0c05d401795ae00d404a8097060a135c00b82e28737103c27a41b7836e128a1c3c387073602ea15bc41d075a08cc08182b707a100de0218036876309242fc4245831202ea10ec21d00b106c61458304826b106c1fd81350362091212bc0fd04ad06360c68830874b0e441c4c41908d1093e18e849e809f013c046824e870b03f43054369897a12fc05d4337897a169c1b08aa4810312bc040848e836310cc0ce4155886206c2040c15501010b06282817b04dd093e20f8ad507960ebc0ae404f883e2b541e583d1075e0eb4160824f007a013a173c25304aa06ec07981aa849f0b9c16041ab95ee0f0c00e419b84c206aa04cc5fd049e140a00cc41f0cf620dc08483f703421c642348463007a0cdc04c8018826b106c0cd4001800204d20e2c00103890d2600083b0868f00041e641038002040a06ec00101b90c9600083be861300043834303800212ca176c00114c90b4e000838885a300041b442cd8002150215cc00105710a8e00082a2857f000415f42bb80021812082c00102090abe000855c850f00042b9427780022be213ac001097109b6000898c8497000454640bb800202ea122c00107090096000802484670004512422f885a2aaa0cdc0010335023e00084af16320c64215808f044620640f88245149a2052111c4af063210ac44781b709b607ee119848e811f000405c80ab016e023a0f7c4af151213fc26e84db0812162c0d941ed849602920e9c4af085a02940598a8909ba06cc2c580c8837b0db451141b180022c8c1c88433048a2c4a0d5c08d042d055611981b702aa0a1a040ca95010206ca0d4c001095e134412e8b190d02127c54684db091d069e124825c831b0f9441c417788be2b020acc2bb146e204a0aac4dd051e100454c41419136025c56b803b090d04ee4158a48822728a459a410f8b66090c1db40ff88260c64236840a81f320d42b0884081cb0ff445a40d180020ec41e980248167103c21684df09b6101c24d80a481631394057c00114d5029621684fe811f0c6c40a408188e60f9a02dc1ef0d1d014e02987a680ab10b423140538e661f1402987bd076a01543df827503ba0f5c27786c3037617ac2d983b70526121c3e0829f08061edc34486f280ab1ef43e3842d081e015407e86c3034220bc231836d07be1eec1eb84ef037617ac2f885a10b6609cc02d84dd09fe129c25784c90f85016e3de840715560c343db83250d160a4c24387c080ab2b1c3dd40538f7a1f1c3dc84110756014c59583df0f760fa43df842d0192067433b40538f7a1ee41d584110c8a19240798b3b15aa0f3c3dd87bf07be0a4c55c8b2907ae17ac2f485f30b1e147401885a10b76171c02984230896146422683db07ba0b440bb818d068e03fc29d85450ae2044c13382770436096a029c7bd07561f1c2988aab061a1edc192836d0fa212bc1698a8880a312ec2fd404f8276057a022c29d044500ce2088ace803305640a0815480030004323400f94da002e0dd8aa880130fa42844001801206ec000800b00aa002402783f9060e06ec000800f052600645808a6d0c6d006631d85d30d3d003e0dd800b00aa013c047400b8d0a29b431740098002014c028804f0032003c0198009008a002c0f6823d010206c415786110d0a043c53d805a811f0fe459b400b808a00cc000864300a2013c00c800f011e1844087812300160fec0c78656811f014402783f9024603cc047863b0d3e09542bc85c108f21a5c149816a811f13b42f585cb0aea095431b84790526)))) (q (q (q (ReplayFast.packedGroup 6 0x83410584d50cfe0c240998302803f003400f8095027e04ac276805302d60fcc266416b801a023c2fa858f0be6171c39086ab04f21c0a09fc00d003e025404784af07722c9427685f30462171c25f87490eea09e435c40f189e217ac5a28716812b007c00684af06f1007e006809501e2007c37740f189da17ac2e580f10a7d02560068095071a04fc1178a48812b025427685eb02d61c9c38e86ad03ba1bba0b5c537168a014a0acc4230a8d0256006809504c6292a0a7c53f0e4902560068095027f13b42f585750a7e1c7435685250ddd04ae25783b881eb001418b87f881e32afc03440d7811e1ce204bcaf10e72070437c40958632035a03ccb4d0526292202cc31907560aa4298859703060252006c5dd00130024554800d0f9d00260068aa900f203d409f805910fe1b84443818f07d22ae40eb80090be6099421185c7151218ac44140599552003403c80f500b204fc09581e701e213b430585f301e6171c56a83df07f2014c04b87fa81e30b2c4368865165213bc0c7858f0be6171c13c862b0a71016609f8aa9001a03d403c80590efa08e407883e9001217cc3c287770846171c20881ef0c561e0a09fcaa9001a1fa203ccaa9001a1fcc09f860b01e62cec554800d00f104fe554800d0e7904ae0068aa90d9d03d6554800d0f6103c63b88ab90ef9024e1f4827880f314ec39e40598efa08e41ee80590c7a1e0a02cc77d0ed208e41ee83c5155e108c1328a890f09013616789ea80970fa431e403386ea03ea00fc0050526182c0798033164a1c92006c00d01261cd430580f3000a0a4c00f86c503ba1f2401987ca803f03cc36d884d01fa00cc422400d81260014516829305420a7c14d829500a6003427685e90afe012400f860b037e03cc0258561009a1b1c01986ca809b13b42fa858f0be6171c2f882730bd615d42ab86030482063c5488a510a22143c286826904ce144c2aa812b028e01e40fe83230a6a0c3c1ab844e80971eac01987ae803f0e6c276400d803e024c002829b00a628b414a829f05420a4c02c80f10c1603cc09f800d029e012c0c7804d08e212ec07a8033031103d63cc82e90c7901363d2863d07d21e7a025c7970f4600cc0ac400d81e606fc27685eb0be217d42ab85cf0b1e15840a7818f01ea2a44528804b08b6123402683550a2200342c185990452002416a414f8d7e00cc360413f829e1e6a078c72f0e5a1abc0c7813f0c79016639487910c1603cc0198792803f024c00f8059164a13b42fa858f0f521f5412e823d049209ec388818f0d4d01663a2875d0d6613b42f985f50b8e163c3b0827907d21d6200fc09301e200143058293053603cc02c803300a6018c1fc8307003e28dc1ad830a829f03cc01987a080b3001414d829f05422c94263852d029e13b42f485f50afe163c03188950f5601640ea81e304b60874456405980c6225426388a9069e0164124827b08ba1aa20a7c6f1034e1e6a078c00505260a7c14d805301e2018c1fc83d3060e1dec51b81a8827f0fa439540f18ab61d9c3a386b5095e063c0d184d11146099409f8a888127072c078814f082e0014149816b0c1603cc049416b8eb60fdc0b5414f81e2001421f8053029e182c3e480fd0d89053e3ab875907f60f9445a40f189da0014149829f0536014c078814f0c1603cc34e87d90982194420780b3085a0fec1cc819d00aa0b6459f82c0829f0a4c39b83f502d61ce2078c0f1164a182c079869d0ded03c62f8827301e20c4c2a083f5029e05ac26e8779076310ec37543138eda1dac37487650626114426540f18e9203c43a341cb83961f540e987ca8397072c1d880530ac70a6c00241cb84c62bbc1318aa9039515761f9855c89fb014c1f984fc8ac31fc401987da87370e6c1e987388abb0a6c531455b8efe1db441e876087370e6c39b454f964a1be22a2cb250e0115062768b4d0ec20a4c14d877b02d60fd4029453f964a1dea233c41908cd14f626f84a0809f098402740d18a4e03421f6c3ef07d90b0e161800487371cd441e875d053e2d320e5c39b039512d658c84b48a771b3c3ee81e70fd114e637181dd10d114de592876c8a5b0a6c029452780e201d4205451d87e22db21e1c3cd078514661b6882e8a131f9c1f987ba899b0fac38f438388d612941c182f0821b127c20085068027107c009810d02b912e62f882730bd6168425c44c189da17ac2ba84cf04a90d1e1fc8346897f1dd41f98750897b12f41f9853c897b1dbc1f5875289731724187830d094e2b12204c40f08110c161788ac503ee02e4254409d813a0c14029407f83e601fa249c23f01f5059e3ff81670fc10b6626184c10175062627385fb0a02124c0c482d8805f245c017893e874312bc2478a8909b60e8213cc519031e108c450827888c3103c21680d3023e11820e5c4ed0bd61fcc2e587d9166a1f2a01ac4af163200d40e541fb83f611ba17cc85d10de0b3c41a40f985f203e2237c4af08de123a25bc4a5093e130c582407b8e36211c03d86dc896705ec28144b183ee291405a80b90986110428344738942128c239831e892b10dc2f1446f951e13fa070c0e108dd093e2368073015e093c01243c1895e2c64125c48f09fe1344125825c856f18b412e428985120ada070c4df01c108de27384bb08e2125425d84e700a208dc28042e385c60f941f787e6845f) (ReplayFast.packedGroup 6 0x3ac554403987ea105c154858107160e2434c84f50d36138c2eb803909e6054413180d514c2082c119853d06d606e203ac09f0252136201ac09f00ea1364268844506ca126c24084830952010c05a840f080a00d423240b587b610240e48348813f01d41ac846b152e2aa405a84a9050a027c1cb839d0ca619a40b682ed02660eea077c2e302cd027e04f8a97155202d41ac84a908d60ffc02181bb01e212ac06887e30fde1b5440083e104ae1d0a074c20309a5027e55481e1013d009e0138a8a813f2a5c142835908d62aa42548653075602d40b680e905b6027c07884e881d313940d780ef05a502d603a846b016a03c454f866904d902d61ac8a9709522aa4235840101e205f40c3842f0a920c0417f80b5095a13a40d782d301d2048a05ac0b5155211ac2508197160903c654484af06c62a5c26884d3095210dc166406f80de01d419f40eb835a07dc10182ee81c312bc58c81a904ba2a9c06f835901c203ac0d984db0436123a075c22b050e10dc0f78415160a0022070c1a9154e0d6412e84af0d4611cc011862c81b7288417085850679029e05480a704dd035e19784f481970f241538102815f137c0e882328143105c1fb80a104660a9c1e44079882e01e2056c36705160b7c146840681570e7c5014097856a2a5a00dc0ab062a0e0400d408f855a022c0b2408d853a1d5a03fc29b0a9a154a034c84b059e215202ec435017501661da8386809f0b3c459404183e6034201bc41f02120984295883b092e0ac426f83af0466035c03f40138112004a00ec41b034229f2001c01f1462000c00e838d00a60e4409f8003003a0e340758053008213b42f8859d072a0db400f8421012e038418c8037060616bc1d580ac806f0c6421080e1111e06dc25184df048e064c4b28131015e022c01b81648083000c01e801d0352088c21e801f0a2a04bc001801d0722023201ec4dd09be023a01ac0db0389007600e8003003e06841d283df084220bc01a84eb0bd600642b48477005a03c4083403596260b2421882470069007600f801d0686000c01e8aa701d6007c274814f0842038418c83ab0b5e08d402082f4807b0074001812b00b2053a00ec05d003e000c00e8199033e013c2108445023614cc01e404f82a62ccc03a831505ed00f615f831500790076001801d00d22a9c263801f08ee013c0f584d8809f1084027809b05060bcc045883e80d300741fe404f8642245c50980cb00be14a42b3837f06f6111c1a284390632284200ec01f00c6000c350801d025613bc2f585b305260edc3f1403d860606da00ec1b10ce5000e01e801f08ee0494027803d0022007c0928261003a06840018af7020202bc034838b0785025e04b84ec824b00f400f8019007a04941c5836d003a161c14484930b21049601e801f034200741ef8388809f152c0af401d803e0074027406984c2050c2df82bb063201a2051c38b0711013e01e801f08ee013c05186710632004401680f107020e4c09d8471026e2a94092842f06d104ee01e8477003e19c4078836d00a6068427885f10b3a04ec02a80ac827719c4078838100220c6422b8aab01ea137426f82af0bfa0962078c3190275028e01e801f0032028a056c7e30fde203414e8a1c8147013c0788052809f00f400f81a10abd00f600f8477007a0f7c05180ad0212152c02740ad803e13b42fa858f0bd615d405682e706f9028e01e801f0146152c029813f897a0fac1f98b250e3d028e01e805d89da17ac2ba805c811b02345928848811b1c5c1f7872080bb0df41b78558807b007c518803d003e007400f842100ba152c051812f005f0eac18c833b0b2e2aac09880af111e13dc11a401d805e07a40f5801c805f02340fc813d027e00ba02ec05d01c903c627885eb168a03c4592876480bb007c09e82e500c601740fc808d02ae04fe08f811d15ed017603182e5025e28ac27885f104e60174002829314920db4373873114461cfa02ec31906422c940e181bf000a182c30d86f70c3a0a5c07b850d0a161694290831100ba2242097c4f1012f025c2f540d1882a0cb406841078ef61c243804003820e000a092c319111e03d41b484c481eb108418c812f0815035e0ae8209094a12841b2828e812b17cc2e385f104e617ac2d0832702d1023e0fd81b280f30fdc2344069838e01fa02ccae507ea016200fc079012a023c006801f00d21ebc30584ed0be6171c07e80f3000a0a4c3ec888b0b36014c1ef83f706661fc2034c4ed0be6171c30580fd01e603fc06b8005052601a4524856105c60db41e340d7800a0a4c03487aa803f007c3fa80950c16023c00f800d082603fc11287fd0fd60eac1f4849880f3023c00f800d0da21b2c07f84ed0be209cc03c836d0d9a1b2426483e9094e05642e24095811e0034358873909da17cc2e380ff000a0a4c39d873100d229240c7873706da087a047c00d0e86182c07a84ce807b15143a1401f801a00f4047801f012a035c3f884ed0bd617cc2fa85750b8e163c092825501e61b2c13c82e307d2222c2844125801a023c3d740d7807a035c006409588ce05541c88a8916062c4a01ec7f9007a0034209831909da17ac2ab8095075614c42cb812503062a7c19f80770f6a1b540a38800812b13043a1403d801a007c01e87f8810f149436b403d96460e4420c8319149e292419f803d010e)) (q (ReplayFast.packedGroup 6 0x202c15988b505fa0bfc08484f701a201ec0a040ab87fa0be423d80aa81ab090c07783b70b7215f406a874081671d0402280ef10ba038c34a84db09ba02cc43e84af093e0c6c12e832502de125436f40b3876e212c26e85b50b6616ac2e185c9022e18ac18684230b4602cc36f4045808a21d2071c84b05260a7c54b887a808b218c440804509ce202c009885106e20442022c86310ea011444280ef09ce202c26d8ae907fa11ec12f8012808b011400940df89b6137444784f7155503760dd8a6c81a70b9400940678596019a065c263149d01d613880750bc902ce410818f10f102be1f987da8017002c2b840a18fa200a2046c0af01960f2a037c29b0119004e3fc80130fee00e601c87f500de024603287f280df1ce43e58b25145a1be40dd80090bde001414f87d88073014c09587f4803b217c1c286e0802702442cf800d81221fdc39c805300261fe43f98a2d0376003451681bb02460e2c03780390fca1f640f3801d0d9500363fc87f3001a00761308b15003a04d41b680fb047a07c410840138fe6014c39c80290f5e28b4118860b000a06ec079829300261f6441e81dd0f9606ac365401381e61954445800d002616a2048c73900a602443fc8aa903922a5c23584b70556041a048c7f30a9e1fda036c48109060a4c0dd80b2807707240504033807600ca035c8f1121a122c48e406787ae1cf2032c4af0121017603086bc80b316543aa400b8cc2002c2f584ec801718a4005805d11aa06ec02c84550cb9016600580030cc1002e2ba825300ba192c005861d0cc21684032806d00ce06ec00480130652107c33083c90a3616a2005c56f00ce01ac08a805900161972066c35100110176066805d0c961984001865c819b03342d0864f00da019c56840cd8cba0176314857501a90166033806b040100ce1988ade8063016402e80c9006200cc2b1870a806700cc02ec0c900061bd402cc01f0bde0152009c3af07560eb405f801300490156001805900aa1f6a02cc03100a60fb400187c90067157402980318062016402e80030f5200cc3d5405d8f5a00c60188059819a007a019c68b07ca2b0a018c0c90062001414f87db145a06ec002829f003e1f8c37b87d90ca2098401980578422086402081f1010610dc02e4033847a092401987de8063000c39a800300b213c42f585f30b8e17d42c785b30aea0b9412a8253006206fc3e480570c9603dc09783b700c60a5c0bf8894807f05c41308415008200fc06840c9964a1d0c59287390e6200a406484f10be209cc00f80050526034c20a85f30b8e037439f81ef1632108c21b843508960db41928b1281bb288c06cc3750e69034e0fc8a4904461cc40de873e819300a406483e90d6e00a41f9805306fa0336117852a819304f400f40c78f061dc43b483730ebd02fe011847503e602fa061c2530e7d02fe2508843094902f621984b3059102d615c80bb0a0208b426a40b395b20eda056c27f02090296130812480270984009401b8832006a04cc4dd021902460748aa880fb13b42f585f10ade09cc02dc1ff00b6132a01bca4901b20592014c73b006e00a43fd81030ffd00a601480570ffd00a601b873b005215b43fd87ff003e100c20f8a2f0df500de014807d006e15b43fd40378ffe01f439d80290cb2007c0018b25006e1bea03ec2e30ffd015e3ed800300ab044c3e6405195520d442be85f505c613ba014c7ff00a21cec081802880a31ffc3df83eb0fcd00a63fd87ff0f7e000c2b187cc804f009c2168050804f031c0698055085a0fec01381d304a203d407f4027817e031c0698b2100fa00a459080bf018e034c168840f00aa0fec05680911676029421680b300ae137427c840701920e8c076809900a6048407f844315ea0af405e844905d605d4013895713ba269c49d890d028a0332013c353085216f42918027119a038c469409987f60b641c98ada80af10b4281811b04dd00a605980bf085a2c8404880c7065a034c207805507f602b459d80990a06046426e840704ea0fec1d1813d05a2110c09082d9017a0e4c329805308920bac0ba80c3084e0d2c0ed85d50052015c05a40c38b7a16c42918565004e06544734099817e10b459080c701a6015405284f9047602ec06c8098817f10b405f8504814b10b4207835906be07b2048c0c701a602941af80a501ba031c06980ff0122103c21681ef01ce01541fb83fb15ea030c12880df027212741098674814b10b406e80a50a0a1374064818115d5037620780dd09ba03240a684f481bb10b428180dd030217f206ec42d0a06029c207842d0816029406380d306be074c18c8af4818f2c8421680c70a06141426e80c902f2069416c40c7964202fc06e8460817f029426e80c90b16224c05240b58cda269a04fc2fb018e02fc49583d91241026608e809880fb0e7415c4035806a106427a839100fa0924553871504c501f61078035806a11ac240840f07062aa40e6809e806b2aa427a8a410252134c59c84d9073a0c0c2358669090217e401a8653044e02d40c0807c81d303a4178412f8322058c229412581120852091c4190836002208dc42d014a08ec2814109939a28542458a04820f223418240e381c6081a081c00b07ad040609883b30b2d010613082190422022402040f187c6294a075c2770002110206ac00b04a502d61ae8244813f) (ReplayFast.packedGroup 6 0x5c05f801c804b1fcc04b802a8043002c3fc400d8fee002400687f50f5e00a4365818f00261fdc1bb83f30751003603287f88013007c3d8801f0042002427685f50b1e17cc2e3800b001a12bc01b86bb0ee2024c014839114e608f413d818b00f1003601280210012002c01b803900160b9439f8889001900e600f8771083a122402980db059e0fac504811f07ee08e44d34037803e1fa40108009004a002c30580f3054a1224445805305be013a004c021001200dc2578b190496097426d8666806f008400481bb003e29b43af873f0ee21ddc01380290472012a012c01f101208dc00f88028043007c404401d882e0232005c0010016007400f853a803b007c39e400b8086019400587ab09de17ac2f88273155215bc0dd81cd007100460e78aa880030004130801c8003004402a803f0002011401084ef0be200a43e78273100a010443340218022015401f82ca803b008401b832d082a149c0008011007e011400a8047063a0124300804d00a206ec10b801d010602241a682d9058a009424a828b16a6079404e405180aa019a026c32d0a0e128423684df014a125457d4049865a105424e81f103e6141c127826f030205ec0ad4047882a10ac2054037802200a4008804500aa00fc16584ef0be6171c21180010f9e045c40240018022015401f8021008a005418c8101059613bc2f985c7008e108c21a80370002127c25184df09c201cc058808b011e0e9c19c4001886a10dc26180bb000201c433f403780aa0b2c18c8085006e0ce4149836d071e112c02987db0a3a21da023c01501ea17f201fc02108d6167c0238319007d011e00880210b3e2ce42358045155212dc18e83bb065a108c0218aa903760f5c014873f01b21712021c01105c50086010859f0099008600880550fe60044023846b0086005454b8aa900422c141de8ae902e5011e02380110051011e02284f10be209cc02387ab10c2004c2978716808f01142358047090a0a4c19a4047837629b40234043802a130c0248043009a0bc40fa84b0809b004402a87f2808702e40b881f1168211cc59e81430336010c0604049817202a4022801101a60e9a022c0150781010637e8805047e1ec200ec26100ad006e1f880ae8023004420d8a2f0022009c00a8013003613b42f58045003a01040248b450e45012601384ed164a10ec411401d804e0072022c027003601442764041804e004c1f884ed14da06ec24382930df217a42dd85f10b3a009c009843b046e207441280f10092287200dc01b004e1fd200ec3b10e91006e00a866f004e12bc2478b19009a13fc2398433014e03aa008c02701a6011400f80150082004400e801b009a063402f810a809b1064257839114e602f412680b4808b01342358035004e017c39f828909de17ac022886080bf00740138015002613b42f5857500be0fc4031843b0dd62cb43554063810e1d2202fc027003a014600a87ab08761c5a026c857008300240dd801d004e00ac0208035008f005c39f4041803e1dda015c0dd001100762cf801f004e1ddc00f80270039005e00b8748802b001c00a80270e71005e03e86ea802b005400384db002e00ac5138041008e040a024c4230a31011e1ef83cd01460aac11085f70d3501060038027002e00ac00187f28057005c00a8007004e00ac1f880128057005c00380410056116400440418082005c00a8007004e0f5c27785eb0b66011c427844d0025011e0e081770e1d010600b8007002a009c0698aa903760f341eb403f896e2aa200bc007004e1fda00ac007004e218c00b8007002a00d43d58aa9037613b42f585f10ade09cc01cca6d0dd2016c39f4017802a136c0cb4015800e009c4318007004e217c00b84ef0bd60054003801f0072106c517805305861c240378004802f001c00b801f083628bc01c8591164a0f4201cc007004e034a00bc007004e217a00ac007004e000c42f4007800e005402a87dd000e01440778007002a13bc3ed805509b61da4032873f002e1d5c06f8764802f12e41498480802b001c02a80ef09ce005c01c84c709de17c42f982730b8e005402080290f021d2c3af830f10ce045c31580c7094e08f411f8423031608e4009803f0dd90106014800700aa00543f4800700aa00540ee803901de13bc2f580170f9e16cc2a1801308c617a42bf80490be6171c08b842306ea17c413985eb0aea02544338253019a288c11e81bb00821bf201cc00700aa00e439f80650e7900e6077800700aa005c27785eb0aea16cc00a8047007201341294039909e113401c404d83760024135826101c1011e0038055100901162ba85b3076e0a04129401781be03bc00982e501c900560778007001713bc08785ea800f011406f878f00521f843a080ef09b601b400380b300f60114273880b09b6137425781b3093e064c145831d06360134172806309ae09740358249050e011c0b08437092a2a2450d8017030a05ec212809f0c5a017c00a851f058a002c3e981d9053e229a026c4e7101603bc1fe82bd00a603e44f5807f00d1001e059874100f60114273880b01de136c257849f0516001c1fe82bd00a603e4026400789b612bc24f831b0366137426b825d154e20a4143836d000e1254372407b816601ec3f087d30522201a03dca9709ce03bc06a884710e20dd40558aa90392077c26d8197008a))) (q (q (ReplayFast.packedGroup 5 0x1e0d38015000e136c1e0400783660adc257849f063606cc1118b1900ca00340fa8023091e2a241d08099000e10dc19280c50bc200e2011c1b303ea12bc24f8223004613ec20081b4804700345588007082207ba00ac1a7095e005404084db0366127c01d80230d460f9c18f84d5151202dc57d403b801a07dc52283bf1511005655381a7035210f406b8263007a003428a801508de0efc5584039879204741e7403782620002001c003100d00d6001880a8063000c3f6402f80061eca015c0030e81009e0018810804b000c3e9401f80061bfa00ec003101d004e00187e08017000c369400988220002002c6630007002c00280030ada0022005c0050016000a008c31d0001002e00580110fe620ec002400b8ada001600e80050026002c55481bb07ae0f943f7400580220012009c01300161db427785eb0022043c3c2401b87560002008c01f0022006a010c3190001006e00d8b2500360324006874280371c0401880270df1006620a80008027002c3b9400f91120002001c00308d6179c00180970036008401283df09de000c0098019052606ec2f585750052030c25c800f0e690096001801300360e7c00c8021054e11fc029809b058e009419b8a5e804b0b6c24883611589006e001801900362ce401d401b8032073c00140199552000a00bc4130001004e001846b032e000c00980170016018406580008027000c2358aa9039a052c26c8053000600d400b801b09de17cc2e385eb0b420db400b800b000600d403080530036004c00c83c70051008654b80028033005c0058003006a2aa40dd805300360f5c02e40178006167c001806508d62aa428b80748027205c3d587050db2209c14c83710655000e00b801300a6006407980130006005c00584ed0bd615d412a87610eda01640bb40198062007c0d0800b00322bdc00e845f0fa9007600587e28033000c2b184ed0bd6002c39a87090e25005e00980310032007a009c013000a00242f786fc8027004c0048809000a014c0fc84fd09de17c42ce8017163212d401e851505261fa40148803143e000401787ce802f004c0028809001213f40fc8001163a00bc0508041019e2012009c809001b009c000400580162022000c7f700260004001800505361f2a000c7f901221ce43fb8001164a003437c801184c2173401840018fe61fdc000800f0e9100063fb8011167200342cf87f900022aa40dd81c9002e01f453686ea802f00343fb8aa903761de41eb83df015900363fb8021003e003401287490eee00d41fb8aa90ef206ec27685eb0be215bc1398017025a016c3754017801a00943bb80350ef22aa40dd83f70c6a) (ReplayFast.packedGroup 3 0x34014802b000e0074000801f004a0dd4008818b047e001400c8009000611ac00d814b1155006e235800d000e0e7c55482a3096e00cc01b8898801300bc003801d001a00a41ba801f0056002423e4011840a16242ba82530376070401c4009853e004c00d80088003167c0004009852614b41fc83c88003000c012800d0052001c00e8375005600ec009801b00120004253830f07aa0b5c2ef40018076004c004801b001a00a4003801d06ea05c4008849f0946000426d858b0a01004600d8005061a004401e8293068e14b201ec5ad08f100ee0068029052200c201ccaa90005008e4588015859e014a000c40d0001)) (q (ReplayFast.packedGroup 2 0x40078237083a036c01a8031002a22ca001c02f004e000c005802b002603f413e8127052603f4000800d0042005c1a08077029200a2001c02b004e001409b8001005a007c01a85510006215c16e800d006203bc1fe8022800b28c4000c001000e003400e802b003e00a40178011000a063c0054005805e) (ReplayFast.packedGroup 0 0x270006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16623 : (runProg 6 (evenMask 217) (s16623,get4 s16623 0) p16623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h76 h84 h93 h107 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R (R u61 (R Z5947 u52 52) 61) u116 116)
  have u92 := (R (R u61 (R (R Z6563 u28 28) u52 52) 61) u116 116)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s16623 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5571 u29 29) u63 63) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z7821 u52 52) u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2332,(R (R Z3919 u29 29) u93 93)⟩,⟨⟨Z270,(R (R Z5821 u45 45) u124 124),Z270,Z270⟩,(R u1 Z1672 1),(R (R (R Z2607 u116 116) u118 118) u122 122),Z4562⟩,⟨⟨(R u76 Z467 76),Z6851,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1857,(R (R Z3259 u125 125) u128 128),(R (R (R Z5234 u29 29) u63 63) u93 93)⟩,⟨⟨(R u71 Z745 71),(R (R Z7288 u52 52) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2058,Z3579,(R Z5403 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1141 7),(R u126 Z2394 126),(R Z4218 u107 107)⟩,⟨⟨(R u7 Z317 7),(R u61 Z6323 61),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1731,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4698⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z6902,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,Z1924,Z3352,(R Z5285 u45 45)⟩,⟨⟨(R u76 Z797 76),(R (R Z7459 u52 52) u116 116),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2078,Z3661,(R (R (R Z5487 u45 45) u63 63) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5696 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1205 u20 20),(R Z2453 u107 107),(R Z4322 u91 91)⟩,⟨⟨(R u7 Z336 7),Z6727,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1761,(R u117 Z2865 117),(R (R Z4958 u45 45) u91 91)⟩,⟨⟨Z654,(R (R Z7034 u52 52) u116 116),Z654,Z654⟩,(R Z1975 u118 118),Z3417,(R (R (R (R Z5338 u29 29) u90 90) u93 93) u124 124)⟩,⟨⟨Z882,Z7614,Z882,Z882⟩,Z2164,Z3757,(R (R Z5526 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5765 u45 45),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u126 Z1546 126),(R Z2501 u128 128),(R (R (R Z4415 u29 29) u93 93) u124 124)⟩,⟨⟨Z386,Z6786,Z386,Z386⟩,(R Z1816 u107 107),(R u121 Z2962 121),(R Z5030 u45 45)⟩,⟨⟨Z705,(R (R Z7170 u52 52) u116 116),Z705,Z705⟩,(R u71 Z2016 71),Z3471,(R (R Z5372 u63 63) u90 90)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z7728 u52 52) u116 116),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z2243,Z3828,(R (R (R Z5549 u29 29) u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5576 u29 29) u63 63) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R (R Z7828 u52 52) u116 116),Z1108,Z1108⟩,(R Z2344 u125 125),Z3955⟩,⟨⟨Z290,(R Z5860 u124 124),Z290,Z290⟩,(R u65 Z1695 65),Z2613,(R (R Z4590 u45 45) u107 107)⟩,⟨⟨(R u76 Z479 76),Z6864,(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1869 u116 116),Z3317,(R Z5249 u107 107)⟩,⟨⟨(R u71 Z751 71),Z7325,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2064,Z3615,(R (R (R Z5421 u29 29) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5641 u96 96) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1149 7),(R (R Z2425 u45 45) u63 63),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨(R u71 Z321 71),(R (R u61 (R Z6443 u52 52) 61) u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1749,(R Z2848 u53 53),Z4927⟩,⟨⟨(R Z621 u45 45),Z6939,(R Z621 u45 45),(R Z621 u45 45)⟩,(R (R Z1949 u46 46) u54 54),Z3359,(R (R (R Z5314 u90 90) u91 91) u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z7481 u52 52) u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2082,Z3672,(R (R (R Z5510 u29 29) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5718 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1221 84),Z2472,(R (R Z4375 u29 29) u93 93)⟩,⟨⟨(R u7 Z340 7),Z6743,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1767,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z4970 u29 29) u93 93) u107 107)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z7105 u52 52) u116 116),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u7 Z1986 7),Z3425,(R (R (R Z5344 u45 45) u90 90) u96 96)⟩,⟨⟨(R u84 Z894 84),Z7618,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z2183 u122 122),Z3763,(R (R Z5532 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5776,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1559,(R Z2506 u128 128),(R Z4430 u96 96)⟩,⟨⟨(R u65 Z421 65),(R (R Z6804 u52 52) u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1820,(R (R (R Z3069 u91 91) u107 107) u124 124),(R Z5198 u90 90)⟩,⟨⟨(R u7 Z714 7),Z7185,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2022 71),Z3498,(R Z5376 u90 90)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z7798,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z2248,Z3858,(R (R (R Z5553 u29 29) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5586 u29 29) u63 63) u93 93) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u118 118),(R (R Z7838 u52 52) u116 116),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u126 Z2380 126),Z4082⟩,⟨⟨Z295,(R u61 Z6007 61),Z295,Z295⟩,(R u65 Z1704 65),Z2656,(R Z4610 u107 107)⟩,⟨⟨Z512,(R (R Z6872 u52 52) u116 116),Z512,Z512⟩,(R (R Z1896 u45 45) u53 53),Z3325,Z5261⟩,⟨⟨Z778,Z7377,Z778,Z778⟩,Z2070,Z3620,(R (R Z5433 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5666,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1167 71),Z2435,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u71 Z328 71),(R u61 Z6639 61),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1753,(R u117 Z2854 117),(R (R (R Z4938 u29 29) u90 90) u93 93)⟩,⟨⟨Z632,(R (R Z6969 u52 52) u116 116),Z632,Z632⟩,Z1954,Z3382,(R (R (R (R Z5327 u29 29) u90 90) u93 93) u96 96)⟩,⟨⟨(R u65 Z847 65),(R (R Z7550 u52 52) u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2126 121),Z3696,(R (R (R Z5515 u29 29) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5730 u45 45) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z2479 u64 64),(R (R Z4384 u29 29) u93 93)⟩,⟨⟨(R u7 Z344 7),Z6760,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1779,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4976 u29 29) u93 93)⟩,⟨⟨Z690,(R (R Z7150 u52 52) u116 116),Z690,Z690⟩,(R u7 Z1993 7),Z3441,(R (R Z5355 u45 45) u90 90)⟩,⟨⟨Z909,(R (R Z7630 u52 52) u116 116),Z909,Z909⟩,(R Z2188 u122 122),Z3782,(R (R Z5539 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5786 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R Z1601 u91 91) u93 93) u96 96),(R u121 (R u117 Z2544 117) 121),Z4486⟩,⟨⟨(R u65 Z431 65),(R (R Z6816 u52 52) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1827,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5212 u91 91)⟩,⟨⟨(R u7 Z722 7),(R (R Z7246 u52 52) u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2041,Z3547,(R (R Z5384 u90 90) u107 107)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7806 u52 52) u116 116),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2256,Z3862,(R (R (R Z5559 u29 29) u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5608 u96 96) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1128 u118 118),(R (R Z7851 u52 52) u116 116),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u126 Z2388 126),(R Z4190 u90 90)⟩,⟨⟨(R u7 Z309 7),(R u61 Z6075 61),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1723,(R Z2664 u116 116),Z4654⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z6880,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R u117 Z1905 117),Z3335,Z5270⟩,⟨⟨(R u76 Z785 76),(R (R Z7409 u52 52) u116 116),(R u76 Z785 76),(R u76 Z785 76)⟩,Z2074,Z3651,(R Z5470 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5674 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1174 71),(R Z2448 u107 107),(R Z4302 u90 90)⟩,⟨⟨(R u71 Z332 71),Z6716,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1757,Z2860,(R (R Z4944 u45 45) u90 90)⟩,⟨⟨(R Z649 u93 93),Z7019,(R Z649 u93 93),(R Z649 u93 93)⟩,Z1965,Z3390,(R (R (R (R Z5332 u29 29) u45 45) u90 90) u93 93)⟩,⟨⟨Z859,Z7607,Z859,Z859⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3715,(R (R Z5522 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5755 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1358,Z2489,(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R u71 Z364 71),Z6773,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1797,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4990 u63 63) u96 96)⟩,⟨⟨Z701,(R (R Z7161 u52 52) u116 116),Z701,Z701⟩,(R u71 Z2007 71),Z3454,(R (R Z5364 u90 90) u107 107)⟩,⟨⟨Z935,Z7714,Z935,Z935⟩,Z2207,Z3823,(R (R (R Z5543 u29 29) u45 45) u93 93)⟩⟩,⟨⟨⟨Z262,(R (R Z5800 u107 107) u124 124),Z262,Z262⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z4518 u107 107)⟩,⟨⟨Z457,(R (R Z6827 u52 52) u116 116),Z457,Z457⟩,Z1836,Z3255,(R (R (R Z5227 u29 29) u45 45) u93 93)⟩,⟨⟨(R u71 Z733 71),Z7274,(R u71 Z733 71),(R u71 Z733 71)⟩,Z2048,Z3568,(R (R Z5394 u45 45) u90 90)⟩,⟨⟨Z1076,(R (R Z7813 u52 52) u116 116),Z1076,Z1076⟩,(R u76 Z2283 76),Z3868,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5572 u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,Z7823,Z1103,Z1103⟩,Z2334,Z3927⟩,⟨⟨Z287,(R Z5825 u45 45),Z287,Z287⟩,(R u65 Z1689 65),(R (R (R Z2608 u116 116) u118 118) u122 122),Z4566⟩,⟨⟨(R u76 Z470 76),Z6852,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1866,(R (R Z3260 u125 125) u128 128),(R (R Z5239 u45 45) u96 96)⟩,⟨⟨(R u71 Z746 71),(R (R Z7290 u52 52) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2059,Z3611,(R Z5405 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5626 u45 45) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),Z2401,(R Z4222 u45 45)⟩,⟨⟨(R u71 Z318 71),(R (R u61 (R Z6343 u52 52) 61) u116 116),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1741,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4702 u124 124)⟩,⟨⟨(R u76 Z594 76),(R (R Z6915 u52 52) u116 116),(R u76 Z594 76),(R u76 Z594 76)⟩,Z1937,Z3353,(R Z5286 u45 45)⟩,⟨⟨Z799,(R (R Z7466 u52 52) u116 116),Z799,Z799⟩,Z2079,Z3663,(R Z5489 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5708 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1209 84),Z2454,(R (R (R Z4370 u29 29) u93 93) u96 96)⟩,⟨⟨(R u7 Z337 7),(R (R Z6729 u52 52) u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1762,(R u117 Z2866 117),(R (R Z4967 u29 29) u93 93)⟩,⟨⟨Z657,(R (R Z7051 u52 52) u116 116),Z657,Z657⟩,(R Z1976 u118 118),Z3418,(R (R (R (R Z5339 u29 29) u63 63) u90 90) u93 93)⟩,⟨⟨Z884,Z7615,Z884,Z884⟩,Z2173,Z3759,(R (R Z5529 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5766 u45 45) u124 124),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R (R (R Z1547 u90 90) u93 93) u96 96),(R Z2503 u128 128),(R (R (R Z4416 u29 29) u93 93) u124 124)⟩,⟨⟨(R u1 Z389 1),Z6788,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1817 u107 107),(R u121 Z2963 121),Z5044⟩,⟨⟨(R u7 Z707 7),(R (R Z7172 u52 52) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2018 71),Z3472,(R (R Z5373 u90 90) u107 107)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R (R Z7774 u52 52) u116 116),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z2244,Z3829,(R (R (R Z5550 u29 29) u63 63) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5579 u29 29) u93 93) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1110,(R (R Z7830 u52 52) u116 116),Z1110,Z1110⟩,(R Z2345 u125 125),Z3963⟩,⟨⟨Z291,(R u61 Z5963 61),Z291,Z291⟩,(R u65 Z1698 65),Z2632,(R Z4594 u107 107)⟩,⟨⟨(R u76 Z481 76),Z6865,(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1870 u116 116),Z3319,Z5251⟩,⟨⟨Z758,Z7336,Z758,Z758⟩,Z2067,Z3616,(R (R (R Z5424 u29 29) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5661 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1158 71),(R Z2426 u63 63),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u71 Z322 71),(R u61 Z6515 61),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1750,(R Z2850 u63 63),(R Z4929 u45 45)⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z6943,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,(R (R Z1950 u46 46) u54 54),Z3372,(R (R (R Z5318 u90 90) u91 91) u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R Z7484 u52 52) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2115 121),Z3675,(R (R (R Z5511 u29 29) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5723 u107 107) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1224,(R (R Z2475 u46 46) u64 64),(R (R Z4379 u29 29) u93 93)⟩,⟨⟨(R u7 Z341 7),Z6744,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1768,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4971 u29 29) u45 45) u93 93)⟩,⟨⟨Z681,(R (R Z7126 u52 52) u116 116),Z681,Z681⟩,(R u7 Z1987 7),Z3427,(R (R Z5346 u90 90) u96 96)⟩,⟨⟨Z897,(R (R Z7621 u52 52) u116 116),Z897,Z897⟩,(R Z2185 u122 122),Z3776,(R (R (R Z5534 u29 29) u45 45) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5777 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1574 u29 29),(R u121 (R u117 Z2538 117) 121),(R (R Z4434 u96 96) u107 107)⟩,⟨⟨(R u65 Z422 65),Z6811,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1822,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R Z5200 u45 45) u90 90)⟩,⟨⟨(R u7 Z716 7),Z7195,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2023 71),Z3503,(R Z5379 u90 90)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z7799,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z2250,Z3859,(R (R (R Z5556 u29 29) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5588 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1125 u118 118),(R (R Z7844 u52 52) u116 116),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u126 Z2382 126),(R Z4086 u107 107)⟩,⟨⟨Z296,(R u61 Z6015 61),Z296,Z296⟩,Z1712,(R Z2660 u116 116),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R Z514 u12 12),Z6875,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1899,Z3326,(R Z5267 u63 63)⟩,⟨⟨(R Z779 u12 12),Z7380,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2071,Z3644,(R (R (R Z5435 u45 45) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5669,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1169 71),Z2437,(R (R Z4282 u45 45) u90 90)⟩,⟨⟨(R u71 Z329 71),(R (R u61 (R Z6647 u52 52) 61) u116 116),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1754,(R u117 Z2855 117),(R Z4941 u90 90)⟩,⟨⟨Z638,(R (R Z7007 u52 52) u116 116),Z638,Z638⟩,Z1957,Z3384,(R (R (R Z5328 u29 29) u90 90) u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z7559 u52 52) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2128 121),Z3708,(R (R (R (R Z5519 u29 29) u93 93) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5741 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z2480 u46 46) u64 64),(R (R (R Z4386 u29 29) u93 93) u107 107)⟩,⟨⟨(R u71 Z361 71),(R (R Z6762 u52 52) u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1782,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z4977 u29 29) u93 93) u124 124)⟩,⟨⟨Z692,Z7153,Z692,Z692⟩,(R u7 Z1995 7),Z3445,(R Z5356 u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R Z7671 u52 52) u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2194,Z3783,(R (R (R Z5540 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5790 u45 45) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R Z1602 u91 91) u93 93) u96 96),(R u121 (R u117 Z2550 117) 121),Z4494⟩,⟨⟨Z440,Z6822,Z440,Z440⟩,Z1829,(R u126 Z3209 126),(R (R Z5223 u29 29) u93 93)⟩,⟨⟨(R u7 Z723 7),Z7262,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2042,Z3550,(R (R (R Z5389 u63 63) u90 90) u107 107)⟩,⟨⟨(R u117 Z1056 117),Z7808,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2259,Z3863,(R (R (R Z5560 u29 29) u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5610 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),(R (R Z7852 u52 52) u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2390 126),(R (R Z4197 u29 29) u93 93)⟩,⟨⟨(R u7 Z314 7),(R u61 Z6083 61),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1724,(R u117 Z2757 117),Z4662⟩,⟨⟨(R u92 (R u76 Z584 76) 92),(R (R Z6881 u52 52) u116 116),(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,(R u117 Z1911 117),Z3337,(R Z5275 u124 124)⟩,⟨⟨Z788,(R (R Z7421 u52 52) u116 116),Z788,Z788⟩,Z2075,Z3653,(R (R Z5472 u63 63) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5677 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1175 71),(R Z2449 u107 107),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u71 Z333 71),Z6719,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1758,(R u117 Z2862 117),(R Z4946 u90 90)⟩,⟨⟨(R Z651 u93 93),(R (R Z7020 u52 52) u116 116),(R Z651 u93 93),(R Z651 u93 93)⟩,Z1968,Z3412,(R (R (R Z5333 u29 29) u90 90) u93 93)⟩,⟨⟨Z864,Z7609,Z864,Z864⟩,(R (R Z2160 u41 41) u58 58),Z3716,(R (R (R Z5523 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5758 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2491,(R (R Z4398 u29 29) u93 93)⟩,⟨⟨(R u71 Z368 71),Z6774,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1813 u107 107),(R u121 Z2955 121),Z5005⟩,⟨⟨Z702,Z7163,Z702,Z702⟩,(R u71 Z2010 71),Z3465,(R (R Z5365 u45 45) u90 90)⟩,⟨⟨(R Z938 u20 20),Z7715,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2210 u41 41) u59 59),Z3824,(R (R Z5544 u29 29) u93 93)⟩⟩,⟨⟨⟨Z267,(R (R Z5805 u107 107) u124 124),Z267,Z267⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z4526⟩,⟨⟨Z458,Z6834,Z458,Z458⟩,(R Z1839 u52 52),Z3256,(R (R Z5228 u29 29) u93 93)⟩,⟨⟨(R u71 Z739 71),Z7275,(R u71 Z739 71),(R u71 Z739 71)⟩,Z2053,Z3569,(R (R (R Z5396 u45 45) u63 63) u90 90)⟩,⟨⟨Z1079,(R (R Z7815 u52 52) u116 116),Z1079,Z1079⟩,(R u76 Z2286 76),Z3875,(R (R Z5566 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5574 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1104,(R (R Z7825 u52 52) u116 116),Z1104,Z1104⟩,Z2336,(R Z3939 u107 107)⟩,⟨⟨Z288,(R (R Z5826 u45 45) u124 124),Z288,Z288⟩,(R u65 Z1692 65),(R (R Z2611 u118 118) u122 122),(R Z4582 u124 124)⟩,⟨⟨Z473,(R (R Z6854 u52 52) u116 116),Z473,Z473⟩,(R Z1867 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z5246 u63 63) u96 96)⟩,⟨⟨(R u71 Z748 71),Z7300,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2061,Z3613,(R (R Z5407 u63 63) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5627 u45 45) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u7 Z1146 7),Z2406,(R Z4246 u124 124)⟩,⟨⟨(R u71 Z319 71),(R u61 Z6407 61),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1743,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4722 u124 124)⟩,⟨⟨Z599,Z6925,Z599,Z599⟩,(R (R Z1945 u46 46) u54 54),Z3355,(R (R Z5291 u45 45) u63 63)⟩,⟨⟨(R u76 Z802 76),Z7471,(R u76 Z802 76),(R u76 Z802 76)⟩,Z2080,Z3665,(R Z5500 u91 91)⟩⟩,⟨⟨⟨Z88,Z5710,Z88,Z88⟩,Z1212,Z2461,(R (R Z4373 u29 29) u93 93)⟩,⟨⟨(R u7 Z338 7),Z6740,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1763,Z2876,(R (R Z4968 u29 29) u93 93)⟩,⟨⟨Z663,(R (R Z7066 u52 52) u116 116),Z663,Z663⟩,(R u7 Z1981 7),Z3422,(R (R Z5341 u90 90) u96 96)⟩,⟨⟨(R Z887 u20 20),(R (R Z7616 u52 52) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2177,Z3760,(R (R (R Z5530 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨Z194,Z5768,Z194,Z194⟩,Z1553,(R Z2504 u128 128),(R (R (R Z4418 u29 29) u63 63) u93 93)⟩,⟨⟨(R u1 Z398 1),Z6789,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1818,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5045 u124 124)⟩,⟨⟨(R u7 Z710 7),Z7179,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2019 71),Z3475,(R (R Z5374 u45 45) u90 90)⟩,⟨⟨(R u84 Z1002 84),(R (R Z7780 u52 52) u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2245,Z3830,(R (R (R (R Z5551 u29 29) u45 45) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5580 u29 29) u63 63) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,(R (R Z7832 u52 52) u116 116),Z1116,Z1116⟩,(R Z2346 u125 125),(R Z4058 u90 90)⟩,⟨⟨Z293,(R u61 Z5971 61),Z293,Z293⟩,(R u65 Z1700 65),(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z4598 u107 107)⟩,⟨⟨Z484,(R (R Z6867 u52 52) u116 116),Z484,Z484⟩,Z1871,Z3321,Z5258⟩,⟨⟨Z768,Z7367,Z768,Z768⟩,Z2068,Z3618,(R (R (R Z5425 u29 29) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5663 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1163 71),Z2430,(R Z4266 u90 90)⟩,⟨⟨(R u71 Z326 71),(R (R u61 (R Z6527 u52 52) 61) u116 116),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1751,(R u117 Z2852 117),(R Z4936 u63 63)⟩,⟨⟨Z626,(R (R Z6944 u52 52) u116 116),Z626,Z626⟩,Z1951,Z3373,(R (R Z5320 u90 90) u91 91)⟩,⟨⟨(R u65 Z843 65),Z7494,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2117 121),Z3677,(R (R (R (R Z5512 u29 29) u93 93) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5725 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1227 84),(R (R Z2477 u46 46) u64 64),(R (R Z4382 u29 29) u93 93)⟩,⟨⟨(R u7 Z342 7),(R (R Z6746 u52 52) u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1770,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4972 u29 29) u93 93)⟩,⟨⟨Z684,Z7145,Z684,Z684⟩,(R u7 Z1990 7),Z3428,(R Z5353 u90 90)⟩,⟨⟨(R u84 Z903 84),(R (R Z7625 u52 52) u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z2186 u122 122),Z3778,(R (R Z5535 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5778 u63 63),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1579 u29 29) u63 63),(R u121 Z2541 121),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u65 Z424 65),Z6813,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1823,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z5202 u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R Z7200 u52 52) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2030,Z3505,(R (R Z5381 u63 63) u90 90)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z7800,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2253,Z3860,(R (R (R (R Z5557 u29 29) u93 93) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5589 u96 96) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u118 118),(R (R Z7848 u52 52) u116 116),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u126 Z2384 126),Z4098⟩,⟨⟨Z297,(R (R u61 (R Z6023 u52 52) 61) u116 116),Z297,Z297⟩,Z1718,(R Z2661 u116 116),(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R Z515 u12 12),(R (R Z6876 u52 52) u116 116),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u117 Z1900 117),Z3327,(R Z5268 u107 107)⟩,⟨⟨(R Z780 u12 12),(R (R Z7381 u52 52) u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2072,Z3645,(R (R Z5464 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5670 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1171 71),Z2441,(R (R Z4284 u45 45) u90 90)⟩,⟨⟨(R u71 Z330 71),(R (R u61 (R Z6695 u52 52) 61) u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1755,Z2856,(R Z4942 u90 90)⟩,⟨⟨(R Z646 u93 93),(R (R Z7014 u52 52) u116 116),(R Z646 u93 93),(R Z646 u93 93)⟩,Z1961,Z3385,(R (R (R Z5329 u29 29) u90 90) u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z7562 u52 52) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2136,Z3712,(R (R (R (R Z5520 u29 29) u63 63) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5745 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2482,(R (R (R Z4392 u29 29) u45 45) u93 93)⟩,⟨⟨(R u71 Z362 71),Z6764,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1787,(R (R Z2928 u118 118) u128 128),(R (R (R Z4978 u29 29) u63 63) u93 93)⟩,⟨⟨Z699,Z7154,Z699,Z699⟩,(R u7 Z1996 7),Z3446,(R (R Z5362 u63 63) u90 90)⟩,⟨⟨Z917,Z7672,Z917,Z917⟩,Z2196,Z3784,(R (R (R Z5541 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5794 u45 45) u107 107) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1614,(R u121 (R u117 Z2551 117) 121),(R Z4506 u124 124)⟩,⟨⟨Z446,Z6824,Z446,Z446⟩,Z1831,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R Z5224 u29 29) u93 93)⟩,⟨⟨(R u7 Z725 7),(R (R Z7270 u52 52) u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2044,Z3564,(R (R Z5390 u45 45) u90 90)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7810 u52 52) u116 116),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2279,Z3864,(R (R (R Z5563 u29 29) u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5617 u45 45) u96 96) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1137 7),(R u126 Z2391 126),(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R u7 Z315 7),(R u61 Z6143 61),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1726,(R u117 Z2761 117),(R Z4666 u124 124)⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R (R Z6883 u52 52) u116 116),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,(R u117 Z1914 117),Z3339,(R Z5276 u63 63)⟩,⟨⟨(R u76 Z791 76),(R (R Z7432 u52 52) u116 116),(R u76 Z791 76),(R u76 Z791 76)⟩,Z2076,Z3656,(R (R Z5474 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5678 u107 107) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R Z2450 u107 107),(R (R Z4310 u63 63) u90 90)⟩,⟨⟨Z334,Z6724,Z334,Z334⟩,Z1759,(R u117 Z2863 117),(R (R Z4951 u63 63) u90 90)⟩,⟨⟨Z652,(R (R Z7029 u52 52) u116 116),Z652,Z652⟩,(R Z1971 u118 118),Z3413,(R (R (R Z5334 u29 29) u90 90) u93 93)⟩,⟨⟨Z871,(R (R Z7610 u52 52) u116 116),Z871,Z871⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3753,(R (R (R Z5524 u29 29) u45 45) u93 93)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5759 u107 107) u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2495,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R u71 Z369 71),Z6775,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1814,(R u121 Z2956 121),(R Z5019 u124 124)⟩,⟨⟨Z703,(R (R Z7165 u52 52) u116 116),Z703,Z703⟩,(R u71 Z2012 71),Z3469,(R Z5366 u90 90)⟩,⟨⟨(R Z940 u20 20),(R (R Z7716 u52 52) u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2212 u41 41) u59 59),Z3825,(R (R Z5545 u29 29) u93 93)⟩⟩,⟨⟨⟨Z268,(R (R Z5814 u107 107) u124 124),Z268,Z268⟩,(R u1 Z1663 1),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4546 u124 124)⟩,⟨⟨Z459,(R (R Z6837 u52 52) u116 116),Z459,Z459⟩,Z1846,Z3257,(R (R Z5229 u29 29) u93 93)⟩,⟨⟨(R u71 Z740 71),(R (R Z7276 u52 52) u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2054,Z3570,(R Z5397 u90 90)⟩,⟨⟨Z1088,(R (R Z7817 u52 52) u116 116),Z1088,Z1088⟩,(R (R Z2289 u107 107) u124 124),Z3881,(R (R Z5569 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5575 u29 29) u93 93) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1107,Z7827,Z1107,Z1107⟩,(R Z2342 u125 125),Z3947⟩,⟨⟨Z289,(R (R Z5827 u45 45) u63 63),Z289,Z289⟩,(R u65 Z1694 65),(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4586 u63 63)⟩,⟨⟨(R u76 Z477 76),(R (R Z6861 u52 52) u116 116),(R u76 Z477 76),(R u76 Z477 76)⟩,(R Z1868 u116 116),(R Z3263 u125 125),Z5248⟩,⟨⟨(R u71 Z749 71),Z7313,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2062,Z3614,(R (R (R Z5420 u29 29) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5637 u63 63) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1148 7),(R (R Z2424 u45 45) u63 63),(R (R (R Z4258 u29 29) u90 90) u93 93)⟩,⟨⟨(R u71 Z320 71),(R u61 Z6419 61),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1746,Z2825,Z4926⟩,⟨⟨(R Z620 u29 29),Z6935,(R Z620 u29 29),(R Z620 u29 29)⟩,(R (R Z1948 u46 46) u54 54),Z3357,(R Z5297 u63 63)⟩,⟨⟨(R Z808 u96 96),(R (R Z7472 u52 52) u116 116),(R Z808 u96 96),(R Z808 u96 96)⟩,Z2081,Z3668,(R (R (R Z5509 u29 29) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5715 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1215 84),Z2463,(R (R Z4374 u29 29) u93 93)⟩,⟨⟨(R u7 Z339 7),Z6741,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1764,Z2878,(R (R Z4969 u29 29) u93 93)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z7080 u52 52) u116 116),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u7 Z1984 7),Z3424,(R (R Z5342 u90 90) u96 96)⟩,⟨⟨(R u84 Z891 84),Z7617,(R u84 Z891 84),(R u84 Z891 84)⟩,Z2180,Z3762,(R (R (R Z5531 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5772 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1558,(R Z2505 u128 128),(R Z4422 u96 96)⟩,⟨⟨(R u65 Z418 65),(R (R Z6791 u52 52) u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1819,(R u121 Z3055 121),(R (R (R Z5194 u29 29) u90 90) u93 93)⟩,⟨⟨(R u7 Z713 7),Z7181,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2021 71),Z3495,(R Z5375 u90 90)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R (R Z7792 u52 52) u116 116),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z2247,Z3854,(R (R (R Z5552 u29 29) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5584 u29 29) u93 93) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,(R (R Z7835 u52 52) u116 116),Z1119,Z1119⟩,(R u126 Z2377 126),Z4078⟩,⟨⟨Z294,(R u61 Z6003 61),Z294,Z294⟩,(R u65 Z1703 65),(R (R (R Z2637 u49 49) u52 52) u59 59),(R Z4602 u107 107)⟩,⟨⟨(R Z491 u90 90),Z6869,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1893 u45 45),Z3323,(R Z5260 u45 45)⟩,⟨⟨Z774,Z7370,Z774,Z774⟩,Z2069,Z3619,(R (R (R (R Z5429 u29 29) u91 91) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5665,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1165 71),Z2431,(R Z4274 u90 90)⟩,⟨⟨(R u71 Z327 71),(R u61 Z6603 61),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1752,(R u117 Z2853 117),(R (R Z4937 u90 90) u91 91)⟩,⟨⟨Z629,Z6963,Z629,Z629⟩,Z1952,Z3375,(R (R Z5324 u90 90) u91 91)⟩,⟨⟨(R u65 Z845 65),Z7549,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2119 121),Z3689,(R (R (R (R Z5513 u29 29) u45 45) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5726 u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1232 u96 96),(R (R Z2478 u46 46) u64 64),(R (R Z4383 u29 29) u93 93)⟩,⟨⟨(R u7 Z343 7),Z6757,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1773,Z2914,(R (R Z4973 u29 29) u93 93)⟩,⟨⟨Z686,Z7148,Z686,Z686⟩,(R u7 Z1992 7),Z3430,(R (R Z5354 u90 90) u107 107)⟩,⟨⟨(R u84 Z906 84),(R (R Z7628 u52 52) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z2187 u122 122),Z3780,(R (R Z5536 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5781 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R Z1600 u91 91) u93 93) u96 96),(R u121 Z2542 121),(R Z4478 u107 107)⟩,⟨⟨(R u65 Z430 65),Z6814,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1825,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z5207 u63 63) u90 90)⟩,⟨⟨(R u7 Z720 7),Z7220,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2035,Z3528,(R (R Z5383 u90 90) u107 107)⟩,⟨⟨Z1023,(R (R Z7801 u52 52) u116 116),Z1023,Z1023⟩,Z2254,Z3861,(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5607 u63 63) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u118 118),(R (R Z7849 u52 52) u116 116),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u126 Z2386 126),(R Z4114 u124 124)⟩,⟨⟨Z298,(R u61 Z6031 61),Z298,Z298⟩,Z1720,(R Z2662 u116 116),(R (R Z4642 u45 45) u124 124)⟩,⟨⟨(R Z518 u12 12),(R (R Z6879 u52 52) u116 116),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u117 Z1903 117),Z3333,(R Z5269 u45 45)⟩,⟨⟨(R Z783 u12 12),(R (R Z7393 u52 52) u116 116),(R Z783 u12 12),(R Z783 u12 12)⟩,Z2073,Z3647,(R Z5466 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5673 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1172 71),Z2443,(R Z4290 u90 90)⟩,⟨⟨(R u71 Z331 71),Z6715,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1756,Z2859,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨Z647,Z7018,Z647,Z647⟩,Z1963,Z3386,(R (R (R Z5330 u29 29) u90 90) u93 93)⟩,⟨⟨(R u65 Z856 65),Z7571,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3713,(R (R Z5521 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5754 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2485,(R (R Z4394 u29 29) u93 93)⟩,⟨⟨(R u71 Z363 71),Z6772,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1791,(R (R Z2929 u116 116) u128 128),(R (R Z4983 u45 45) u96 96)⟩,⟨⟨Z700,(R (R Z7156 u52 52) u116 116),Z700,Z700⟩,(R u7 Z1997 7),Z3452,(R Z5363 u90 90)⟩,⟨⟨Z928,(R (R Z7710 u52 52) u116 116),Z928,Z928⟩,Z2198,Z3789,(R (R (R Z5542 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨Z247,(R Z5796 u107 107),Z247,Z247⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2560,(R Z4510 u63 63)⟩,⟨⟨Z450,Z6825,Z450,Z450⟩,Z1833,Z3254,(R (R Z5225 u29 29) u93 93)⟩,⟨⟨Z728,Z7273,Z728,Z728⟩,Z2047,Z3566,(R (R Z5391 u45 45) u90 90)⟩,⟨⟨(R Z1070 u93 93),Z7812,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u76 Z2281 76),Z3866,(R (R (R (R Z5564 u29 29) u45 45) u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5618 u96 96) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1139 7),(R u126 Z2393 126),Z4214⟩,⟨⟨(R u7 Z316 7),(R u61 Z6191 61),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1729,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4686 u124 124)⟩,⟨⟨(R u92 (R u76 Z591 76) 92),(R (R Z6899 u52 52) u116 116),(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,Z1919,Z3351,(R Z5278 u107 107)⟩,⟨⟨(R u76 Z795 76),(R (R Z7442 u52 52) u116 116),(R u76 Z795 76),(R u76 Z795 76)⟩,Z2077,Z3658,(R (R Z5476 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5691 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1197,(R Z2452 u107 107),(R (R (R Z4314 u29 29) u91 91) u93 93)⟩,⟨⟨(R u7 Z335 7),Z6726,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1760,(R u117 Z2864 117),(R Z4956 u91 91)⟩,⟨⟨Z653,(R (R Z7032 u52 52) u116 116),Z653,Z653⟩,(R Z1974 u118 118),Z3415,(R (R (R Z5337 u29 29) u90 90) u93 93)⟩,⟨⟨Z873,Z7612,Z873,Z873⟩,(R (R Z2162 u46 46) u58 58),Z3756,(R (R Z5525 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5762 u45 45),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2498,(R (R (R Z4414 u29 29) u93 93) u124 124)⟩,⟨⟨(R u71 Z370 71),(R (R Z6777 u52 52) u116 116),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1815 u107 107),(R u121 Z2961 121),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨Z704,(R (R Z7168 u52 52) u116 116),Z704,Z704⟩,(R u71 Z2013 71),Z3470,(R Z5367 u90 90)⟩,⟨⟨(R Z969 u91 91),(R (R Z7725 u52 52) u116 116),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2242,Z3827,(R (R Z5548 u29 29) u93 93)⟩⟩,⟨⟨⟨Z269,(R Z5817 u45 45),Z269,Z269⟩,(R u1 Z1666 1),Z2596,(R Z4554 u107 107)⟩,⟨⟨(R Z462 u12 12),Z6849,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1855,(R (R Z3258 u125 125) u128 128),(R (R (R Z5233 u29 29) u93 93) u124 124)⟩,⟨⟨(R u71 Z742 71),(R (R Z7285 u52 52) u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2056,Z3572,(R (R Z5402 u63 63) u90 90)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7819,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2323,Z3899,(R (R (R Z5570 u29 29) u93 93) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16623 ok16623)
