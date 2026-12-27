import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s35824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 819754091852234780) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691405487) (lf 9371981922920320254016) (lf 106115691405487) (lf 106115691405487)) (node (lf 14698504347) (lf 6493947549655459119124) (lf 14698504347) (lf 14698504347))) (node (node (lf 9731907717) (lf 139648178413694) (lf 9731907717) (lf 9731907717)) (node (lf 1368201) (lf 9371765739143089799212) (lf 1368201) (lf 1368201)) (node (lf 97926681115943860034904068) (lf 1117018066141347924) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805726941351) (lf 747680007421476886) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 136353133191244) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 1117004869854134324) (lf 16040452267) (lf 16040452267)) (node (lf 120410282221763) (lf 6125012661583527231496) (lf 120410282221763) (lf 120410282221763)) (node (lf 9372026984762366017710) (lf 7674728328156437577760) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88520954912905) (lf 864791194214334518) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 1117024661197946934) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353743) (lf 5903624713299868942348) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227913) (lf 7305766433879904206896) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 136351656099868) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588751548574) (lf 8855392028460266979400) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843297) (lf 8781370836397368541204) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 819749693805658123) (lf 1663115) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 8412670155297269645356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8412670170696942895236) (lf 1144050659424714842) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876169) (lf 1071939182068957206) (lf 1876169) (lf 1876169))) (node (node (lf 10403094675) (lf 136354475368544) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 1117021362528796724) (lf 12953460911) (lf 12953460911)) (node (lf 43985633050636) (lf 6272631650169745866760) (lf 43985633050636) (lf 43985633050636)) (node (lf 974947) (lf 7305766427282834440228) (lf 974947) (lf 974947))) (node (node (lf 85232590957989897410068490) (lf 900825488791502912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 8633977048683239768122) (lf 16711622839) (lf 16711622839)) (node (lf 8855446076609772716176) (lf 675616915825278988) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3178773) (lf 936856486981271620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 10201653259) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 981894675969933340) (lf 15369281699) (lf 15369281699)) (node (lf 12953526449) (lf 9371972920119112007752) (lf 12953526449) (lf 12953526449)) (node (lf 15369789603) (lf 792714904183635988) (lf 15369789603) (lf 15369789603))) (node (node (lf 647185) (lf 136351522578484) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 7822239241346715402292) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 5460866824533992112136) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139946) (lf 828759098794573850) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117108257235091) (lf 98966247473180) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 8412580088802280210486) (lf 3557187603) (lf 3557187603)) (node (lf 7449731143) (lf 828759097586614280) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 936849888703545382) (lf 8523800631) (lf 8523800631))) (node (node (lf 17594132365324) (lf 1144024266716463176) (lf 17594132365324) (lf 17594132365324)) (node (lf 12819325083) (lf 1117019163908161594) (lf 12819325083) (lf 12819325083)) (node (lf 1744981) (lf 720652912099065868) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 936853182003937342) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7231862348606289805445) (lf 102264783036474) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 1144034160575987740) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161633475) (lf 1117015866581188684) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 7674755343157132083220) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695879) (lf 954868679756480523) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 7822284277342989189172) (lf 3288719403) (lf 3288719403)) (node (lf 13490512009) (lf 7305577260705321746440) (lf 13490512009) (lf 13490512009)) (node (lf 110621361578709332567638062) (lf 7305649331493499338784) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1252030385236402182) (lf 1035922482496585772) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 3557064724) (lf 8265096208204882935862) (lf 3557064724) (lf 3557064724)) (node (lf 62127843418185) (lf 8781505937789120135176) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523726910) (lf 792726998811541546) (lf 8523726910) (lf 8523726910))) (node (node (lf 1302679) (lf 1080987066072694880) (lf 1302679) (lf 1302679)) (node (lf 35738356244535) (lf 8412670166292385923136) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630359) (lf 7231979437793722482700) (lf 1630359) (lf 1630359)) (lf 3244331)))) (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 1008894837821472912) (lf 954862082686615580) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200686117047) (lf 7822338331533634011208) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114603739) (lf 7305604288900155785236) (lf 17114603739) (lf 17114603739))) (node (node (lf 10268844169) (lf 105562444922908) (lf 10268844169) (lf 10268844169)) (node (lf 1515685) (lf 7379562415175108132908) (lf 1515685) (lf 1515685)) (node (lf 125908377182403) (lf 1144050659022061652) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999717) (lf 792716003695263766) (lf 16711999717) (lf 16711999717))) (node (node (lf 10805715081) (lf 136353669611531) (lf 10805715081) (lf 10805715081)) (node (lf 8781505959783715651750) (lf 1117009267900710964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8043708269824413548682) (lf 7010456377123196321800) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372022478413690945710) (lf 891800693055733792) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 720660063086346376) (lf 1026920780799967286) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653869361651925158) (lf 7822284280641524072506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353741) (lf 6493920523659648335884) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178765) (lf 7305793455477668479024) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 981886979388424220) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 8486484168583169130568) (lf 1581121) (lf 1581121)) (node (lf 6510215200) (lf 6494001592850987663380) (lf 6510215200) (lf 6510215200))) (node (node (lf 81000833945388945089052676) (lf 1080958476085461003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 8486484153190006341676) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630151028807) (lf 1117024664016519264) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040009) (lf 6493974574551758274586) (lf 2040009) (lf 2040009))) (node (node (lf 12013723795) (lf 136354743804004) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 7379535399074901999670) (lf 16174686381) (lf 16174686381)) (node (lf 114912724033677) (lf 7305649318299359805448) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 7674737337554715590692) (lf 811059) (lf 811059))) (node (node (lf 981871590588432522) (lf 1035933477612863552) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622837) (lf 7822338323837052616762) (lf 16711622837) (lf 16711622837)) (node (lf 5704933395) (lf 828747003226963980) (lf 5704933395) (lf 5704933395)) (node (lf 3293461) (lf 111063023157322) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 112159246352395) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 1053952271081603100) (lf 12148056197) (lf 12148056197)) (node (lf 869299194036617376) (lf 9371981927318366765128) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442819) (lf 891813891221798932) (lf 15772442819) (lf 15772442819))) (node (node (lf 647215) (lf 136351656796214) (lf 647215) (lf 647215)) (node (lf 24741830492172) (lf 1116992775226048564) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535120453641) (lf 828739306377019400) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 909828290133966874) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 109961363914780) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 8043681236124437119030) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 792708307113869320) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 7674701309857208188966) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128799) (lf 1026937273474383956) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 1144050657277231162) (lf 105015911276699) (lf 105015911276699)) (node (lf 46734747664404) (lf 7305658327697637818380) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293473) (lf 7674737355146901635140) (lf 3293473) (lf 3293473)))) (node (node (node (lf 319495) (lf 112160387686476) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 136354743484444) (lf 12282355879) (lf 12282355879)) (node (lf 46734143692867) (lf 1117019165116121164) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911075) (lf 1071938082557329428) (lf 16040911075) (lf 16040911075))) (node (node (lf 7600842271574581133446) (lf 1035933474257109003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 8486367063997741006900) (lf 3154468903) (lf 3154468903)) (node (lf 14027399305) (lf 8781316786604770230280) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090831) (lf 747685504979615776) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671562903) (lf 864790094702706740) (lf 10671562903) (lf 10671562903)) (node (lf 12416622741) (lf 9371900852629469298742) (lf 12416622741) (lf 12416622741)) (node (lf 62128917192777) (lf 882780299661443080) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718399) (lf 7674701312056231444522) (lf 17114718399) (lf 17114718399))) (node (node (lf 53330676293663) (lf 136354743910500) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356211759) (lf 1117009268706017344) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287332425) (lf 7305793435686459179020) (lf 53332287332425) (lf 53332287332425)) (lf 3211569)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 1008911880453030032) (lf 136351521865756) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105015911309471) (lf 8486421118188385828936) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114603727) (lf 6272613642368306118676) (lf 17114603727) (lf 17114603727))) (node (node (lf 7379382255801213173892) (lf 131948911755275) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1515657) (lf 7822320301741961707564) (lf 1515657) (lf 1515657)) (node (lf 125908377215173) (lf 1117015867520712794) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974503) (lf 101165136805910) (lf 1974503) (lf 1974503))) (node (node (lf 14027071633) (lf 136354072682586) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446957) (lf 8855419039062914973748) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679437) (lf 693629115311538184) (lf 1679437) (lf 1679437)) (node (lf 7584202800) (lf 828755800930730020) (lf 7584202800) (lf 7584202800))) (node (node (lf 828750302635262088) (lf 1144014371111813174) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653868811560468630) (lf 8486367067296275890234) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085524113) (lf 7305577262904345001996) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293453) (lf 891809489148756016) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 954868679756480540) (lf 1351717) (lf 1351717)) (node (lf 35738289045536) (lf 9371927884122838220872) (lf 35738289045536) (lf 35738289045536)) (node (lf 1859683) (lf 8781397857995132813332) (lf 1859683) (lf 1859683))) (node (node (lf 112709673787525) (lf 1144008872412823596) (lf 112709673787525) (lf 112709673787525)) (node (lf 6862972516324592599178) (lf 1117018063456993324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12027736546106405347334) (lf 1117024664284954724) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 60480320979018) (lf 7305631313796454940698) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 7748434236364146507923) (lf 136354878021734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 8264979114614571089974) (lf 16174817457) (lf 16174817457)) (node (lf 112713499443340) (lf 6494001586253917896712) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 7231889380094826070054) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 918844285347528776) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 8855392020763685584954) (lf 16711622809) (lf 16711622809)) (node (lf 14698586323) (lf 7674539165976971395084) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 7305793463174249873470) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 10200776715) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 136353132675100) (lf 125906229436549) (lf 125906229436549)) (node (lf 5033746499) (lf 1117024662405906504) (lf 5033746499) (lf 5033746499)) (node (lf 6778798148) (lf 1071957876316946452) (lf 6778798148) (lf 6778798148))) (node (node (lf 1302673) (lf 136351924568071) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 7527109350565335220276) (lf 11611234469) (lf 11611234469)) (node (lf 48933166948361) (lf 630578720528236552) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929839) (lf 7231979445490303877146) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 954862087250813074) (lf 125354526933020) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282388627) (lf 8855337975369133785142) (lf 12282388627) (lf 12282388627)) (node (lf 1695943) (lf 909828288926007304) (lf 1695943) (lf 1695943)) (node (lf 2023655) (lf 882796792335859750) (lf 2023655) (lf 2023655))) (node (node (lf 10805829787) (lf 136353670168660) (lf 10805829787) (lf 10805829787)) (node (lf 1581243) (lf 8412616123096857378880) (lf 1581243) (lf 1581243)) (node (lf 14295908500) (lf 7453250294686092181516) (lf 14295908500) (lf 14295908500)) (node (lf 3162407) (lf 1071964470836396100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 119856969113690) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 139654620758044) (lf 127005875364007) (lf 127005875364007)) (node (lf 55530505183301) (lf 1117012568583127124) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 7305604289999667413014) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288473613) (lf 918844280247222283) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 7527172400960118521908) (lf 7449468967) (lf 7449468967)) (node (lf 58829979639883) (lf 6493929528659879837704) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735727) (lf 882806692772347936) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282224791) (lf 1008905282778824756) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680295) (lf 8855419040162426601526) (lf 34638307680295) (lf 34638307680295)) (node (lf 101553901283135817486237712) (lf 891787498916200456) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195139) (lf 8781532978078582079530) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164884652048) (lf 1080992563630833770) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 34638576148511) (lf 8486484164185122619456) (lf 34638576148511) (lf 34638576148511)) (node (lf 1794139) (lf 6124994653782087483412) (lf 1794139) (lf 1794139)) (lf 3162431)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422855203) (lf 900819985864507420) (lf 3422855203) (lf 3422855203)) (node (lf 140200551833775) (lf 8043735289215570313288) (lf 140200551833775) (lf 140200551833775)) (node (lf 1794207) (lf 7231844334202947633172) (lf 1794207) (lf 1794207))) (node (node (lf 614411) (lf 16644136988) (lf 614411) (lf 614411)) (node (lf 58827831894059) (lf 1117002670293975084) (lf 58827831894059) (lf 58827831894059)) (node (lf 125908377182341) (lf 1117019166055645274) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175112393) (lf 882787996242837526) (lf 16175112393) (lf 16175112393))) (node (node (lf 1543675923) (lf 1035951068658057312) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 1117015864970575924) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 44535388872717) (lf 7453205256490795139080) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194289) (lf 792723700276658212) (lf 16175194289) (lf 16175194289))) (node (node (lf 50031738740763) (lf 1008908581313708090) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 7527172404258653405242) (lf 136901614297269) (lf 136901614297269)) (node (lf 8265082710607389065360) (lf 8781316788803793485836) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3244303) (lf 936853188446388286) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 10773132750418740527108) (lf 136352327270428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575585) (lf 8486529204579442917448) (lf 12953575585) (lf 12953575585)) (node (lf 7181492323) (lf 765693306419363860) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046280383705464964) (lf 1080962874132037643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 1117024660526858284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893165251) (lf 1144050660230021222) (lf 13893165251) (lf 13893165251)) (node (lf 131407411962027) (lf 7305649328194964455450) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10182836931262867980292) (lf 136355549110384) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 747672310840082440) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 855785095410728998) (lf 1728691) (lf 1728691))) (node (node (lf 144131132739452940) (lf 1026930676404617288) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 34088820293674) (lf 1117012566838296634) (lf 34088820293674) (lf 34088820293674)) (node (lf 1728707) (lf 7010483400919983849484) (lf 1728707) (lf 1728707)) (node (lf 3195163) (lf 8781532989073698357310) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 94568201674796) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 1026940568519524380) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235326147) (lf 8486457149184428113996) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 882786896731209748) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433739) (lf 900825483422728199) (lf 1433739) (lf 1433739)) (node (lf 11879686285) (lf 1116994974249336884) (lf 11879686285) (lf 11879686285)) (node (lf 13490512069) (lf 6124985639985762959368) (lf 13490512069) (lf 13490512069)) (node (lf 61030076833871) (lf 882790195266093082) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1237015) (lf 139648178307100) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8412634131997808754742) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 7231979435594699227144) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089087) (lf 8781541983078813581350) (lf 2089087) (lf 2089087))) (node (node (lf 10671579287) (lf 136354072821850) (lf 10671579287) (lf 10671579287)) (node (lf 1581229) (lf 9371846814931498893376) (lf 1581229) (lf 1581229)) (node (lf 1728711) (lf 792710506137124876) (lf 1728711) (lf 1728711)) (node (lf 3309863) (lf 1071965570348023878) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 128653062135914) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 6863008545114027376684) (lf 12416589991) (lf 12416589991)) (node (lf 55531042021381) (lf 8855446078252865290324) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526599) (lf 7305649325995941199894) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957257) (lf 1035937872303685643) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 8412616116499787612212) (lf 12819243183) (lf 12819243183)) (node (lf 99740291233317385788735498) (lf 7674521149379438624776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485263) (lf 7231979448788838760480) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 101715094462613) (lf 1080962876816883764) (lf 101715094462613) (lf 101715094462613)) (node (lf 531458844581576726) (lf 9371972910223507357750) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 123709085573325) (lf 8781587002582412951560) (lf 123709085573325) (lf 123709085573325)) (node (lf 3318163) (lf 882806693846089776) (lf 3318163) (lf 3318163))) (node (node (lf 106113677910169) (lf 139654620971134) (lf 106113677910169) (lf 106113677910169)) (node (lf 96114251527134608856825886) (lf 1117015865775882304) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6107512858) (lf 5903651739295679725588) (lf 6107512858) (lf 6107512858)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 123708011454617) (lf 837768490630152220) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117051) (lf 1117021363334103104) (lf 140200686117051) (lf 140200686117051)) (node (lf 120410617757850) (lf 828747003763834900) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 10268778629) (lf 94560953008139) (lf 10268778629) (lf 10268778629)) (node (lf 12416589989) (lf 7379535393577343860780) (lf 12416589989) (lf 12416589989)) (node (lf 117111478853827) (lf 1117019165652992084) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 828755799991205910) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 981901276059746388) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 9371864822732938641460) (lf 12819226791) (lf 12819226791)) (node (lf 129206375243971) (lf 6272586614173472079880) (lf 129206375243971) (lf 129206375243971)) (node (lf 8855513644349823500462) (lf 882793493800976416) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 101715631349909) (lf 900819991233364022) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107859607) (lf 1144050657008795702) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556937) (lf 6051198665889813790732) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260681) (lf 7674701315354766327856) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1144014369366392860) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751483038) (lf 1117009269242888264) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332287299617) (lf 828752501322055700) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155085) (lf 864785695515344940) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1117009267363840044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670172895966150788) (lf 1117018066946654304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081609) (lf 6051252716781923729434) (lf 16712081609) (lf 16712081609))) (node (node (lf 12013707411) (lf 1035953265466703883) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 1117024661063729204) (lf 16174686383) (lf 16174686383)) (node (lf 114912724082885) (lf 6493992579054663139336) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 7674701308757696561188) (lf 974931) (lf 974931))) (node (node (lf 120409073901723) (lf 954868684320047168) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297241) (lf 8855337977568157040698) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728595) (lf 6051225687487578062860) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 107764488273988) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 9328361479) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 1008916274136809500) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953526433) (lf 8634112164368642523208) (lf 12953526433) (lf 12953526433)) (node (lf 15772475619) (lf 8781442893991406600212) (lf 15772475619) (lf 15772475619))) (node (node (lf 253963) (lf 1144013270727770164) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 8043600170231632674868) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964805) (lf 5534653800828964536328) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857655943338) (lf 7305703371390492999706) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117110136283283) (lf 100065759117340) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 8486367065097252634678) (lf 3959873587) (lf 3959873587)) (node (lf 14027448523) (lf 7231916385199915925512) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 101166210547750) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302559) (lf 136353133297740) (lf 1302559) (lf 1302559)) (node (lf 12550824107) (lf 9371981919621785370682) (lf 12550824107) (lf 12550824107)) (node (lf 48933972254741) (lf 7231862344203410636812) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211553) (lf 8781587032269226901566) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 102264783069242) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 1053965465221333020) (lf 11745419427) (lf 11745419427)) (node (lf 15235375299) (lf 8486529206778466173004) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 909808494495481876) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 954868683447631936) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 8043645206227906461748) (lf 3288719399) (lf 3288719399)) (node (lf 14027399365) (lf 7453151213295266594824) (lf 14027399365) (lf 14027399365)) (node (lf 110621361578709332299202606) (lf 828753601639006240) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 100615582834835) (lf 136350985814060) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622771) (lf 8634031089679745056822) (lf 12416622771) (lf 12416622771)) (node (lf 62128917192781) (lf 7305793433487435923464) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783983) (lf 936849888971980842) (lf 17114783983) (lf 17114783983))) (node (node (lf 1564831) (lf 136354475475040) (lf 1564831) (lf 1564831)) (node (lf 35738356244527) (lf 8486457142587358347328) (lf 35738356244527) (lf 35738356244527)) (node (lf 2023575) (lf 7305766414088694906892) (lf 2023575) (lf 2023575)) (lf 3309867)))) (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 1008911880453079192) (lf 1026919677798285340) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140200686117039) (lf 8043699260418551283784) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843407) (lf 693635712381304852) (lf 1843407) (lf 1843407))) (node (node (lf 110511187435657) (lf 116557292929052) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351817) (lf 8043645201829859950636) (lf 1351817) (lf 1351817)) (node (lf 117111747322053) (lf 8412724223781565628506) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023753) (lf 855785094336987158) (lf 15504023753) (lf 15504023753))) (node (node (lf 11879456905) (lf 136353670062164) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 9371900851529957670964) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 7231817306008113594376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 936836689329520672) (lf 1974385) (lf 1974385))) (node (node (lf 828750302635278484) (lf 1035927980054724662) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651925142) (lf 8043645209526441345082) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085556881) (lf 828743704692031500) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 882802289893998640) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 136351924568092) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 8634058121173113978952) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332220182560) (lf 828753600833699860) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 81000834017446539126980612) (lf 136350984929287) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361715875) (lf 8855419034664868462636) (lf 129204361715875) (lf 129204361715875)) (node (lf 12027628456416746422278) (lf 1144050659827368032) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1117024664420122824) (lf 828750302701420570) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14161207443) (lf 136354877718535) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 7527109351664846848054) (lf 106114751766673) (lf 106114751766673)) (node (lf 114362968260804) (lf 7453223270889304653832) (lf 114362968260804) (lf 114362968260804)) (node (lf 679987) (lf 891802892078989348) (lf 679987) (lf 679987))) (node (node (lf 981886983952621706) (lf 1080969473886650432) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953526425) (lf 1117004870256787514) (lf 12953526425) (lf 12953526425)) (node (lf 6107586627) (lf 7010456379322219577356) (lf 6107586627) (lf 6107586627)) (node (lf 3162391) (lf 114361558040656) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 16644104203) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 1080973869248479260) (lf 15369412773) (lf 15369412773)) (node (lf 1597507) (lf 8855491107652069310536) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 909828289731313684) (lf 15772442787) (lf 15772442787))) (node (node (lf 81605370723245044590002182) (lf 954865384644313146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299260428) (lf 9371765743541136310324) (lf 26391299260428) (lf 26391299260428)) (node (lf 48933166964745) (lf 7231754255613330292744) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 936849887898239002) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283269) (lf 116558433779740) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 8265042165009354391606) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 855785093397463048) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 855775194571587622) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595991) (lf 1035944472729141332) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 7527172407557188288576) (lf 105015911211163) (lf 105015911211163)) (node (lf 48384216432660) (lf 7453232280287582666764) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195173) (lf 891820484265033796) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 116558434197588) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 136354877718556) (lf 15503581351) (lf 15503581351)) (node (lf 55530505150531) (lf 1117021364139409484) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007367) (lf 5903651740395191353366) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187857) (lf 136352327852096) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 8855301945472603127860) (lf 4228243499) (lf 4228243499)) (node (lf 936859236700815496) (lf 5682272789415183171592) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090799) (lf 7305676353091263610912) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282175639) (lf 900818891721736244) (lf 12282175639) (lf 12282175639)) (node (lf 12148056213) (lf 8265123229802647207990) (lf 12148056213) (lf 12148056213)) (node (lf 53331750363153) (lf 8781532959386884407304) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204243271870) (lf 8781505956480817807402) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 53330676293661) (lf 1144039659879252068) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956087) (lf 9371900858127027437632) (lf 69823350956087) (lf 69823350956087)) (node (lf 1549291054346960968) (lf 7674737324360576057356) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3244337)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1144013269854748700) (lf 1335331) (lf 1335331)) (node (lf 140200551866551) (lf 8633995070778330677320) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114603679) (lf 6493974571253223391252) (lf 17114603679) (lf 17114603679))) (node (node (lf 106507) (lf 16643227655) (lf 106507) (lf 106507)) (node (lf 828759099600830600) (lf 8043681230626878980140) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125908377247941) (lf 8855464095949909688410) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999689) (lf 7305766419586253045782) (lf 16711999689) (lf 16711999689))) (node (node (lf 14027202705) (lf 136354072313867) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 1117012566435643444) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388921925) (lf 828750301493461000) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789599792) (lf 7305676355290286866468) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1269787) (lf 864793393237590074) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 8855301948771138011194) (lf 106115288719541) (lf 106115288719541)) (node (lf 132505178546321) (lf 7453151215494289850380) (lf 132505178546321) (lf 132505178546321)) (node (lf 3326221) (lf 936845485422542896) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 981890277923356700) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362469408) (lf 8412724213885960978504) (lf 4362469408) (lf 4362469408)) (node (lf 6913040483) (lf 6494019607249497178132) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552868493) (lf 1144008871808172043) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 8634112148975479734316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736546106338197510) (lf 1144050660095803492) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 60480320978986) (lf 720660608680460314) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1220629) (lf 136355146424426) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 8412553067204515938358) (lf 16174686353) (lf 16174686353)) (node (lf 114362968211596) (lf 828753600028393480) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023603) (lf 828759099599880230) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 954873082366558280) (lf 18143888236557) (lf 18143888236557)) (node (lf 9150449853405433594008) (lf 1117009268303364154) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14295916739) (lf 693631314334793740) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 7453367415764194721854) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221568645) (lf 10201686044) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1053958868151468060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 9372026963314640552008) (lf 13356277955) (lf 13356277955)) (node (lf 6778798116) (lf 8781505944386189901844) (lf 6778798116) (lf 6778798116))) (node (node (lf 1433745) (lf 136351925198906) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 7822257255745224917044) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852041) (lf 5682263782215928414216) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574823) (lf 855768597501820954) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230218758660702340) (lf 128653061865500) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 1117002670965063734) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 936849886690279432) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 7453376409769309945894) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829783) (lf 1144030863786229844) (lf 10805829783) (lf 10805829783)) (node (lf 1532085) (lf 8486403099391829803072) (lf 1532085) (lf 1532085)) (node (lf 117112082825364) (lf 765688908372852748) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211559) (lf 909835982286176326) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 123155503964256) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 7379508371979579588652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042054213) (lf 9371927890719907987540) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 693636811892932630) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957261) (lf 954873077803057159) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 7822320306140008218676) (lf 7449600047) (lf 7449600047)) (node (lf 99739700883462732043010058) (lf 828744803935240200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485287) (lf 891813892027105312) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 6715326495144419672198) (lf 1026919681288339508) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 1117012566569861174) (lf 34638307581975) (lf 34638307581975)) (node (lf 101553901350691461298487312) (lf 8781541966586139164680) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227907) (lf 7674737340853250474026) (lf 3227907) (lf 3227907))) (node (node (lf 87046201075363972919820304) (lf 136355146563690) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823216705591) (lf 8855419045659984740416) (lf 69823216705591) (lf 69823216705591)) (node (lf 50033349713947) (lf 6272568606372032331796) (lf 50033349713947) (lf 50033349713947)) (lf 3244351)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 918834384642424860) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833759) (lf 8412670170690432434248) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089167) (lf 7305631310497920057364) (lf 2089167) (lf 2089167))) (node (node (lf 1155211) (lf 139647305891868) (lf 1155211) (lf 1155211)) (node (lf 58827831861283) (lf 9371846803936382615596) (lf 58827831861283) (lf 58827831861283)) (node (lf 8412670172896167502018) (lf 9371981937213971415130) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974501) (lf 7674737329858134196246) (lf 1974501) (lf 1974501))) (node (node (lf 1812111379) (lf 1035951066443415563) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 9371954894725486215220) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 43985633099844) (lf 7674566185375712411656) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507191877809) (lf 855785095276511268) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738707987) (lf 1026922979823222842) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526455) (lf 7822320309438543102010) (lf 12953526455) (lf 12953526455)) (node (lf 8855378520966094717072) (lf 5682272791614206427148) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3260687) (lf 104465953390654) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 1144019866924613660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389105) (lf 8634103157169387765832) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 828759098391920660) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828891648401546) (lf 136351521865735) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1417261) (lf 1144050656337707052) (lf 1417261) (lf 1417261)) (node (lf 15503777987) (lf 1117024664687607914) (lf 15503777987) (lf 15503777987)) (node (lf 131407411765419) (lf 828753601236353050) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182981046450943836164) (lf 139654620831870) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 7527136373262611120182) (lf 3691421747) (lf 3691421747)) (node (lf 7449747535) (lf 6494019600652427411464) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 882806693175001126) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 17594132414484) (lf 1035937875659374664) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293658) (lf 1117015865373229114) (lf 34088820293658) (lf 34088820293658)) (node (lf 1728659) (lf 7231844329804901122060) (lf 1728659) (lf 1728659)) (node (lf 3244315) (lf 7674737351848366751806) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 98966248153140) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 1035947767908483100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624729795) (lf 1117009269511323724) (lf 13624729795) (lf 13624729795)) (node (lf 15369543845) (lf 8781532965983954173972) (lf 15369543845) (lf 15369543845))) (node (node (lf 1695883) (lf 900825487650652224) (lf 1695883) (lf 1695883)) (node (lf 11611185293) (lf 9371783757939645825076) (lf 11611185293) (lf 11611185293)) (node (lf 110514274869385) (lf 6493920521460625080328) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076833839) (lf 7453376403172240179226) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10256632915856606773254) (lf 810742501127651372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179428) (lf 1117004869988352054) (lf 3557179428) (lf 3557179428)) (node (lf 53331750412361) (lf 7305766411889671651336) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523792494) (lf 936839987864404006) (lf 8523792494) (lf 8523792494))) (node (node (lf 12819095707) (lf 1026943870544150624) (lf 12819095707) (lf 12819095707)) (node (lf 1482925) (lf 1117004870659440704) (lf 1482925) (lf 1482925)) (node (lf 1728663) (lf 855785093665898508) (lf 1728663) (lf 1728663)) (node (lf 3326247) (lf 1071971067906162768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 131951596986480) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 7822239236948668891180) (lf 11879637129) (lf 11879637129)) (node (lf 97926090784102505085681668) (lf 1117015867118059604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 738672808166719510) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 136352864723016) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 8486403092794760036404) (lf 16040468655) (lf 16040468655)) (node (lf 113813212455107) (lf 675614716802023432) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203773485231) (lf 7305766425083811184672) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954929289) (lf 136351522684980) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957927) (lf 1117019163639726134) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595533) (lf 1071931485487562760) (lf 132505178595533) (lf 132505178595533)) (node (lf 3350935) (lf 936849889374634032) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954585) (lf 900814488306286620) (lf 123705863954585) (lf 123705863954585)) (node (lf 96114251527134608588390430) (lf 1117018064799170624) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 50033282596890) (lf 6051225691885624573972) (lf 50033282596890) (lf 50033282596890)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 864790088797028380) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372719) (lf 1117024661869035584) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843419) (lf 7010456383720266088468) (lf 1843419) (lf 1843419))) (node (node (lf 110511187370117) (lf 100064886702108) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450149) (lf 1116994973712465964) (lf 1450149) (lf 1450149)) (node (lf 117111747289283) (lf 1117021364676280404) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 828759098526138390) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 1035944469373550603) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 8265096207105371308084) (lf 16040452263) (lf 16040452263)) (node (lf 129207314784459) (lf 6493947543058389352456) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762365821102) (lf 7453376406470775062560) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101715094446217) (lf 954863186761908278) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841239) (lf 7379562422871689527354) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178579145) (lf 6124985642184786214924) (lf 132505178579145) (lf 132505178579145)) (node (lf 3293449) (lf 855780692129726512) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 864793387331960860) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588483047582) (lf 9371900862525073948744) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510280784) (lf 7231862348601457147924) (lf 6510280784) (lf 6510280784))) (node (node (lf 42334217805837) (lf 1035922479140667403) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 8265123224305089069100) (lf 129204361732267) (lf 129204361732267)) (node (lf 8412670172896167501956) (lf 1117019166458298464) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040049) (lf 6125039693076896153626) (lf 2040049) (lf 2040049))) (node (node (lf 14161191059) (lf 1080989262411497483) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 1144050656874577972) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082829) (lf 828752500516749320) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 855774095059959844) (lf 974899) (lf 974899))) (node (node (lf 120409073868947) (lf 981890282084319296) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 1117002671233499194) (lf 12953526453) (lf 12953526453)) (node (lf 6107603027) (lf 6125012663782550487052) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 936857586492899398) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 100064618266635) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 1026930672914726940) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953460897) (lf 8855473093253559795784) (lf 12953460897) (lf 12953460897)) (node (lf 15504007363) (lf 855785094202769428) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 981884783653765174) (lf 385055) (lf 385055)) (node (lf 26391299309604) (lf 8264961099116549947444) (lf 26391299309604) (lf 26391299309604)) (node (lf 40136939708425) (lf 5682227753418909384712) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207784521898) (lf 855785094605422618) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 99516071190661) (lf 102264782405660) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 1116998272918487094) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 7305703361494888349704) (lf 14027448519) (lf 14027448519)) (node (lf 17114800375) (lf 1071957877524906022) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214846491) (lf 981901277200597076) (lf 2214846491) (lf 2214846491)) (node (lf 12550758555) (lf 1117021362931449914) (lf 12550758555) (lf 12550758555)) (node (lf 48384216547396) (lf 738667310608580620) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244321) (lf 1071961172301512766) (lf 3244321) (lf 3244321)))) (node (node (node (lf 73735) (lf 105563317338119) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 136354475016220) (lf 12282290339) (lf 12282290339)) (node (lf 8338874188302428700867) (lf 8855464088253328293964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 531485236082262086) (lf 8781559987581718446100) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1695903) (lf 981890281211904064) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 8265006135112823734324) (lf 4228259887) (lf 4228259887)) (node (lf 114912455598217) (lf 7674512142180183867400) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090855) (lf 7305658338692754096160) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268893331) (lf 819754098428919860) (lf 10268893331) (lf 10268893331)) (node (lf 12148170917) (lf 8855392018564662329398) (lf 12148170917) (lf 12148170917)) (node (lf 53331750395921) (lf 7453367386077380771848) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204310388927) (lf 101166478983210) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1318945) (lf 1035953268822163556) (lf 1318945) (lf 1318945)) (node (lf 35738356244511) (lf 8634031095177303195712) (lf 35738356244511) (lf 35738356244511)) (node (lf 16577519767) (lf 855760900920426508) (lf 16577519767) (lf 16577519767)) (lf 3326251)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 1008911880453079184) (lf 1035926877187244060) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117023) (lf 8265060189303468556360) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089185) (lf 8781343814799604269076) (lf 2089185) (lf 2089185))) (node (node (lf 13490069641) (lf 123154362794012) (lf 13490069641) (lf 13490069641)) (node (lf 1515697) (lf 1116998272247398444) (lf 1515697) (lf 1515697)) (node (lf 125907840344261) (lf 8486511200076538052698) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 909828289865531414) (lf 1892581) (lf 1892581))) (node (node (lf 14026940553) (lf 1144030862913814612) (lf 14026940553) (lf 14026940553)) (node (lf 62125695688749) (lf 8412697181293080428596) (lf 62125695688749) (lf 62125695688749)) (node (lf 8634058124478226456714) (lf 7305604282303086018568) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856716849) (lf 828753601907441700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 828746454143238280) (lf 1080963976328511542) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 8265006138411358617658) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178579089) (lf 7010429357724455305228) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244301) (lf 7453376415266868084784) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 1144016568389681180) (lf 15235113123) (lf 15235113123)) (node (lf 4362584112) (lf 8855419050058031251528) (lf 4362584112) (lf 4362584112)) (node (lf 15101206689) (lf 7231871355800711905300) (lf 15101206689) (lf 15101206689))) (node (node (lf 81000834017453136398098442) (lf 136350985674796) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167055019) (lf 1117012565898772524) (lf 129205167055019) (lf 129205167055019)) (node (lf 98531217785703672605851654) (lf 1117019166726733924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 7010483408616565243930) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 136354877988966) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 7822257256844736544822) (lf 132503030833297) (lf 132503030833297)) (node (lf 936861435992506508) (lf 738665111585325064) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 64877763379250) (lf 936838888352776228) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 981886983751221386) (lf 136352327991360) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711688377) (lf 8265096210403906191418) (lf 16711688377) (lf 16711688377)) (node (lf 6107586579) (lf 7231817308207136849932) (lf 6107586579) (lf 6107586579)) (node (lf 3211543) (lf 1071971072872398928) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 10200776711) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 136352864206876) (lf 15369281669) (lf 15369281669)) (node (lf 4765294659) (lf 1117021363870974024) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 936849887495585812) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187979) (lf 1035930175722176523) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 7084387492795500675124) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852101) (lf 7305541231908302716936) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574827) (lf 101165405241370) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 810731505810817156) (lf 119856968712220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550856883) (lf 8412616117599299239990) (lf 12550856883) (lf 12550856883)) (node (lf 1695947) (lf 882806691161735176) (lf 1695947) (lf 1695947)) (node (lf 2089207) (lf 8781505954281794551846) (lf 2089207) (lf 2089207))) (node (node (lf 4228112411) (lf 1053958871238656084) (lf 4228112411) (lf 4228112411)) (node (lf 102816351084699) (lf 7822320312737077985344) (lf 102816351084699) (lf 102816351084699)) (node (lf 117112149942421) (lf 828755799320117260) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227941) (lf 8781541999571487998020) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122439) (lf 116558434230356) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 136355146186780) (lf 15503646887) (lf 15503646887)) (node (lf 55531042021443) (lf 1117024662674341964) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007335) (lf 828747003898052630) (lf 15504007335) (lf 15504007335))) (node (node (lf 1140957193) (lf 136352327884864) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1116998272784269364) (lf 7449468971) (lf 7449468971)) (node (lf 1663051) (lf 5903633718300100444168) (lf 1663051) (lf 1663051)) (node (lf 140203907735783) (lf 7305703374689027883040) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488019) (lf 954862087250280500) (lf 100615985488019) (lf 100615985488019)) (node (lf 828761849185206420) (lf 8412697182392592056374) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 62128917192721) (lf 7453376393276635529224) (lf 62128917192721) (lf 62128917192721)) (node (lf 3162371) (lf 7305793452179133595690) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293649) (lf 136354878128230) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823350956079) (lf 8265123235300205346880) (lf 69823350956079) (lf 69823350956079)) (node (lf 189121973354568) (lf 891789697939456012) (lf 189121973354568) (lf 189121973354568)) (lf 3260721)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 837769590141796380) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 8855355999663247949896) (lf 140200551866543) (lf 140200551866543)) (node (lf 1794255) (lf 828750302298767380) (lf 1794255) (lf 1794255))) (node (node (lf 221195) (lf 16644104220) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 8412616112101741101100) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 1117018066544001114) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040039) (lf 855766398478565398) (lf 2040039) (lf 2040039))) (node (node (lf 7674638256168252833928) (lf 136354072715354) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 9371927873127721943092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388921869) (lf 7231844327605877866504) (lf 44535388921869) (lf 44535388921869)) (node (lf 7583957040) (lf 765702102512386084) (lf 7583957040) (lf 7583957040))) (node (node (lf 50029859676187) (lf 900822190256619578) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639157) (lf 1116998273186922554) (lf 12416639157) (lf 12416639157)) (node (lf 132506252353681) (lf 7674512144379207122956) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162383) (lf 882809992917844030) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1008911876090232860) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575609) (lf 1117015866312753224) (lf 12953575609) (lf 12953575609)) (node (lf 7181475939) (lf 828755799856988180) (lf 7181475939) (lf 7181475939))) (node (node (lf 774698310208405636) (lf 864790088797028363) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633913991695816810634) (lf 1117019162968637484) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490512067) (lf 1117021365884239974) (lf 13490512067) (lf 13490512067)) (node (lf 58830449360938) (lf 6272631660065350516762) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 29139004465171) (lf 136355146457194) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607889) (lf 8486340043499488362550) (lf 132504104607889) (lf 132504104607889)) (node (lf 1695823) (lf 7231871349203642138632) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7305703377987562766374) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 981894680130830408) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 9371900854828492554298) (lf 1531963) (lf 1531963)) (node (lf 14295916691) (lf 6272613637970259607564) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 7674728344649111994430) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 94568201642028) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 136353669611548) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 1144050658216755272) (lf 13624713411) (lf 13624713411)) (node (lf 55531914428452) (lf 7305793440084505690132) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695889) (lf 136351924568075) (lf 1695889) (lf 1695889)) (node (lf 11611234445) (lf 8264979113515059462196) (lf 11611234445) (lf 11611234445)) (node (lf 396360752573235268) (lf 5903624711100845686792) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 62129856897071) (lf 8781505947684724785178) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954862087049461892) (lf 131951596797980) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 9371846809433940754486) (lf 12550824083) (lf 12550824083)) (node (lf 1958095) (lf 101164197281800) (lf 1958095) (lf 1958095)) (node (lf 2023607) (lf 7674737338654227218470) (lf 2023607) (lf 2023607))) (node (node (lf 12819112095) (lf 1026940572009267290) (lf 12819112095) (lf 12819112095)) (node (lf 1532077) (lf 8855337980866691924032) (lf 1532077) (lf 1532077)) (node (lf 117112082825364) (lf 828759097855049740) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227943) (lf 936857580050448454) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 125354527252580) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 8264952087519248678956) (lf 12416508069) (lf 12416508069)) (node (lf 55531042086981) (lf 8412724220483030745172) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 7305631311597431685142) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214731785) (lf 954873077803057163) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 8043681235024925491252) (lf 11879702699) (lf 11879702699)) (node (lf 99740291179273090748661770) (lf 7231799291609604079624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 936849888300892192) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 88520954929301) (lf 1035926880543096884) (lf 88520954929301) (lf 88520954929301)) (node (lf 65425170161703) (lf 1117015865104793654) (lf 65425170161703) (lf 65425170161703)) (node (lf 101553901350691461298454544) (lf 909801897425715208) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3252619) (lf 891806190613872682) (lf 3252619) (lf 3252619))) (node (node (lf 10625756967207516225552) (lf 136355549216880) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823216672815) (lf 1117012567240949824) (lf 69823216672815) (lf 69823216672815)) (node (lf 6107578442) (lf 7453160227091591118868) (lf 6107578442) (lf 6107578442)) (lf 3277119)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 954863182198259740) (lf 11208532131) (lf 11208532131)) (node (lf 7084410014100092207262) (lf 8486457146985404858440) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2089119) (lf 7453205263087864905748) (lf 2089119) (lf 2089119))) (node (node (lf 1269899) (lf 810742499986800684) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1117004869317263404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7822338331541218279556) (lf 1117021365078933594) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983305) (lf 891795195497594902) (lf 16711983305) (lf 16711983305))) (node (node (lf 1812127763) (lf 136354475016199) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 1117018063993864244) (lf 11879702701) (lf 11879702701)) (node (lf 43985633099788) (lf 720650713075810312) (lf 43985633099788) (lf 43985633099788)) (node (lf 16174948529) (lf 936849888569327652) (lf 16174948529) (lf 16174948529))) (node (node (lf 85231410240267290920763402) (lf 136351925338170) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288719513) (lf 8412616119798322495546) (lf 106115288719513) (lf 106115288719513)) (node (lf 8855446076609906966672) (lf 828744804203675660) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3293455) (lf 1071961177267748926) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 918844280247222300) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691389089) (lf 8855464086054305038408) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 7231916391796985692180) (lf 15772459235) (lf 15772459235))) (node (node (lf 918828891447050372) (lf 136351522545716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055131685) (lf 6863008549512073887796) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 1144050660498456682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129207851638955) (lf 7305658335394219212826) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10182981059645083369476) (lf 139654620864638) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959857203) (lf 7822284278442500816950) (lf 3959857203) (lf 3959857203)) (node (lf 5302214727) (lf 828755799051681800) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 891813892429758502) (lf 2023543) (lf 2023543))) (node (node (lf 17594132414476) (lf 1080973871933161544) (lf 17594132414476) (lf 17594132414476)) (node (lf 32438948806682) (lf 1117018064396517434) (lf 32438948806682) (lf 32438948806682)) (node (lf 14698569923) (lf 7305631306099873546252) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 891817185730150462) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 98966248185908) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1080983764853276700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161600707) (lf 9371900864724097204300) (lf 14161600707) (lf 14161600707)) (node (lf 125909249589412) (lf 7674737328758622568468) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1302663) (lf 954868679756480519) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 7379562419573154644020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399367) (lf 828743704423596040) (lf 14027399367) (lf 14027399367)) (node (lf 69826438324303) (lf 7674737332057157451802) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1252017190627065862) (lf 900814493675225132) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557179412) (lf 9371864823832450269238) (lf 3557179412) (lf 3557179412)) (node (lf 62128917192783) (lf 7674701293364533772296) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826908110910) (lf 828759099868315690) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1302683) (lf 1035951069798908000) (lf 1302683) (lf 1302683)) (node (lf 105565599989932) (lf 8043735284817523802176) (lf 105565599989932) (lf 105565599989932)) (node (lf 14161600663) (lf 936849886958714892) (lf 14161600663) (lf 14161600663)) (lf 3162411))) (node (node (node (lf 1188989884648439812) (lf 16644243591) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1450151) (lf 8043600165833586163756) (lf 1450151) (lf 1450151)) (node (lf 97926681079912863791333380) (lf 9371954912317672259668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 828753600967917590) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436088337) (lf 136352864755784) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 1117002670830846004) (lf 11745452199) (lf 11745452199)) (node (lf 120410416455883) (lf 5903651732698609958920) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452463) (lf 855771896036704288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349911) (lf 1144013271600185396) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957911) (lf 9371981917422762115126) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573321) (lf 5534689831825006821388) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 101166881636400) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454623) (lf 981879282806915100) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251522628260181950494) (lf 9371972915721065496640) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14698569931) (lf 6125012668180596998164) (lf 14698569931) (lf 14698569931)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 864779649745617040) (lf 900818886352863260) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691372703) (lf 1144050657679884352) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101288655) (lf 7231817312605183361044) (lf 15101288655) (lf 15101288655))) (node (node (lf 13490004101) (lf 105557411463179) (lf 13490004101) (lf 13490004101)) (node (lf 12416491657) (lf 9371783753541599313964) (lf 12416491657) (lf 12416491657)) (node (lf 125907840311491) (lf 1117024663211212884) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175128805) (lf 7305703369191469744150) (lf 16175128805) (lf 16175128805))) (node (node (lf 14026940557) (lf 136353670029396) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 8855392017465150701620) (lf 16040583343) (lf 16040583343)) (node (lf 129207314768067) (lf 828747002958528520) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372026984762097385646) (lf 7674737335355692335136) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6789122479188201341064) (lf 981884784526180406) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 7527136375461634375738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912724066449) (lf 6272559594774731063308) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326217) (lf 8781505959779352690736) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 900822184887795740) (lf 12013854883) (lf 12013854883)) (node (lf 9371806279240076607646) (lf 8412697192288196706376) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510280736) (lf 6272640663966070390804) (lf 6510280736) (lf 6510280736))) (node (node (lf 80999653353768227677749252) (lf 1053936879865249836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 8412697176895033917484) (lf 129204227498147) (lf 129204227498147)) (node (lf 1630279) (lf 1117021365481586784) (lf 1630279) (lf 1630279)) (node (lf 1974473) (lf 6272613645666841002010) (lf 1974473) (lf 1974473))) (node (node (lf 10403111059) (lf 136354743771236) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 7084387493895012302902) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 7231862342004387381256) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 8781505953182282924068) (lf 811091) (lf 811091))) (node (node (lf 837756402512576650) (lf 1026926278358106176) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622745) (lf 9371846811632964010042) (lf 12416622745) (lf 12416622745)) (node (lf 5704933443) (lf 6272586616372495335436) (lf 5704933443) (lf 5704933443)) (node (lf 3277077) (lf 108863999901766) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 109960223064075) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 1035937872303685660) (lf 15369347237) (lf 15369347237)) (node (lf 106115288670369) (lf 1117019164847685704) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 882806691967041556) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 136351656763446) (lf 647199) (lf 647199)) (node (lf 26391299309580) (lf 8855256909476329340980) (lf 26391299309580) (lf 26391299309580)) (node (lf 48933703852103) (lf 5903588682303826657288) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071985919098699946) (lf 891813891624452122) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117108257235077) (lf 105563317338140) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550840499) (lf 7822320307239519846454) (lf 12550840499) (lf 12550840499)) (node (lf 1712335) (lf 7453277314084833198088) (lf 1712335) (lf 1712335)) (node (lf 2040055) (lf 7231979452087373643814) (lf 2040055) (lf 2040055))) (node (node (lf 2214846487) (lf 1008922874964869204) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 1117024661466382394) (lf 105015911276715) (lf 105015911276715)) (node (lf 48384216547348) (lf 828753600296828940) (lf 48384216547348) (lf 48384216547348)) (node (lf 3277089) (lf 7453376426261984362564) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 109961364430920) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 1080989262411497500) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 1117018065604477004) (lf 1613893) (lf 1613893)) (node (lf 531485236082262054) (lf 936830092259754004) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1695919) (lf 1008911876090232839) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 8412580087702768582708) (lf 7449485359) (lf 7449485359)) (node (lf 13490495625) (lf 666607517547266056) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735787) (lf 7674593220167616217120) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985504407) (lf 837768496938434612) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170901) (lf 1117009268034928694) (lf 12148170901) (lf 12148170901)) (node (lf 62127843418129) (lf 7674728314962298044424) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114783935) (lf 7231979454286396899370) (lf 17114783935) (lf 17114783935))) (node (node (lf 35736342749213) (lf 1080989265095950436) (lf 35736342749213) (lf 35736342749213)) (node (lf 69823350956091) (lf 8855392024062220468288) (lf 69823350956091) (lf 69823350956091)) (node (lf 135254024700054) (lf 8781505939988143390732) (lf 135254024700054) (lf 135254024700054)) (lf 3178801)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 8265006124671624741008) (lf 1080962874132037660) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911309487) (lf 8412634141893413404744) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843359) (lf 6125039689778361270292) (lf 1843359) (lf 1843359))) (node (node (lf 13490135177) (lf 126450682527755) (lf 13490135177) (lf 13490135177)) (node (lf 1450121) (lf 7527172396562072010796) (lf 1450121) (lf 1450121)) (node (lf 112713432342661) (lf 8855446081551400173658) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712081639) (lf 936849887629803542) (lf 16712081639) (lf 16712081639))) (node (node (lf 11879587985) (lf 1035947767908483083) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 8486484157588052852788) (lf 62126769446959) (lf 62126769446959)) (node (lf 8634058124478159274122) (lf 7674539163777948139528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584202832) (lf 7305658340891777351716) (lf 7584202832) (lf 7584202832))) (node (node (lf 828750302635278472) (lf 136351656902710) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361651826838) (lf 8412580091001303466042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132506252353737) (lf 7231790286609372577804) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260685) (lf 7674737344151785357360) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 900825483422728220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362584096) (lf 1117012567777820744) (lf 4362584096) (lf 4362584096)) (node (lf 15101198496) (lf 7453232284685629177876) (lf 15101198496) (lf 15101198496))) (node (node (lf 81000834017453136196747268) (lf 136350985707564) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129205167022243) (lf 1117015864433705004) (lf 129205167022243) (lf 129205167022243)) (node (lf 12027736542807803314182) (lf 1117021365750022244) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076604459) (lf 7231844337501482516506) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161240211) (lf 136354877718539) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 8043618185729653817398) (lf 12953460881) (lf 12953460881)) (node (lf 114362968260748) (lf 8781388844198808289288) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023651) (lf 828755801064947750) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 1144019868669952064) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184537) (lf 8412670162993851039802) (lf 136902151184537) (lf 136902151184537)) (node (lf 1745107) (lf 7305604284502109274124) (lf 1745107) (lf 1745107)) (node (lf 3227927) (lf 130854232637528) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000343173) (lf 10201653276) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 954875276826345500) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730115) (lf 9371999941716876279880) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 101165002588180) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 1053944576715079738) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 7379535397975390371892) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 7453115184498247565320) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929871) (lf 1071957876719599642) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 954846693886673028) (lf 123155503644700) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388643) (lf 8486403093894271664182) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 891813890416492552) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 7305793449980110340134) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228112407) (lf 1080980469002928212) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 8043681241621995257920) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14295908548) (lf 7305676342096147333132) (lf 14295908548) (lf 14295908548)) (node (lf 3309861) (lf 936856480538820676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 119856969080922) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 136355548889116) (lf 127005338427555) (lf 127005338427555)) (node (lf 46734412161093) (lf 1144050658485190732) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 7010456384819777716246) (lf 16577847527) (lf 16577847527))) (node (node (lf 2214731789) (lf 918844280247222279) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 9371810779537410097204) (lf 4228243495) (lf 4228243495)) (node (lf 58829979623499) (lf 6051207670890045292552) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735759) (lf 855785095008075808) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282159251) (lf 981883685014552628) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 8486484158687564480566) (lf 1499191) (lf 1499191)) (node (lf 101553310987325458780586000) (lf 7674737322161552801800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3187075) (lf 882798991359115306) (lf 3187075) (lf 3187075))) (node (node (lf 10625612834976808796176) (lf 1144040759390879846) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 34638576148527) (lf 8412697187890150195264) (lf 34638576148527) (lf 34638576148527)) (node (lf 189122443157576) (lf 5682272796012252938260) (lf 189122443157576) (lf 189122443157576)) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 864791188308672540) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866527) (lf 1117004871196311624) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089179) (lf 7010483405318030360596) (lf 2089179) (lf 2089179))) (node (node (lf 352267) (lf 16643227659) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 8486403088396713525292) (lf 58827831877675) (lf 58827831877675)) (node (lf 125907840311429) (lf 9371972930014716657754) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892553) (lf 7305793441184017317910) (lf 1892553) (lf 1892553))) (node (node (lf 1204243) (lf 1144034161448697946) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 8855446060660679245876) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 42336231399437) (lf 7305631303900850290696) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194321) (lf 7305703376888051138596) (lf 16175194321) (lf 16175194321))) (node (node (lf 50031738724379) (lf 954865385785163834) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107974297) (lf 9371810782835944980538) (lf 101717107974297) (lf 101717107974297)) (node (lf 8855446076609906966728) (lf 666609716570521612) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3211535) (lf 891817192172601406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 1035933474257109020) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953575601) (lf 9371954905720602493000) (lf 12953575601) (lf 12953575601)) (node (lf 6778806339) (lf 7231889370199221420052) (lf 6778806339) (lf 6778806339))) (node (node (lf 918813498284261508) (lf 1035926877187244043) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8633913990596238000266) (lf 1117021361991925804) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503794375) (lf 1117024664419172454) (lf 15503794375) (lf 15503794375)) (node (lf 131407411962059) (lf 6493992588950267789338) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801187861) (lf 136355549077616) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 1116994974383554614) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5436465227) (lf 7305658325498614562824) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 792724799788285990) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 1008916277895102536) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 8855419042361449857082) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794259) (lf 828750301761896460) (lf 1794259) (lf 1794259)) (node (lf 3162395) (lf 882809986475393086) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 94568200896523) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199971) (lf 1144030862041055260) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161584323) (lf 8043735291414593568844) (lf 14161584323) (lf 14161584323)) (node (lf 6778552356) (lf 7453367392674450538516) (lf 6778552356) (lf 6778552356))) (node (node (lf 1302667) (lf 136351925231674) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 8855274923874838855732) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 6051198663690790535176) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324327) (lf 7305793443383040573466) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954862087250813060) (lf 16644243484) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6863008549520194945170) (lf 7822338321638029361206) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 1071957875511640072) (lf 1712209) (lf 1712209)) (node (lf 16712122552) (lf 891803991590617126) (lf 16712122552) (lf 16712122552))) (node (node (lf 1319071) (lf 1080983767537811546) (lf 1319071) (lf 1319071)) (node (lf 1581237) (lf 1117002671636152384) (lf 1581237) (lf 1581237)) (node (lf 14295793812) (lf 7305703363693911605260) (lf 14295793812) (lf 14295793812)) (node (lf 3260711) (lf 8781587036667273412678) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188959098322862084) (lf 126454038847590) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368229) (lf 1116991675177533484) (lf 1368229) (lf 1368229)) (node (lf 55530505150469) (lf 8486511196778003169364) (lf 55530505150469) (lf 55530505150469)) (node (lf 15503777959) (lf 720658409657204758) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473609) (lf 1008916274136809483) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 8265042163909842763828) (lf 11879702695) (lf 11879702695)) (node (lf 99740291233317385855918090) (lf 7305586267904576503816) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994799) (lf 101165807894560) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84122774184073) (lf 1053941279052611636) (lf 84122774184073) (lf 84122774184073)) (node (lf 531458844581576742) (lf 1117018064128081974) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 114912858317001) (lf 936823495189987336) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293443) (lf 855785096081817648) (lf 3293443) (lf 3293443))) (node (node (lf 10625756967207516209168) (lf 1144046256949018736) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 96111964126363120197550110) (lf 9371927879724791709760) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6107578394) (lf 8781325800401094754324) (lf 6107578394) (lf 6107578394)) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 981884780365135900) (lf 11476967587) (lf 11476967587)) (node (lf 9371810785588751548590) (lf 8634031099575349706824) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1144037465285836958) (lf 720657310145576980) (lf 1144037465285836958) (lf 1144037465285836958))) (node (node (lf 1400971) (lf 819749699241558060) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 8265096202707324796972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412634141899923931268) (lf 1117024663613866074) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040037) (lf 936831191771381782) (lf 2040037) (lf 2040037))) (node (node (lf 10134659219) (lf 136354475335776) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 1117019163505508404) (lf 132503030849709) (lf 132503030849709)) (node (lf 42336164282380) (lf 6125057697579801018376) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507124760752) (lf 7231979450987862016036) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590831888008332066826) (lf 1144016570135068730) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639129) (lf 8486403096093294919738) (lf 12416639129) (lf 12416639129)) (node (lf 8855446076609906933904) (lf 7305586270103599759372) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3326223) (lf 891820490707484740) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 954873077803057180) (lf 12148056227) (lf 12148056227)) (node (lf 106115691323553) (lf 1117018065336041544) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 7453277320681902964756) (lf 15369789635) (lf 15369789635))) (node (node (lf 253969) (lf 136351521865739) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 7084369478396991160372) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 1144050660901109872) (lf 1646665) (lf 1646665)) (node (lf 130857656139978) (lf 7305676349792728727578) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 99516071190675) (lf 94568200896540) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187619) (lf 8043645207327418089526) (lf 3557187619) (lf 3557187619)) (node (lf 7449731147) (lf 7305676339897124077576) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 909828290939273254) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944663597068) (lf 136352864862280) (lf 15944663597068) (lf 15944663597068)) (node (lf 12819325099) (lf 9371972912422530613306) (lf 12819325099) (lf 12819325099)) (node (lf 14698569875) (lf 7453205258689818394636) (lf 14698569875) (lf 14698569875)) (node (lf 3326235) (lf 8781541996272953114686) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221798021) (lf 100065759813686) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 136354072313884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235342531) (lf 1117012568046256204) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 891794095985967124) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 954868683179196480) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 7527136372163099492404) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 7231790284410349322248) (lf 114912455614601) (lf 114912455614601)) (node (lf 110620845065368920025317422) (lf 891797394520850458) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1252030384766599174) (lf 954857689203769388) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 29140413874196) (lf 8043735279319965663286) (lf 29140413874196) (lf 29140413874196)) (node (lf 53331750395977) (lf 855758701897170952) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523792446) (lf 7305703380186586021930) (lf 8523792446) (lf 8523792446))) (node (node (lf 12819095703) (lf 1053965468308422752) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 2023623) (lf 101164465717260) (lf 2023623) (lf 2023623)) (lf 3195179))) (node (node (node (lf 1188989885118226438) (lf 16644243595) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1515687) (lf 1116992774689177644) (lf 1515687) (lf 1515687)) (node (lf 97926681115943859833552900) (lf 8855464092651374805076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805726941383) (lf 7305658333195195957270) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436219409) (lf 1035940071326973963) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 9371846808334429126708) (lf 12819226795) (lf 12819226795)) (node (lf 129206509478091) (lf 6051225685288554807304) (lf 129206509478091) (lf 129206509478091)) (node (lf 9372026984762366017742) (lf 7305793446681575456800) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715094462601) (lf 837769596450062390) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 1117021362663014454) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595529) (lf 5682263784414951669772) (lf 132505178595529) (lf 132505178595529)) (node (lf 3211529) (lf 7231979457584931782704) (lf 3211529) (lf 3211529))) (node (node (lf 106113677861009) (lf 136350984929308) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691405495) (lf 1117019164310814784) (lf 106115691405495) (lf 106115691405495)) (node (lf 14698569883) (lf 6272586620770541846548) (lf 14698569883) (lf 14698569883)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p35824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c396515980de074c0be8172a1e743cc03b508983a601bc0ba9088a2af025408d81b1033901fe31184d300fd45563248036a2a714a42cd515186d20532862c0f72189453e1ec8206a29b040c8a5c09b05b602d28a4c06f03a605ec0b950a985ca03ec21583148fbf42a43ef50ed839a01a41b990eca28f187c8a2c5b70c051fde41887f690371fe440d47b7907a1eda8a1c09301e20b0c02180a6a28304640ad513f813a0774897513d80e2074c1c18172a277074c0745139806a128a89bc1770bcd44d625b85e6a19f433c1514ff3813e3fca7fbc0531fed41be18087088197032c386906ea26717cc396425d80d20972857c06d215d1e6e3cd80caa263044c2a280e8a25f044c896c54701d142f685e80aaa2570c840745129864603a23d3c8350f4d449e21581eea24b025c8655123900e1df288ec451221141d61749074902b2024405c83f10291e5604f82f501d11436050850c80f701940658795107a1df403d800720f10cb619680e88f33032c3ca8799107a20ec3be880b223a12aa287c0a10a1d448603882f701d1447e267856e80ff01fc86681f4a23b002403d511b86e6421a88cc3732195445e01c80aaa22b09f438f51138f021f82888c53700ca114426484aca21f20742b8479f8f3e032a886c0cb0f2a20f43be807aa21701940ae51098d5e13e2883c781104143863ca80caa0df41bc18d5079a0f209723ecd0e10fb143fe03290fea20b1e043f5510381ea4406032807ea1ff00f403b50fd81ea0b8c84350fb80ca426a856c42b0635421e03290ad10621f6412d8013000e421a856c0650f0a1ecc85650f980ca05823fac8350fe94236065908d03e943de3d787baa123006406590910ee11f8e41887e2a1eb077c1c447ff90761ffa408c7f9102142f685e80ca8f2f1e5c06550f3a19a07ba878c06501da029c03c90ef8f021e32876c11d02b543ae17c8422853b025c14e50e987ce10b2873c7af0f89439641387f90f25438e3f190e190621e424e6c2030c5d1de63bc882692a725dc4e6813712a51e763ce80caa1bf0cf41ae50dd8b121c7a86dc1db084d43661a183f30775435e081906a8f471e8c41f877ea1ab0cf41dd50d38a9203a23e8c1010fa1434619e835aa19f032c84887de8fbb20f43ee47d590761f52866c7c50f0320ec3c050c580d24312865c067214143260728426a18f1f7c8548316a057013c81550c5807601da3c5c83f0f1541c68388316a163025c034821b21620a7c3e990c3907e1f7a860c069216142fe0e281b3019602a485ec795107a1e2284fc0f105860c5a3e8c09b009a02d23bdc8110ef3032c3bd879e8edf1f443ec876f0ef21df4407909ea1771e64065509fa13e01ea85cc0cb095a1e6485bc83b101542d63ec8831101d42ce3f78316a163086c12e50af89d20242856c077000a056a855c0a7062a1e2c854c83f0fd1429e05090a58a8603a2851d0a30195428685080ca8f5f20ec3d750a38f5e20ec3cc50a18f36409c0ad47ef8ef21fba84fc009095941ae04d906a8f5720f43d5508b80ce422a84ec067007a03d484dc07720db032c836877c8f7b20d43de509989ae127a841d0830fa1425e0e5815aa12b0c0c1c65093907a1f423dcc83f0f71201e41e8806a12320fc3cb443f887e108a847c7c103e1423683687c0835702740d5508b823a1dd606587990eea1ebc0ae5089823e05ca3d8c7b1106a1f5a843c15b00ee42163d59083907a1df2840c7c320ff20fc3d15077813e41da80fc0a1203d41f63bc87d8a0f718d435850798fb2032c3bc879ca0ef0bfc15a41af813a06ba83ac21b04b506be09381aea0e70c54838c0cb20df1f9c836c83d0f2941ae02a80b4a0d303440698426a0cf1cfc3ae50658aae14aa210c09d035d107e21080e3083d1bb6376876aa0c7122c2e74227844e08a439d50618ad2189282fc089031d41760b5838ca0b7065c0dd50598222083282bc221006d41562d285f6a0a71d043af505182660d72827c1eb085d41361d68756a097163438f50498e8a1daa823c73b208b00c4019864ca08708b418082b2a0830bfc158503f85fa0aca81ec4930a5540ee2d285ad08f600643fd883d0ed91686282852a8b2f165c06a85a0a073007c019849c85a3087c16882b0a06f17842ec8130a003116c80050358142152c22d850ea06705d408f814ca0631f4441e87e68fe320f43f8502fa042179a816c0730ea212f2815c06d021206040485029801200140008539098e12ac0ae880d204f20d43d85025897a408e33586750e7540860eb874d0c3d088e06d80e1006d088611082230e75407e2a6850ea03b1554074501b8a6e15ca80cc10903a605ec104501782ea047c0a74211819e0374106420b842203441055015951a404e1ea8b94a0231d143ab500f8c5a40362a3859ea017038c1065009888a401e0878336a00b15bc403883d1039400e17d8706a00302842a585089fff151c2cf80d10c3d0946050845504a13ff62a2807309ae114c25e4ffb83ae18b42a3861e9ff301b42a284df09793fde036810d09ca0242128c5230a861422122c251048a00da7fac4ef0be93fce18082b49fe308941584fef8e721cc41cf826d07193fb627785fa9fd715f42c880e89fd304bc0d44fe78b6616d401b4fe586221c527f1c34307c20ee27f0c22505fa09ca7efc31105893f762b0856918c1) (ReplayFast.packedGroup 6 0x4dc92a52838e6e1972940c5b10ba149fe3948650a4fb16c42ea525b8126025c92d527b84960db293cc755071549de2d785d2a4eb12442eb5273811e0642938c58f0c5d49be2d785d0a4db0d141b6526b89261972934c75502d60e2a933c63d0d7d499623385cea4c70bfc211526188ce194292fc6410c7e00da929c5630a390cb604a809707aa0f6c929431f863e0cb292ec6f101d123fe28e88fea4b70c441635259826e06fa92bc3c9025a069a92ac3d7116d233604a80970e560ef492688cd07a223a2929c8cd116e494619e83bca49f087c159524d812a024c925c1eb037949262a3859501d1491e31a86b4a48b16942fd50db85fe0f2c86d480f80d2203c85b907d2176003c12e5243813214fc41952418136040c074523f80b202da91ec3b707f91436286850f08aa14ca8eec11123b948ee3c58808a4733e2c256523783ae04448965235836e029a919c6430d7d3e2e89180789b7f34647c884d11f11346626284cb1f15333e6678d1901da36fa667c0f501de333a918c04d016d48be17d871b0a921c0a916c09d0c221824074922b804a06a2914c1d9024e069a913c5ff1fd1489606a80d3233a190c38252238e9a1daa910c719066d472605391c903e1487e0968347034d48760bc8172a1e710ac0e490f2a437073c1b9815aa22703dc174821b2225486632d85d10945485e0c88172a42b04840e881a6a42703cc02285190155484615e8217218d483e073859aa2ab192c8aa467f8cf219fc39d520d8c9a1cea905c0e3040d482617c833688bb117c22e873aa40f204425550cf812e0bac1db90cea40b430c151520386e643b43d8825aa4030dcc08c911720e947fe8b0849ca3fb151425e51fb8b5e173a841c21521fe420c12d51f989b212f28fbc10520d547d603781df01d147ce01c84cf0a3247c603c91efa1de02a28f6c179029947ae0f08172a3d30b6405a508f8f56423a8f3c6e70d854636174821b012e01a485d879d0faa1f8c8c6513b80de44ea8f2c6330ca9478e07691b8a3c30bb485d51df81ce16628eec62d0419476e0f1841ca3b30be40f1912ea3af078c80e51d58e0e1c148e9c6430d89418e2d79062a3a3188c2b751cf889a12aa8e6c6e901d1472e32f84bca3931e2c3e151c7a2c212828dec55523794076183901ca38b18f436251c38f4a1e328e0d101220e15ba8dfd0cd03e146f63b4919ca2cb0b048b250e381f606dc02090e2a377146405450e3857e438a8dcc03900ed46de297849ca36b1df48d9c7ab22fd46c631181f0a35f15142cc51ad867a0ee28d5c17d040d46a61b79096a34f0d0c1dd51a5806a127a8d1c4d32201468600484aaa1cf439c0ae519f9066423a887c833221d46761838706a337170c09d5199884e0f442125197857602d28cac15d21ee067a89ed13d0f41464e362863d0c96094a8c8c2bb0171463e10d90930fba463612d82a306de0ed420e5113857e00e48895141a28244028c5c22104a546263c08078a30f154c22984bca2bf03dc269915ea30b075421e8206a307077c8c0c11f02e545fe0e5811d02b9431e17090c7053d45f640e856ea29b015c8a6517b8ed20c1c21251798f62425a8bbc3df085d45d632d84a0a2e70ed4214841ca2e3029c8b7c78d22db1e0403b516b838a06c401d90f2a2d3041c29480b8a2cf114c2505113853e444c03b51658086085c871c0a721c60a7a8b1c7af02b9458622c84570e75457e386853b0ae145063be913d8f560572898c2e3215703c402182c32155447e2b0851aa23b1ebc0ad51178fae409c0ad50bf8eaa0e421c7c75507110e1e1c38733071d42d685a84ac80ff019403f50ab812642aa85ec093217941e60349078a07703bc85f45ab8b5640ea812c07320491dbe035876ea13b071c84e510b81f2447a856c2e52159442604c9108a1fb026488e50f1812643c2870c1c7228142c60399130907f071c885483d838e43f241dc093222d20e617490b080ef019403b407d80ca01f203cc06500f1067604a819c84b701a412d40ab812602aa057c093015d0a7e04b829e833f02540cf41a1812a0682257c06b095d12b603584ac814f024c05344f5813213d2255c06b095512ce03584b2896301ac258425f80d2097a130c06904c10576033815c82bf019c0af416180ce05820adc06702b513ce04c84f289ef026427b40a9812602a2056c093015920de2b1851a8547025c15144f9813213e2150c097054120d60be913c8ee720ec3b9482b907620aa3e6c83b0f991e9641d87a4906720f4870476d907a1db2418c83d1065204e41e88128ff31fe441c482f8ff220ba413c7f9104d20163fc8804905b20c441b47cf90621f3a3fec83510591f1e41a87c68ee320fc3b847cb907e1ff23bbc83f0f9500663bb80188ee71dcc00c47718ee200623b6c76d003143ce07a806521e50fde1db81cd05d60fda83ac06920e9425e08e8067212d455e0e29156a2bb1d1c3ab5043813e410a81fc09f207d410604f904085a3027c168500f8222403a284c0a10a1102f604d80bc8173026c05c450b8142142a139c07104e50ae604f82b88563027c15842b3813e0aca15ac09f05693fc604f8ff0856f027c15b44bd80e612f20b9c06f02e502460368090816f026c05b40b5813602d205dc09b01753fa604e8fe8835302740d441a7813a069a0d6c09d03593f860388fe0a2b7)) (q (ReplayFast.packedGroup 6 0x65c44c452d9d4622bc7548343074a242c75a8f711b4a4c3c49a82971e624b6c49e83df262624c43a5876b0d921acc31a89291272248406d80cd0a5a1a2c2cf452d8142026c04f852d1ec612342b488fca6271d0c988c6390e594c3e050809f0d8a18c4321872d0e8624c26d2cea31d6a028404d852f0b0a3692376c74b0dd94c3639e930987be1daa7b8c0a1013a168c2d2860312293cc61a183f325b5369645780d90142027c01687170d8624d414b8da511fa242c06d802f003a027c348869b126212f449484a108e63dc47b686631e613ad675183a501b6033475a93090d4e1672985c2c31b994c261d28ea3115e3ad449093090d4e24e2984c90112160284017801d013e158c7b18935238a24a425184751f413d8e14b8f629d6b2404485892101b60334017801d1d6a23f2983c5610e1d4c163a192e38c661cb2970c451212144d62b4870e9d8b1c5c2cf4eb78ac6189275ac599093a157c2378fa09d532324751c3a522b939ae16081be9c8b08d41af4e038b0618ba6fdc08f031d2216050809f238a026c017801d110936d61f988cc9b5711d43284da58d2209ca42cce151c0606cc6c543a5874a0f641d58858910b14c42978583094121e66da8e17076e2212438c33b06b90e961d2887090eb1d4489a48718756218a1d2c44307560e94429485d846a43421d2c02b075600741d2814d0576028404d809f005a02746da829710e236946d5887910ba471412988751b4708d46d1487187564bd40cb88709b570afc16081b71d520a0c7514da5813602746bf82bf058238041418dfa9b37366c6d283731b55221604d809d110a385a6ffc0a1013616242974def852e36d604f8dff1b6a06cc0da8e109b6b37fc04d809f1b0e06c46da488981420274444486d90a6217409b886c9b6313bc35a48c58136027c04e8da31d6a0afc75b48898b62180a442cdb106e637bc73581b71b350ebe06b802b02e622141d5888501b2035c9718889075e109c30b915d1132232497b8914875f00ac06b8173075e457444c809b013a3914762908925c10ebe1d788c51131221644492e30056035c0b980d9083a221498288c507622262334c6690e754c168ae889906860eec0cb89150c2e414c49e48858056035c0b9888511924574462c17d02f2385a444d2e30056035c0b98889118a4c061d8915c9b63026c04e8ea51bfa06dc6d248c591920f844764889a5c6035c015817325ea2314444819707be028404d88e511920fcc49e874d0c1a1dac364930112720f644578db10a5e4c0e2ab870e9b6324e449080db019a026c04e89010b3a36c2980c8c906861b9c49a8ea707b222ba753c29707792226442889907c22224472c3af22b9231648a88c507c245741d788e49b63158c0528db09bff026c04f809d1b4e3a9c0db8dfea5ff18ec39d52e98c720a5c35952e78142027c8f34e45813602747224ead8c6a194a70bc09b013a36e675692e71c2e06d46dc4eada5d23ab297ec19720a94bde1a192f6a5f73acc0db8db2a5f3065c86a52f7832e0eea77ec59f0a5d3b4e7698efd0366379297ac0a1013a4512979c03900f243bc41d52f187c210ba977c6c90d854bb6050809b0a5d4bae2d285c6a5cb1b9c38f52e3a5c64b9446b52e99c0a06dc6d552e7836206cc6c64dc1836a37022f9c5f30c621cb2972c02b01ae0ec40b952e3a2ba235a722cec51bb606d472252e19bb606cc77752df82d616bc2e785e70aa247e296ec6d720cd4b6e14b83b8a5b308ac116873aa5af025c170879ca5ab14f422884b3102a13e2969c4570b5e128c345849ca5a3044c2ce476d80d208543b651f988a647e2967c53f08a2198c25952cd8cc612c2965c0f101f6331a964c21504714b1e08282cf01714b160ed83cb034d4b0e08792c183aa03a295fc10f257b075c07452bb85ea0b3495cc21f05614ade0288090a56b1b4c62852b38b72177c22f873aa56318d432a52af862210b2956c73f0ebd4aae7c584aa9cd338e43578e68a55317bc4178786a54f04440818d94a54b0b8c1738e30a5470af414e52118d5e4842950c0390a2a02a294fc05b02a54a763418272a5371abc27a419d839604740ce529985f2107294bc5a51fe9466e024919aa52b027c17f80e8a5271b0481a47a389a2170c3d18078a52304b41e484210c2e107a947c119023a35fa3d1c7a302754a3609684208eeb019c3ba5289857e086c14e5255823206d4926c1cb22c61eec0ce50a380be00da497c21705820a72491c6450ea61cea48dc44f089a3e323efc2e1062a1f7c14e490f85c2085c15e829e914b152c4524905838e428c0b048ff83b60f2c17f841c91f30f2c82043998e920e643ab48e9820a02e2466c2970d9a3daa447c3f320a50cb6319865282af04840d3415182ae007c0a841bd911e025404c8093037a079419688cd123618bc2ab858311fd233604a8093111e06fc0998099119a17e44829281121d23364478095012649340df925511d122de2d885ce914b116c25e432d865a4a24491432d919a24bc452875706d222dc47c832c914b1d1c497432d865a2292942c5e90b9523e60498097094b08d4164449b8936008c25248cd91f249bc4829285119a246a945c0590a4e115424e52898d3e24ba466c92f119a1a7c49148cd8bd211cc2e288cd111d4a1e19d835aa50b49bc4828099012a4914302890ea4ab) (q (ReplayFast.packedGroup 6 0x37cc1588e37057e43043ec883a914f144438e870b0a4614a466788a71cc6333c06f8027013214f46f982b11c82365c73491131c7137ce06e80cf00c6009415d83d9034e08343f48e131b12390c700803905e240ea3f4c06f00c603dc1719071062e1fa43c5883b1be336040e38d7c914f0374067807100de018c0128e291be238bc6c280f7254a14f401c88a705760f6485e81a7041a072c0e38ea4914f01c47188e2f01be009c15886c31c4e0afc35788a6999f0374067807100de018c1ea83d1041a333c7078e291be238bc6c280f5038e4a9404c853d007242f481d82bf1bfa0f147134ccf80de018c6678df71c8638847328d9901ee0b8c0e380990a7a00e484d4ccf80de01b403185411be6333c70e8df51c7e364c0e380930072392a6f9c66305e2150406f806f00c6009c04c845110321ab435782b31be6361c7198e11007203b40e38e4b80ee1e049984e358ab612fc07080df019e01cc03880271eca39347248e2b0b3e1664262870b0a22391c2918ec51c96394429e845105e2198c40c86ad0d5e4d2c71a4f65a2ea156c25f80e101be0374067807300e2009c8e18f431f4e3eac262859f0b323b147d1870b0a223ebc291854105e2198c7d4845123ba20641e886ad0d5e0ae47b251c380e6156c25f887b01c2037406784cb0bd213447d289071f3e1664291937323ba451c1e89214a2eb21ec037806d031e21f249bc029003645d22adc07300da24dc2ad8d4f09a63e9a817d16f01513ac60db91c29b5f36bc75881b51b7936be0db81b11b5d15ae34d849e8ab74dc426784d3126e15ac25f80730052006c2ad937b205e4df42508fcaa05f0384039806f00da16bc0c49281205d4df69be84cf09a601cc7e5537d89a6196c039807100de01b474e8f571cbe0624795811921fe1df43d5921b1f7a10f4108537b90f621f29bcc6310ca1331e28286be8ab74dc426784d3126e156c2b584bf10f621f403980290036060c7e58f0926f2331c250537980de01cc74e81c700e23d5c013864f0cb63cac01e90ff042a1df43bf87ab0eee20fc0b0823b001a04741b982bb213a3b7c7de82e911f23dd2663c07300e23d5c0378e9d01be03749b993630eaa331c1d584251f794dc649b887b00e601b49b885e90c46241c43e8d17030649ba9b8c93700da01cc6b8477b8ef612ca49bc56926e221ec49b537189821324263806d26e235a29bbc45109e54dd60e5908aa457037491553718052006c25f93710d36128267ec0df01ba33f29b8c4c9098e156c2b5806d1aaa4dc49b9c74d26c54dc6038806d1a7201bc67d80e101be0374012801b26b2187c3aa928106d205340c18d1d198e357c67ec4350849331e031837305de211448248ad915a22f411a8926998b331466381b519f933160db81b119894dbe11a8656a38702a48e1813aa473005c003923888fb11f43e5877ea6cb1df440384aaa47748ec054487ba6024d949b786a510e615a443d536f8d524c044334259a1fe1df412c8832a6db1d1c9b1536b80e601c403684c709a634da9b2d15d07624d929b4c07300da35ec3318d70a6cf0374039806f1d3e3f541b986631f8245ec7ed53658e8e4d748ae80e101ba033c039807100de01b410786a9051a0a2434a86a50b3e4d946bb8e9f1eb63f547968f0b1f26219c171884110ee12a484e536590e6219c9b185e910d54d6607080dd00e601bc9ac861ea6c701cc03793618b5e179a9afc7cb08f54d761d6915ca6b71cfc369875aa6b316dc2f35357804a006c0a75117a22e09829aac0dd019e08229a9c3eb20a54d4634f84a09d8b03840678ec4a69f1e0c40684c9269b12ac0048078a10b42140b0476f8ede09729a5c2b926930f541595347889a130c2555345842a4d0e178825ca31346244105341809a0404048533f844612f299ec55309794cee32186c6a673149c99bc4550a114cd608d81b5033d4cce3a7876aa6630b9c07890ba8bff17fc210532f8806185c210481989ea1b7c4168818a65b040c05a532b8b72118c39d5329824600841a4814ca64f1804800532585d20982687c5f1076a065c0d58d0ea647073c0ad5195839604740d89194a6434c7439d531f83ca10ba98ec54f0d6e118c285531b89de1ac24b9c97312a204dc4e452718052006c31792710b12127a42dc84f10d604dc42d53198b5e4c5e3aa873aa62b1d241d08756a6271ca41af530f88e649fe31a86509ee311c43284f6383aa4a5275ac5f50e4e1ac2754c5050a613a8e31986509b9b02942904db5a4fe0d726d2c6cb0c721ac2490c3eb085d231602c80bc910b028404f91d28a5b34cc79d84c51e790ef67978f3f0d5e3d121d2c3a51d46235a1d2c3a522ba0ef475483a501b6036406b809f115e22642968dff1272231448a88890c122214213893d0e0a36d449a48c5915e22641a18197118a3a9c49a48c59bfe028404d809f238a14bc36285830c861aaa296c0a10136027c04e8901014a14b414b8935238a24844628914924324a448080d901ae026c017801d1112182448584a3084e24f423a83f31bc114b604d809f1b990ef675183a51d520d0c29683bd1112245445788991202026c04e80a5118b065c6d443bd9112245445780db019a028404d801d013e00b41de8935238a1b0c49485310a5e122c2cf83d70e3622644608253032e08d446243bd915e0a5c4448915077a) (ReplayFast.packedGroup 6 0x1d5496f4de981ee1c5c2c4862d01c2037c06e807300e201bc0148eff1d2e3d3c7e6883d06e60b8c44f836f1f6237a467e841d007218241df80770a123db43be8fc70d5e463a6dfc07300e201bc4518eff1d2e3d3c41e8373086a3ec266dc71d00e636fc451c69b24e122763bd84d112321fa4316807319b63bfc44e828d1b7d2276039806f1d2e01c47a7883d06de0dcc7d8843501be037420e8073004a006c1b483d5077e0534451889d1eda0afc6f44cdb819e12fc070859b097e1fa41b48cda9af703dc03980711e1e372401e82c322de20ea3bdc9190fd21dec42a8d438c5e060c012801b22a12156039806d1a9e35542638d528ef72464037806d0c5a1dec0c7915d10f91dee48c87e9055221543bd4d2187aa069a3bdc77b097e01cc0368d211162227c66684c3199534863bd80cf097e03842cd807300e201b4014801b1a4234dc261856b1a6934863bd80cf097e03842cd8ce51a4134b630282509163033c4584d27858641c2690c62d00e601b438e87171a4e0da46908d630cc635aa690c07300da130c6908d449a4f18b4039806d0e3a1c5c1b48d271a86130c6a24d278146024c039806f00da018c17192cb1a42358c67a8d151ad6071c2a087751c0200542594d2180da028c965807300de130c0228cf71a2e071c69091c905860a246944d2181ba01cc0368025003606cc0aa8d0d244e173a3bdc0cf097e03842cd862d00e601c4037806d00c635c467d8d391a3a071c44f8cd1012603bc6728d69089a1c7438b8d4926d235ec17185410ef5339606784bf116303842cd8029003615aa44fc0cf003602da42ac9190fd218b406f80dd00e601c4037806d00c6009400d851119ca0a2442a8d7119f634e468e8d2d1ad2071c025828d1a920b8c07d8369113e334429288a31aea053415d83d907aa026429e839f20e610742158d5e913f0b8c10a82c3113d228e067801b0169227e85e80ab09521e343ea825c90ab1fa448c8ce5051221540368073051a35140388d3705c634a410a8369113e01b4039828d1a8a033c012801b029a02d466682c31139227e1b4807100e601b469b806f19ee037c06e802500360f641ea8157029a34341cf9203083a356a42ac0df01ba01c4037806d004a006c2618d3519ea349c10a828d1a860b8c1b4885507b20f540ab814d1a160e7c901841d1ab12156067806d0036215416180b51995215603688550c1a0eac1cf8cfd1162228c44f83eb1ab133a61d5814c99cf071c0fa489d913a0e7c438889e99cb1fa425f891906d2162466d4ce3857e0b0c6904cdb99b633862498cdf914e4db43554cdb804a006c0aa4cd9858234ea66bceff09923c02669c72506b9333e03980711eae4dac7aa49339e56134c79447e98fd201cc0368ce1126639742698e5e926701b403987e919c212fc48c8e5f09a23954036807300de18b40c48e1b0052006c9378605093a48ac2948e09199e364248cc2a910f6247a3f4c9330996131415484bf19a6335c07080cf00e2167c76287e91ca238ac33186911231335e26584c91ccd334e25f8933098a132c2648cd299ab1a342504cd3a4de1814733806d00de00a400d862d1cb2387c0c4849d0a5248ac6cb8e0b199f06cc4274933855201b46678cd5097e334c4994cd580de01b46fb818899a701b40388cd900e601bc7628ce90cc624643a886850e6a179a667c06d19ba339c26384c319ca337c66d887300da12fc0318029003618149378df704a224dc24e8cd519c6335c28885292456026429e8cc1199e334a673c06d19cd336e036807119b20b8c1468cda9bef18b4499cce7098e3392154c06d0c420aa46fb893319cd380640690b7204e42ec006815c926718844994dfd87ae05326fbc62110f6038406e85e9120e4dcc30f92811267156c49986289beb15041788095199f010c81d493b8e6a1cbc2f3493390f6009400d893b029a0f5c499493b80de01b40f2818f10f60eac499c89503d623aa482c095207522b6177911a90970a347c9481984ba0dbc9b342a98552132c71a855b097e21ec07080cf00e220642cf8f5b05123cb401e8215051a3e4c07b82e310fa01dc84183ab073e1df49b3909304b9206615484cb098a206471a855b097e21ec014801b0d2224b442588ad0d3612849b9936312761cf43ad48ad9f9e3b147e8484b8a8221ec42584cb00e2198c7ad871d1e6e0da417388bd10fa01c479b80f700de3a0403181831dd221c448242a9903221ec15485e9120e21f40a49363117a1d5436cc871118d0aa671a8819199e156c25f887b01c2033c0398fd50b3e3b1438e8fd91f2224b4144869b1e560aa4784818326a90aa601e807300e23d5c42580f705e201bc74e80df01ba071c41e909d10fa446c03b836f0db20eac1d38fbd0efa24cc8c788ad083a0aa47ba4ccf8ab612fc43d80e1019e01cc6678fd51be71a442cf4ccf8bd2241c453c75126c520662ad887b0c4a17a493789068fd3038406785990a22167c38e870b1d8a01c44538e2d1cb638f42a08ccf1032395c29283d11b1e024c10887e905860a24712481980e238b433182f10a82038406785990a22167c38580df004e114440c86ad0d5e4d2471b4ccf80e238b472d866305e21504288870b01be009c6678e5708a2206435686af057238da667c0711c5a1c7471e80f71cb60bc4288870b01be009c2928d8f0126)))) (q (q (ReplayFast.packedGroup 6 0x335e07080cf0052006c2b58511023203dc01d807301ba01dc3be877f0f561e2c1448d7b2436222c6f1843d23b9222e0398027015202ac0da8d4305760afc4458eb911f23c4a49bc0f7007601cc25f806f1d3a134c74d80770efe1e143c587ef1236367c49b851101560b0c1448e78926f01bc03980711cfe0b8c07080cf0052006c2cd849f0e16196c18b82c31cf1246e067801b0a5202da481c2c3042a0b8c855888d08521e343e687d52592096c1ac836f0765223616180a6911701cc0378e791e42046490d4469815e01cc0ce855b08d1212618884328ab7110c316821088d311a426984d11f9111a67e584cf1fa90676039819d1de611a41468eec88d30aa4039806f033a39d408c80711dca3bcc05780dd004a4314171877d0fba1eac90d8efb08d2156c6de8daf258a069c77583b52511156e15480af033a01cc0378e75023201c477290c50efa1eac90d87850fde0b8c07b80cf003602d415d842f062911a6039806f1cea04640388ee5218a1df43bf877720fe1e2c07b803b097e04ec2e0855b1e0e222c77f846f08d202a46de82891dc21db404c88490a4a3c12445c0730052006c24e85110a5202a46de455b80e201cc77280f7097e033c014801b0aae133c66b8937093a128477085110c9e0854054823b232e36f20f3c1e706290b56039802505c60bbc1748f81258a3d7a0cec2d50c5e0b5448d888b015e0aa407a803b01be0374039807100de018c03b877d0f561edc2ad8f551d363b7487081b1033a45ac876836f076a10a420e8fba8ab7156c43983b1123d222e05780f500e601c4446888b038e240c6f58dc90ab621cc1468dd7107a0dbc1d58ccd05c6446c6f14ccd81be03741e0841c92370b54154813300e601bc0368fa5030e156c4394903855206dc446888b038e02bc07a803b01ba01cc03880251196156c7aa81a7078a0f047b98fbb05d2446a465c1c701ea3532445c2a900e601bc74d8d9f0ab6222a446c0dd019e009400d8d210169222e0db888c85ab0374039806f004a0b540e381c5039239c47078e9285ab222c25f80e1019e0b542cc8511015e0aa407a803b00e601bc03b877d0efe1eac3c582d91196367a445c0e1019e12fc16a859f0b3202bc15480f50076006c294852500ee1df43c287ef2296222a465c119107d222e38e870b01ea00ec039807100c61c5c44588cb1ea63d641739242919703d4067801b05c6465c18b488b80e63e3404c807300e201bc79a8e871f123c5c08c891b0ed90b5605782a901ea00ec16a82dba2da1f1216ac621015e0aa407a80dd00e601c4037802503e206dc16a8dc91b5e367c0d383c1078a378c9008dce85ab033c00d80b70a521494067801b016a06c407a803b01ba01cc038806f00c6009416a82db07aa069c76d8eb91d7e3b5c75e8e71089e43fc08c83fd0efd02be0368073055202bc6a742d9836e0b621fec09704361dc216cc0ef015102be039806d1ae201b403984bf111617042f485c31ac602bc036807300de04cc06e80250312389c4398d0d0c0a06a2057c06d00e601bc67b811900e234dc07080df01ba00942218e1102ba1eb43d990c30fee41f40578d0d034e384c1da83c51ab634fc177837307fa086c15182610eb21b5c356865f0e1235ca057c06d00e601bc67b811902ba1eb483f878b0052006c24e851100e234dc0678095015e33349458529016a35b46b782d505b214dc6a28d3b01fe422a057c119008249540da80af02720ed415d835907b9222e0368073026603740128e21111606a4686488b80da01cc0998e211c4a3334067801b016a222c9378903032e0f54465488ba4de222a713c06d00e601bc0998d17031206c44274e2580da01cc0378cf7023248ac68681cb227a3872710d2810c0a21ec4834e1d808206d409d4e1b8f4a1eea709c0dd004a383a708c06d00e601bc67b80dd004a073c0e58d5b1a1a383e1e081a69c1301040778eb09bfb1cd42ea4d3b85c60ba469d4de98e2e1c1a6dfc373107935368df80769a870b0c05545738ef215ca68cc21504b533f614b8fe299c31b4c1f5906699bf337472484c91c99246626584c31a99227641987750efa001403b485580e621543f4c7e9099613247d547e99f4e1dee2698fa485531fa448c877b05521324265889d19be0a347d54cdf81be033c037806d004a006c316828d031e1c7466f8dfd066d337e012801b19b70f6c0a6489d8ef60aa426584c90fd2246444e8d431f55227648c877b0552132c26280df01ba01c4037862d113a3c0c7d18e991ea2346407a81c7107a0b8c88d836f1f6e33f421a841d0ed20f041df8fd11db23dbc2a08663012a22c610d9078913b24643168ce51232162444e84bf0052006c66f84a0914708d41b0489d8fd201bc03680250036124c9ab818f06d20552154c7e912321dec03982a9113a134c6a18fa4913b01cc6a18fa689ab0ba486042a98ef601cc44e89190c5a3c2407a8fa7055213547e5803f00ee01bc0398e9d0c5a3c240e380f500e23d5c07080df01ba033c03180290efa1e0c3e381f103ea10a41468f9105c620f4215836f1f7a10948bd8609245a3f6476f924303663f4c6f685250a11135644e855708ce135244ec9190fd21dec31684bf00e601bc03684d1113a3e7c0c7935711621624670456b8ad6166a44ec77b09a22464316889d19b636fc4518de89bef) (ReplayFast.packedGroup 6 0x45ea690c107016d34560eb91dc907703b441d45ff83ba17fa687c1dd244d342e35c904299f70bf47f84cf980ae094a67bc6910d4e12f267ac6630edd17ee39385fa99e7025404b925099db1554672c30101d1335e1a6838899a310249994ccf8b8604f2666c79900060044955425fa472097a665c0f70edd332639c838c998b11342574cc3820e02ea57cc2bd215124ce2a783010d761c0a3b7d2390edd0c66410870d05ce42ec2ba857103d214448c88318923f15540f187690c3d246e10d93249233016c0aa4911826e25ea221c4431b823aca481c89f18921b2c627489f8da61b34621488d95f2306c09b8a4491171d542f0838c90f7320c23a8c688fb300e43ec45ff825e17fa43bc06d02024072439c21505de096a437c101246121ae027811f02ee053a434c1dd02ad218639d916110b7191c01b4855889e144c279484f8ce24cf2425c10d215d2116112903e8fb303b48b8470183b60f2c17f8381024e107499790da8dff1534300861e888f192428186be87fb047c1be921c843b087413942d58dfe039c38042a9a1ee0682070c2cf019f016405a40af80a6139c04840298cc64d0a013c0e1019e01c403784bf055202bc013802907fa132c01d84c509923a0474c8e9f12360a346d08e8901da0b542cc8ec50a223a8433182891cf6350c3ec934485ab01bc0388029015e0aa401383fd09963a0403684c91d3e131474c828d1d12246c6d080ed007604cc31681891cee0a240db90f31cf60b542238e9512060e8466643fd80de01b40998cfb098e130c67c8cf51236330c1fe806f00da04cc316818919da06dc4274841836e22323e6c78d0f9a08ea40cc13324dd156e30081a884af071c12b44a9838e439c0fa42cd86de23fa031c0930132372a014c063015e00a426484cb059a0aa4013862f109601c47ad811901ee4314171877d0f56424c144921b1e5a3f048418215087a2062166c063055200a405784c5099604cc037806d059a0624937860510d621bc234c5a50b89111e036813300de06244278443836e06c46d942d580da04cc037818901ba00941eb83d1034e2184427885b250221bc0cb92fa80c70aa4013813300de01b443d887d031203740678443041900a6154813300c60ff405780630986131c03682d51ace0aa409984bf088e00a400d926f26a1111e036813301ba49bc3028895120e2444687813711a60f4c45e42d58552018c057813305aa18b41fed26f10f6241c2f4891e85ab130c08c813300de01b40c4937b0c0a111c68a81c702ba1eb43da87af0f1620443e282d507f9111e48d922b00da331442743fd898604cc25f80e101be01c403692771a6a21ac2f4887310fa18341fe88770cc637a46b543fd81c2033c036865f0d1e12cc2cd800908a2144416c8d650a4a332a16ac06f00e6130c25f80dd00da00a400d80c1095221dc453875110d6179c2f481f110fa06c434492270942342a031c2a9023202bc09984bf00de01b40318d1d0312071c16a8539095214f46bb887702ba35d445387ad19ae21ac3c58d6908de012443482d90a4a334216ac06d055204cc03780630312210468e8027038e01c40368d3902320a346a482e304af03ec3ba4063804e02bc154806d059a35dc26085391ad20ff416a844700c6073c12b4063823201b403190a1012602646688d750a4e227a16ac0dd06de009c154811900da0b346bb80af0a720b5406f80711a720dcc6af84250c1a037403682a9004e046405782cd1aee14e416a80cf04190ff6038806d1a720b8c1fe444780da03fc1fec28d1a910b56038806d1a72018c223843d1a92357c17180ff06e6073c8508841073a2112166c55b004d095e6af81cb1c263442013c85500da095c057802712323552013c2a900da01bc12b8cf3023201c469980af123633240208ce50a22148c6a8853d08a2009c3d6921b05aa352c0e58e131a0d009e049807100da34cc06f8063004e202c3c5877107fa13d410a8d3d0d5a349415982bb059a02ac0788d4085ab095c03682a900de15ac679425784ae03dc07680af0992131416a8f7b1ef2246c6ea42d584ae03b405784c5099612fc07080cf05aa1c742cd8ddf0a523e8a16ac25701da02bc26480cf003647a46ee4257855200ec03b885505aa095c03682a9026601bc23442578efa1eac3bf82a9007602bc2658133097e01c4037806d00c6061c420888b1dee3a447a18cd721c2071c08c8fa90a7a114412b488b855201bc3be87ab015e132477a8e8f0fd3071c2b5c11902b9095e3b8825710650b5605784c509963e8a0cec3d1034d02be05782a900de01cc16a819d00da04cc3f48469831a18b49aa42d5815e0aa425f80e1019e01cc014801b051a11a44458f9109a63e3c2b580731236375c076803b0a220b543bf807685ab03b4039806f1d0e01c479a803b004a1e2c05480ab051206d478b8ec305820b547af9083258a0dcc7c0488b897e11a40ce82a9015e00ec03980cf0052006c07b888b1236333c17190c50efa1dfc3c290930eee1fbc1448933042a097432f8cf70942193c8cb823a99ef227c06e80cf0036124c05a82bb062a0c5c214870b040e0ec43554cd78052006c49bc52304a24a0424e488b926e03dc01d84bf00e6335c66790c50efa1dfc3d5878b0eee0a24499888b1bd6134c6f6488b842a00a400d888b0586144411d864f093d)) (q (ReplayFast.packedGroup 6 0x371415e82c31ba537166e282bf1e2929e61f583e714f14e061f383baa6ff49c498b537d85ea0ad298bc5b7262d4dee17a82fb0d81438617a82b09eef03448704f1b9eee376c1618f1a9aab01146aa5373831e05ac0ef8426a6e307640938172a6db115401b536b85fe0ae2965d2cb14ed4da6357829ea6cf1184284535787be49e29aac3070e114d462a884bca5934b2455d534f97920f845c1534987ce10ba9a2c345262d4d0e2dd8130a6631d4c938873aa49748ac925532f87ce2ca2992c11925ff071c3ba52fb9b82061a96fcbe907ce2eca966c0d301a2108a965cad9052e2c82964ccbd052e2f22961c7551c7d4a9636286eb05614a761a4834b006d49c61a7927081bb01c406f80dca2d301648b4529195322abc2f48aa2a51305940c3528781a60354384527186a200da92ac5470b3149363ad87610e7e2f041f38bfea4972e541f98b44a47b1d542dd83510e7548e63aa905ca46b05ac1c34ff19fe22d9a7becc55191217a46554ef79f363df42158ef6a4630f844cf4ccd80d63332916cb8907e62cf2915c3eb07ce2cda913c123024a1cea90ec1d508452cc619e833b166136f610d8dbca4370f9c71452198ac21c526fdc55f1bf5037603780dd08460e1a6fdc46f0bd23f3a286c16b073e37ea27dc52f0a1a13ec80f5217a3d6179a901c2c30fb148060998360884b034c0688424a3e72ad411a8b1ea38711d48e151e9957208d459151dd8e76179c959866b23f94726405881ea38711cc60b51bb88ea46ea8dfc32d17fd46ee2398c0aa32f1b2c8a551918b1615e40744f298b5e3ca28bdc6390d6545d60998870a0a341442e851718ea21cec42dc64510b545be24285d4a2d716bc11a90fd86c20d6c099872921fa17528adc23f049200da8a8c33b0e821cb2845c7552115248e2dc8922a2973ab438882bd21e144f640c835c991b1a5464651298bd24182889c7230bed443e2b1862aa2131aa45e750fd88ce1952669ccd30ebd0e8e1d18756a1ef08d4879c35b0e52194a7b9c311255e0f7c7b99048a1e318d43594e678aaa41222bbc5771ccd43b611a835aa1cf119c8fd451b89de146a871c5e70aa2187a870c0e50b31433e1809222a17f0c4485f842d0d920f7c82450c58b723a52832c4ed20c943062dc873aa17f0c4438950af8d963db2856c6cd0e821d6a850c54d0a15422e1cf905ca1030e7493450438756064281fc16b217d40ee0108035093940762ed873a8bf713bc2fd4ff196ea17a45a94fd99912321496e8c829fa72bf458c85e916113f464f189bf0bd2274277ec09b0142033406d8efc90cf009c4334fcd8ad225aa7e3c641048219727d7c6390d961aca7d4c5af1d290d561a98355006d3e9e2b48fe49cf739ec2984fa3827642040f84f9f88aa142a7c9c3530c821cea7c8c5630e1d3e3e34f8c9e9f1b1a246464f898da61c3a7c0c2bd0e211ac636686b10e421d727bdc1371bd53de61888f5e9eeb158c052851c9ee71b243884f6f8da63db618887109ecb1d2c4304f5f83d610ca7adc03706a621827acc2c306c13d5e5b98ed715593d563a986470e753d4e1a693189e570d7c79586549ea316c42e7928108aa3d3e02e849e9e6f1d4439d4f3584ce191c1174f2d80aa14ca795c46702661752794c87102661742790c5b100be016c2ea4f0f869a0f3a782c47508e6304a781c5e908e61712780c05f09413bfe36b8efb8e7e1d6a75ec26d1d793bb605281c09dd70cec8ad4ee988660b2c0db83609dcb1d4c1c64ee18eaa4bfa76fc2351c413b7619991289db707ac4b84ed9846a3ab276bc235250d3b163a892fe9d8718e436b86b09d7f11d493f4ebd8ea6335a164c0a505913ae6052851e9d6b0d7439585c89d67118c3264eb184620d6a625c54318953a962af862a9d43116c2a5850a9d3f3f047de84c11f6d3a7639f8cac9d370c1c38f4e998146492a74bc5230a86173c2d985b10a1d3a563a6873a9d1f03542874e81a1be0d7419d8b329cff07ac4ed4e7b8a1e150c2994e7987360e1a46dc02711b539de0cb92509ceb076c2114e698266437a733c58701d139962dc80369cc71d041f5875c9cbf118c287431f863e1c7a72ec7510d091ad609b90de8bf717ec35a4e5b8e961a1272cc1d9024e06a272bc54f1cab4cac2874e4d83d60702725c5a50b91390e208838a988b1b3436b8c4492b304dc4ac4e41806e0d5471fc5bb0e7538f60f586269c7303fc8874c4b8a9e1c7a44fc89f189538de246865c9c6b161c24785329c6704dc2e34e31826e21c2717c497049e1972716ca6f026e321a714c6d320cd389e0e880e89c4b04dc1ae4e21826e0d8270ec5e9149938462f48c3e9c1f17a46264ded83d615a43154deb83d606ea6f4c22505fa0ae26f1c12102a9377e0f58c049baf1a9c4994dd583a208326e7c3010e09372e02f92189b9303bc8e44dc183c2485a6dec1cd219d01fe07c807e999f0124667484181f621026d9c0f9269d36be04993309b4311c47514d9f83c64a426bdc2eb247935d617090e290ef026c43b4d73823638726a1c0431a8535b63668eb49ad700f49644d658a824b326aac0f32375354617c92c29a9b04749264d49808248d26a0c0f323e534fe07d90ac9a7b14fc8844d3b8a7a43f269cc03921e1215629b88548dff077437f4d3783ba156a070c10501c10b6602082d89a6b0c1494e4d2583c6) (q (ReplayFast.packedGroup 6 0x1082686c0ef0726079400093cb086a3b3c4a44d0983ca34b43174d01808601da675c6f705561b021c9c1e524de18bc21a80ef000210a431081f70f8a1f0c85b87810f160e4c6968cea8727047c02e817923d60e4c0a64ceb8c5e047c02e8ceb07ae053422483d103c201bc0b583af064244ba675c11f0bc201bc2e6805d07ae0f641e88437029a178c6738ceb1a0210141838303061a00dc11091b919b234246954cd98086450c66c80a69a13347c69792cf1a513406306937299d705ac1d248cba5b20ac2453c54d0c024cda33cc54d266d12a601c88ca886b49bc1e88d9d1d1a03bc00081b309521734214862110d20f5c21a86790bc2229c6834ce98cb65002673d2d92081229e0d98ecd09963b1a33cc8690a8e01740d981e5031e053409186791a0d1f2688283148cf300cc25f8679204a39c233cc03901de0b6c67344a99d1a12fc6ce81e5095211241eb83d907a249bc2a3915d0c1e0174089871d0b36124c355832104fa229c074802b074a48d40a644a9a4de0f444348621085203bc00081b31d1a36742a3844107ae19e467484a900ba3e7c3e480391b3a151c0d980ef000210a431087c922da1f140fa8ce7039239ba3e4cceb1a1a34240e38ce727d61f1468087af06e60582254c05d01de129c32d8dd3029a05e473884a9038e00140fa87c50f921e043f78d110996341467f8d0905860b9418a4d1180ee34426e9c117023e12a2674c05d097e127c0198ce88cf3173402e8d9d1d1a03bc00081b308820f441ec83d7004e10a4242858b19d212fc31080310056045c08f81230952151c8168ffd0e76190c30786790cfa0adc6e944a981de12a4738cceb1ce6132c73850738f8e07d2767c4e31b393b2683987829d1b49bc02e81b301de000421486210b820f4443483d71d9e3a347648ce70f8a20ac2f54ecf90d206cc077811f029a05e476690cd0f063b3a866c5c120e71ff42f54ec9885206cc0778ceb1d921e0c3e381f5039239b421a8e6f1f3f047c8f64ecf9a0e3b2601c80789d1b03bc6888e730072071c742d0cd03e93a0e2a18f9e9b3b07943174a0f803e283a533c1dd034d00060f28001021a18ba065c2e701951f7e10b82bd0fbd283e019849e861b00d4019835722c102b604b82e1057a41ca000c1e5282600041e8922910d25042000c1e528263b2431783ab24de05dc7678d9d03ca504c2148621225a07140fa87c90fde1f0c3c587c10c5e1814128926f02ee05243078ec9075613942ab846703663a0c2888589092602b40548001141e3a3438a870f061a490a507ca0f26de299a741c3ab0a8e01b4214859b0e160cc422492951d0a3a0c170831aa25b0794a09926f02ee3b241d58e6c9d9f14a44374ec983ca071c214862103ea1f143e087af02c2504c0ac862f28220eac2a384e500da0dbca0b844907b20f441d28869225a475c16f8ec90a4609442cd869b1ea13b26033815d023a3b249218ecea82f0dbc2a3806d064a0c841e883a50c1e03a2a0acf3d06e63e5aa09cff70c5d50461d5818a900b20143c951b181fa46c2a07c011281b005c83c51d1898e4742a05c4552141502629d8624a80f14143014ecd836e06cc72788691d9950160b5818ea273017c89c8252a80714dc2b8540180be094a9ffc7350c06118c85053fd8a9a14229fdcfe70b9d4fe62cf84ff0a614fde37486c0a7eb07e49f9c40708914fc62dd85e6a7df017c6ec4ccb85c6332a852c1d1013a0444852443f83aa10fa9f6c5df0bb24b62886c06522194fae33b91f8a72b00ec08d81b101ea067c9ca8078a7d314e49a3512d821a01b40f1912ca7cf027c17e80e8a7cb14f422884aaa7c7046c0e2819ea3e3134428b91f0856b0ad4158822d0d7d4f860938d368f4700ec3d153df889a130c2e1847a9b9f1aec6e753dd820e150c29280b7004614229edc63d0d814f6637386c0a7af3d0c1b98f9aa7ab03dc03c53d383d618a29e8c4ed0d7d4f3e35d850aa79b08d419650cda19a01e2794c747279a22f43a387551e52231a9e6c747117a1d1c48387470eaa231c19d8e2511294f2e1d5818ea79304dc2e553c78e6e1cbc1c64841808221026d9c5391b6535ee0e68d7a90ef078c43b4d4381e2350a6a4c0ef1a910e8e3a483a286331fac18c425980d20962910c2fb2441463e174918e9c03019c70050b58cc642d401453c5899e00fc03c53c38fae1e0c03b800704b94aae6d984c9204e20fc00a800525554dd604a9374a783014482b4f599eb210ca9dfc05d2072053a9dec04f01211bf63a586fd0ed54eee02e849ca7730444869525d8dde49729dbc2fb257d1036206840b01d14ed604793b382d606329d8c6c119f61a129d7c09b014214c29d6c09d0142180a9d5c8a523fa14aa9d4c16f274f4d442f353a582de0e329d1c38b04ea0e429d0d27125854e7e39c9278a73b1cc43998130a73719041208265069e08ba9ccc7370e5e0e2a9cbc38d071609a421153958f721dfa9c9c39f24694e46340873aa71f0f9c4bf538d83c6108a9c5c1d10841054e02e8152a69f4d3c603538982ca04c29c3c34d247143063aa90c0a70b4a1c38f5383852e49429b6c6eb26f61c7a985c6eb0d813d862778ec29ebb0af42164f19891216cc2ea46e58dca1b0278ac7250ebd38fe3a88e3e9e233d749858f109bb302849b64dc59b8a3d846ec82c11e31374e18480e89b8b) (ReplayFast.packedGroup 6 0x3e403c5459898e365aa2bc2bd062d51561c18d8a88c31534230545386fe362a458c097116151466c388ff1afd513e09392c4850f4e3c143544d8cc6150485b87d5095a00a600b8028a71f03fc17884c919e93a0e2918e82a69b0af441c52258c0240d2143ccc1050e362a902c82d104946162f08d7ca237446c6be4d778a2235dc6c681cd039e35fc9f08d7c9aef153405f80c503861da48de93550872108c38586ad0d760ed42b88d87240a207a6b4c3c91b152ff613a8d8a9787362417380ff099233d45dfcd85109709fc6c541df83be2efc0b9801f1b2e131c2658d95109633025dfcd8b02ff05fc3f5ccc10edb132c6cb47018ed246621e4c3c91b0245640be81271afe07346c6843d230a1094306820a8793070c0e281c91afe36349b8817f0bc233046cb8d9109960f2485b878126990f263808d8726e21f843f583c91b0a0c0c13a82790756360c6c4841d042e0af41da829c879317843808d871b224dc40bf8cc11b2e132c2ed85e3013a01bc3b68d99060e475c3b48d25084e10a421d83c91b121cec18d870b24491db63b68d6500123e2a5bec0291b212de61488d8a8cdf198c2268541096519a63378668968713644274b41968235a42648fce968313042628d7690b3110442c4b3596862f0c1f08b7c96672de45fe83e1177d2a1e5438b4107e62e3a543c3eb07ce2cca540cb4307d60f9c59a4a7994f22a041f08a86a46317642ef8226935f264491889ae93234e3c4c8534fa4964d3aa1bcbe9147204dc57649d3a86e274aa01d27124f13986a018e610a2e3652a01c5190a26364a8c4c0f92312500aa25c87b1959512629c8623098e15d2979c0ed25e5511e02a8154a88b144ca0186af103e202c27a544380ba0552a01c5132805510607c84d3231215d2a1fc1db026150f68728570a877115425054398eea380400a84aaa8234d9c28494110e754e3e9c78980a86f25644be54358b4a17d2a19d42501d14ef608693bca863170c26189b2a65f0fac997542f96d22ed41f08beaa85b04dc75a4dd183d6416a6d3c5af1e6d338e2339276919f0a5c050809b013e02740528dd11b4e13bc0cb88ce8887110c671542b89264ebaa14c6050411509e24891faa84b036ca11c0d7014202748a35421852e43c299dc0a1013e4cea8ead1d50d854b8629e92e0a83f3bf424693aea83b036406b83a50839506e04f809d08263c3aa0cc0a1013e1b12a0bc1b303e1504e45291fd0a5d504601a803306ad4fd60b2818c9bfb124c6fe926aa7db00cc2de93df94ce180a9dcc09f01424712121c641048649aa09ac341026a0d729dbd0ef10754ece9d98b08a76b09b435553b388ea2c029d0c43d1a493a1e08c815e93bb3a1c4ee5373a2464f92994c525020e150c2cd53098ac618a291dc21505c609728f6c78b05b1477640387faa37314e4802d00527c94696294923ea25b03cc9f285152475444e1398292a20b073c2b550cd81f24f1285ac1890522062a855ca65026e31ea7d1c39f27653c5e4bd823513d13c4e1cf93b49d9f1644100862e9d9b01249ef40cb81fe032a763c74107e61d72757c6430d813a363218e898de61b02743c69513c539ce0908d369ce30f84216446188c217f42874e6fa44e00da70cc8690c05382e96c82b29c0f1b249844dd3804246926ddc0f721fd36de02a80bc9b5b04241044d478926173a6a2d3a1006d34c62aa93b69a5f16dc9b34d2d88560b9485547c98f9243fa695d3f508124ccc22481ff24b934a62d78d238eaa05ac2f34d1f8232071c7d14d118b5e49bc2e7805d1f3d3416937805d0b9d1f361f9834307711b9632186e48883341422087cc8c6f1c64499423b8586005c00487d30f161ddc6a1823b0c6e11ac3284d0d8b1214aa684c09f06024ee2682c1b70f99300671489f8968730045c883f3168533d62a08cf488fb00fc227851708fa340e07680788f3f072407e879e9a0315543814cff86020ae2678d1130eb533a667481b5036236ea674cdad036e3aba671cd971c1606cc70f493f9c0e06cc70c47cd9b6e06c46d4476d8436150485a4441836a3aaa21ac929115e08d4460439380860b0c3e68d4285b700f403c41f78f8e1fb2000c1e501de000421a926f072610a431081f70f8a1f0c3c58d091d9e343416d862f0a8e1f043c083d110d21db4220805d07ae0f6467893cb029a24fc0188ce9014637146718d2309963c5a671c2bf19c6132c7894cf187b20f5c0f280ef000210d49378393085218840fb87c50f861e2c6848ecf1a1a0b6c31785470f821e041e888690eda110402e8cf107562514868894099e3063c224814d00624102677c031029911061e8813307ae11040c789451282336619e835e8edb0f4402180a90a221db408983310b351db602180a70576450c0498cef1a0233646828d471a8a33ec08e84510eda34c2677ce8919e2132c7434861805e127a429c039014d0b6e42980ef086a10a431081f700720b6a429c1e5086a03bc1c9800110c24f2c429486183ca49bc3178ecf0c0a183c7fe84530a8e40b403984290c4210d407781f70f861e2c3e287af072617340008d1110c2048c8ee486183ca114c2a3902d00e60174077803710c2071c67f486188a601cc02e80371ffa151c816886127da08849948cef031e110466c4cff82ba001408e80a727da088468182c119fd344602e81211eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x34c17d8d89060e363483a8d8b06de049c6bf83b728fe04a41e781c30512360c16e82bd0fbe29e4214842b0c1a083c6c044ad8052077c6cc83051b0a01a40938d7f060e36341808d87076e086c17d8d8928fe04ac07380950656045c01987d30faa430c3dc90bb0546068429e86ad0959077e01481df1b120bd417b8d871b0a17cc3e9866d0cbe1352336c5f30fa600a40ef8d8905ee361417a8d8704362df401481df1b120bdc6c280690256049c6bf8095065617cc8bc879729123654073803309ba12f22f9c1271afe00a40ef8d8905f2363417a8d87076e0bdc6c2821b0256039c19581170066430c3dc82a303421ab435784ad8be2143c6c941df83be36140938d7f00520c0c6c682fd1b0e0edc06981c3095a10a42158d812356362a256d47f0fbe51921c0c4e109790dd625f902480f701ec886865f007e521a0efd17928fe51ec0958069024e35fc04a832b217617846c8876d289904ae01480d3024e35fc1958025005602fc0e68d8d23ae2de41818d99198236142f08d910eda33d2014c1270052077c6c84029825636640158025038600a407480eb0cda36140938d7f012a0cac331854106ea36040e2880f28190dd60758b79254e0dc6a2c8cf51981077e09490368257070c0958d8d03be05bc8cc41df82561da46c640f78aa23642014c0f70051058e85b93e481ef2de466080f7222d00a629a812b1b1a0cac0148d8b07020f22014c5350cda361403481271afe0254195879d217641f485b85551b32058c2a585431b22365433180290a6a51642564163824e35fc04a832b0a6a19b46c280690aaa366485d90b701aa04ac6c6801f1b2615442a38d911b2a198c2289111095a330425f81df02c60242095d4750aaa1f5c3de947528fa049c6bf866d1b0a04ac094803106e2197c33f8d910be60dd46c345f3839a0cac08b803304360edc45884d5034214f43e985f11b26430c28786ad05450dd69a586b91e6d0dc60158025038603a43eb87bd28ea51f40938d7f039a19b46c2812b0252045c01980310fda0dc46c994672696407c6c385f10cf90dc6a3a947d024e35fc0e6866d1b0a04a4095802b004a070c07487ed0fae1fd43de8117006236f49a587091b0e1d643b183b71af61cec0d0837506e217ca6dec0690d5a178c39d86b91b79519e03486ad0d7636f66de8d868fdb17846c885391b2a1fb429e8d928fdb524c2c6931d0bc61cea3ebd47528fa049c6bf81cd0cda3614034809506561e6ca388033025204aca3a8783024e35fc0e68095065619b46c2806928fa1e6c0158025038614d407487ed0fae00c46ca92a7225e36046c4842b06361c2ca338d910a7a364ca49865f09aa361c35d934aa9271c0c38386b729231d8c39d54678cfe519c99e547d804a00ac0e180eb291203a42a48d94a8eb009401581c328ea51de075948901d2151c6ca54759b32049c6bf81cd0cda36140348095065645e485d90b70bc23644331940da81a12ca8bcc129024e150481b8d908cdb51543364bc384fa2f0a336c12b025200c413987510cda1cea195c2df22f23664018832b28ea19cc1395475865609e46c482e528f934d60188d350d6e48f28bcd17906554e461e58d7ea2f30b9c8bc484586661c0a33dc67b27210efe1ea8845079d0cae6c282ef05d236346c383bf1b0a0b8c6c481c300560b7ca3a82ef1b1a009407482e91b0e0bc46cc80310572410435c832b247a1072a3acd8505e215546cc47658eca1ae439d47f38a76150429f8d951b22364c05090b087f71d646c081c706de03ac0668d89038601d408a8d8b06fe3634a3a842b07f61fcc3c0827528ed523e29d82f32175434e17d90d2a91b03d403c536985da4da2700ce010955522e83e891aa91303e4a3d5487a3f2363aa42c4c1239d070e0e1947aa12f409c41f41c38386078c6c641c3838607846be4d3f8e1e34fa0e1c84b1b0a0dcc17781c3212e360407a8dbf210652120e1c7b320fa212c6c28373038622b443980f7290b360c1428d88a9071c6c2cf5481915a3632a3fc0f728f5425e0e981d1212e35f2a3ed4531b1933166628d8ea8f72de4660547984fe361284bd0971afd51de87f8d8284f309e46c5547585ca0bcc6c48d99022615248905457821e44ea949c537089e13d28bcc27d1b1109ee13d8448a22f3624818c28d1b1519f61db81a080273664386853b01fe197c16f85e11afa019c0e7800d1b0a0bf433e8d8725ae20b436f86af1b2645e4949400d839e019c1b9800d2176432c3ea801304c10036006800f222d0a1e38680ff05be0c0c17f8d851b0e0a1c6c184d52062515a8bcc2950dba17846be865f0c0235fc8bc8d8903964a3c2f8809705be51d46ca825702ba36043d687b903420edc6c684391a2945e616f82f705f236146c6821b06e645e2a3ac0ff26e945e68bc82609c731c3471c46dd9b32034c29d85410a7e36546c88d931b2e3abc25b903524de181430b900d0d1e3df436e8c4d194e17a4642547382263654a38c53928df17846c8546d8a7248c46c8546b88763492a34c5e1031145ce17082bd0f9245cc14e52c3860600c409694690e764b0c3a88272a8d300c4181867b28a609caa33c4bf01d636540869101198151966c582751b05518e009825c84bf132412f865f0e321c1aa30c06d021603a2a2fc1c905ca20ca851d1612145517615e8d86a8b7) (ReplayFast.packedGroup 6 0x4be001802d003a00bc0508d930a7a364433884dd267d00a601480c1018e000c0e1807100e636146c8883d1b7e14f4013836f1b1a364c8808d250ed21e0c2148d37084e1f1c9478d7f076a07d4310812e82b736046608d89005214d40e180e902b636140be8d8d04c20fec0d0924904af19cc38341a186de36042158cc10052056406385350386187c12b87550be216dc9478d7f21f2089c3d687b30f721fdc0d083f7076a361c15c86b9262e0dec6c542619b1a10ac66080c101922ff46c186730f923f84a2e42578a6a070c30f86ff1b2614f46c8868304c21c1a0becd811982056c6c28535038600a407481590ed205f448f82570dfe364c29e8d910d064674130cd9703124a042c986a51fa1095e0e1876900524a3c6bf812f076a514c213417d82b214d40e19191249246f434186811b2214f46c98d2f0bcd056e01481c3107a36fc1b787011b1904be063891f0be20aa441f4029860a0c1c6c28dbf1b19000e0e1802b004a00cc0148d7d000636440be8d7f025a04bc0ad85350a8214f429c8d991b263654300850f0a121adc39d87631ff61bfc6c09191060a0bec1838d851b1236345bc8dbf1981056e0be8d7f005235f41958117004a00ac0e1815b04c236642b8855501d20a1c6ca92a7227e360412b8d88850f056c1308d990ae219d40148d7d0656045c14392ff1b010a1e0ad8675000636445bc945919820a1c408878722010a1e0018d9105ee3614a2c802b004a09846cc8d311b122de46608ccb0cbe00a46be832b00ce056c33a85710f3215540be8d7f00664f942558d93002e18046bb850884c3056c012817d1afe09846c4913f1b2a000c6c882f71b0a19d41958b7906e109860018d9105ee3614331815b0cea00a46be832b004a00ac13081c71b022de491b8cc1271e36520adc2f71b0a000c6c880291afa0cac1ba815b0cf63664331800d1b1a0be417f8d891b0e0a1c26a8d950fb62044967866f1b2609446c7415b81ce0bdc6c280031b2200a46be8117017e5224a3f8d951b120c6c17d82f502b636646c387b30cc6522a33dc2f71b0a00a46be832b022e0c1c1808d8d1b0e073c1b9912486eb0bdc6c2817d1afe00a46be832b022e18046c9809906ea19ec6cc83071b1a073c88c467b86ea05f46bf86011b2617c417b8d85000636440148d7d0656198c00692d51b1a1abc17f8d8686eb039c0148d7d022e02fca44947f1b2a362418d82fb05ea056c6cc8d870f5a202c0be8d7f000636442f886011a76364a17bc67b05ee3624a3f80291afa0c0c6c681cf05fa361c04b832b06e919ee0be8d7f025e04b40148d7d0656045c01886750cfa366433d857104e60dbc86581cf2586363233ec67d050233040018bc31b2119f633a80291afa009401581c31b2a48dc2a38d8101d2071c0868cc102fa35fc0018d91005235f419581170eea333404c84c51b26363c30082508ceb009401581c328ed15c60be8d7f006600c404b80991b0e15c46c9466d8d7633fa2b8c54f0d760ae40d2850e86eb045c3ba4261901e503c259417d8052064c9ce800327e1057e3398d988007057c0be8b791982057c32f800306de00a46be803306e609846c68d8b017e071c0e58d811afe154421e812d025e23fc6c384d521261df41ba910084c300cc0158025003e00a46be800306e63634195815f0cbe09842b8836f0386362c3368d89087610741aa90b11b2a52244588d8711fe4d0a336c32b28fe09840af865f1162361c0148d7d00060dcc6c6857102be19d4335800306de00cc00f8025005600c40e185bb1c8210741ec8ce68ae30be417f8d891b0e51fc4584261a8f60304063815f0cbe00a46be832b022e09840ae431b805235f4012802b038647640898d8d22420dcc6c2415f8066154425e815f09ba36520afc0330aa212f425f80291afa009401585572912057c660831b018e071c0e781cb1b0236346bf8d511b1213646c793c50f0e209c2f985710a224c9c73045f38e161c348de8d98870300fca4491890ae2364c2889326863700cc2a8802902be3304a4484bd097e35f408b914082bf00cc2a8838080071544a3d80031b1251fc019831b097a197c195815f04c3409c9e1817d8cee3612001c17d1b2a00cc18d84bd004a00ac0e18003022642c486987950db905f6019831b097a197c19594891b2e2de466085f302be134c6c487b3204e05f483e87831b0a01e400382608be7365c0af902709a61e0c256431b897e057c813878316f2330418d8d8502fa3624256d47f220105f601581c300060bdc89090b10fe605f46ca431b96f233040af90270f061ecc83e84bf065612b418d8d890182000a18dc4bf06560c6c03c44ada7aa0c6e003825a82bf00a46be811702bd000e0148d7d00ce0cac08b803300060bdc17c82f51b0a36346c381cf012e447485d94891b2a137425e865f26461ec448d4003805235f419581170066009401581c301d25184075810f198236040e3815b2196409c04a80030f0635fc03c812d025e0dd20efc2791b0905f629b8d991b261a0c69a8844825746a41394029a8de00a40ef8d9905f636241828d8500d2049c6bf83071b1a0c046c383b7043651fc09580950656045c6c58291198212b40bf817d220236043be878508561f743f887b710661fbc18d83f90546068429e8d6c895b00a40ef8d99060a361425683011b0e)) (q (ReplayFast.packedGroup 6 0x44c6ca80eb16f201ec6604009a8de36240048d8505c600343be88072126004c060827904ba005c25740c1801a1df440380131b1200246c282e316f2001c84980031b2a045429c84ab002e096c1b791591b15004e5bc87ea801b2de4660800701d6365c26591008013000c0e1800928aa05ca004c00701a605ac0048d910bba1794113867704e5002600380eb16f23304004877d21fe5192004cd89000e03ac5bc8cc1100e362c0bf82751b0643fc064865f096215040af4007801236442a880071b2a00246c8807316f2330488b884b1b0a51fc0e1800d1b1a4a546c380130cbe1354849877d00f7468c6cb4013801a36340038d95001236445bc8cc1222e212c6c2947f1b2e134c88091f906350036006800907023642006c0071b2a04bc0048d9100e6445c4258d8505c62de4660947f0006070c03d8d87001a363c01f84cf219a44343be8099001e424c6c9825b0a960dbc94a8d8d06e6362c6be817322b251a2006c07b1b0e027c0038d95025e00246c88073222e212c6c282e316f23304a3f80650386114c00690bb0132364c2a5929501d2363418080130012364404c8d930a9647e2006c07b1b0e027c0038d950012364403991170386003406084bd252a03a46c683010025030600480f680f7001c6ca812f0012364488b884b1b0a0b8c5bc8cc128fe01940e18097043622c496b90bb0cbe1f8c4168781219a363c229800d114a4cf425e8d931b32039c357870d01960a8c370842907ce46346c6400d96f2330488b84bf0655001e0d080091b222de4660911728fe01ec32f8ffd1b1e00fc003916d102d001e1bf80091b22151403d865f097a112c0068d931b32070c039800707064a546c386af025e13d428891af0bc218b46f8407b801a364c6cc80091b2215140e1807306fe001c1c192951b0e1abc4258d85043604bc88b82e3000613543e987db2186202c3fc82a30dbe0ed4385859b0a2213dc2f881990181001e0068d930132001c88b884b1b0a0b8ca3f800d1b2602645bc8cc1025e00246c8854500f6197c1548d96800f04bc88b884b1b0a0b8c5bc8cc128fe019483c800721350e0e6c68381839e46121bfc00909ba3642006c0091b220fec32f837f1b1a00246c8812f222e51fc4258d8505c600348c2437f801236442a2807316f2330488b884b1b0a070c94a8d8709ba229432f837f09aa363c849803f0efa4f542688d96825f00246c883811b2a04bc1c18d990a7e364c1fdc4dd11490e0688b884b1b0a0b8ca3f8b7919820e0417b8d8d00123644039853b0a6e36646c980a123ad0e0e0e180091b2201cc0978d990a7e364c8538535222e212c6c282e328fe2de4660838105ee363494a86dc825f445c4258d8505c651fc5bc8cc107020bdc6c680091b2201cc09791d687030024a3742798cc609e2004cb7919821db40048d95222e212c6c282e316f23304a3f8cf504f306846cc4009894e445c4258d8505c62de4660947f03864e3c13c84c90a7236643b7865f0012361c04f830101d201bc6be8383070202644238dd71b250e0e0e783fb1b1900264258d8516f2330488b82e30a7251fc264876f0cbe4e3c6cc84a704f2086c0048d8d060e0e0c1fd8d7d23ea02740508d7f1b2611443b4935506561ab43f088170546066427c43fb860e070c0e58d7f013a384c07443839096361404b853916f23304264911705c651fc1c0c0650f3100264258d850436025c29c8b791982132488b82e328fe01943cc853916f23304264911710963614171838104b61f6c849877d27aa00249034381839e35f488b884b1b0a0b8ca3f836f1ad10dfe1bf86e51d050dfe271837b8a46166a1bac4c928b50dc63e7878485fb14e40e384c705fa0044a1c42fd898e071c70042799b2236142aa8d99271e51ea095c2791b2e134c2a8807100ca070c6c485e1246235f4256877d0f021eac17e812b1afe02741b880e885fb522418182fd060a36346c38d99039e025ca47437186e236246c580c984ea360c3c287ef0efa1f7400183751b1a0dec6be8383106a03240e48d8086f71df43ee83751b1a09d46c187850fde1eac0e780c906de0582064c0eb01a603241398fe128da361c9538af91b010dd606982751b0603ac0e1837f04e63f8410991731b0d0dc6a32803d01d601e2195d47f0f02440218dcd8f007e134c2f991891b261e1c413877d0f56134c171947f0006152c8fc8d8f0bc235f417b8d8d0be60c6c0ae8d37251d0c6e06381cb070235fa17bcd7d039e446a154c4cb09a236447fe8d8e850f18f432e426188be19720d0cd8b28f240c46c48d8b03423604a3f87170d92155c1718291051233046c1821521fe1df43c290930fde097469f865f237a363210ed2c51afd06866cb811128fe1c5c2a4821d050e361c3be87dd04c2361418281a0850f2de46608549220213442658d8f1b2219c48fc42618006070c84984d520ea197c1b791591afa0dcc6c68307087a1c0c356918e843b2de466087170386342403980271b22440489193e51b2624cc35d865f1d0633120d0c1c300e219cc9f382770e06361c6c186ad121d05f632d829282b7114c5a140c980ca3f8410e8d871b06025c175803d213503062108d7e8053360466080c1018e03240ad8071005236146c48d8b02fa3634a35836f210d05f606080c700e222b46c2415b825e070c0ad82fb225d) (q (ReplayFast.packedGroup 6 0x415a53cc0ef282d26be0a6815100ba22da4c8c1f90891214e15f885292ef016c01b929f04a612249fd493380b21154293849e86f7150c1bd40f181e2349a48dc601203d22c618086bb249d22b63988cc88437086c5a084cb098e130c6b3421b843622b426884cd1add22b67e484d31ac5086e10d8fca913b114c84c4873829249ba422c8451641212e09992728dab0c3c36a87108b8b17143938650908b1d1c4228756908f030432e484592ee0ec4590483d8762404241dc389071639641df4835832e17da407c26d1cf120162338dcc8437086c7ea47f9826e06ea3e9c81921bd08ee11d8cb70dae32ea11dc6cd0da632d210accb9197e1b2c65e41358a92520a034c21500d20b0c02180930fa608ec3c587770ee2450c09a82388feb1d442f347f3814a0b2a3f8c2dd07aa33fa3f6c5051c3216fc0a7805d00aa3aa23f5c6c50d7e0c0438347e78bce047c90b47e3855e08ba3efc30304e51f6e3198daa87fb16bc93785cf00ba127c019845908a6179c0f0817902e60ff498c47d787e62a12151d2230d820f7c15147d58e1a18a23e7c04508f6201405447c981ee1cd4a0347b1867a41423cccbe90746268a3b7c6d722f51db62d890fc8e37455436247018a724aaa0f8c1c703e10b4e12f864d208a00840a640cb8c7a03dc1438ea9043e015c16980ca8dbb187492e42758a9a09d2006c53f00191a0e05182bf1e211a060108031029d19fe18191da8cfb034c905467b80ba471a33ac103017519be02c91c68c6f1b9c66845f382123d8a2d4d0010b0613aa2d3c1790c3a05ca2d0c3e107e62f622c1c5430a1115c608d87a289f33e2c9f244f781324b8226ac1d5041a034c20e44b1819a035c10644af84ca48e2256c2971f5d10f60928e6484f709ec73c443b83fe417a210c39f04d2101491a4381873e05ac3aa826d07023fbc1c692350bce1cdc20384bb21c64cc41018083031d0fee2f4856908e644d432b85c50c561c54a048233046e169c2d481ed03d20c3c84843c9824207440d4439782060e0e02a80b687031d44136905d246a05ac9c387390e6e179c966855103c612ec074933105f2020c028829286ff1b9c9114373806a0ac415b8301088d0cae32580f686370f2c2ff42f78dce1daa0b3c167069a390a178c6eb23990ba624a85d4859b0d141cb814506d90ace1a2839724d10aa62d7926f1a52173c0a38141097649c47b242a3852a0ee2028c05b00a20632141c345072e48e213cc5330a5e09d622a850e84bf00cc011814c84bb2ae455785631539096e050854d257909662c18532843b1b04287421b9682133c6b841df8c8618f435541c38f121df43f3883b1a06158418b41a18b5e351a0bfc6150c2e400a0afc6cb0e1d04be36493da82571e9409d40f78a0a1b12065c0b501a6041c2d082b2819314ac29880c3820e02d2060c7370e5e0e2203dc307258100a609081a8802f26444d783eb07e6264a009c1b71a59003e17d871b066d0036227929a80130b54383854f0d89001e7e88e4e80072efc6c5800305c60a346c440038012001c0758b791982000c03d800d254e14ec0148d991b0a0bdc6c593a11b1900360018b790182001c08a80131b26360400b8d91001235f4660800d1b0a003c3be87ab21261374452865f28c620fa009c0091afa2de429f8012801f36040068d85001235f45bc8cc10182001c08a8003002e36440758077001e00146c78ffd0cbe425c9e1400da8ca2de466080c11b1201ec00380eb01a6070c87f877d0f0a1f743f780c31b0e2be40068d8c818701ec00180171b2219dc7f040c180f6000c06380091afa001c07580d316f233040e181130fe636546cc80291b0a362ca35948080f7000c1b7807b1b0a031c0048d7d000e03ac5bc9087198101ee1b780c7001235f400380eb16f233045fe8d83210a43fa014c0171b222de4660853b1b321a0c0954017801235f40038b790a7215046ca92a7002700a46cc400380062efa006c21722e5000e00680091afa001c07580d316f2330400181c300f6360c10a80c10efa1f74849825b06de362c0098d8922e6361c00b843d1b02427404a821c802f2de466081c300f6360c10a800701d6034c00680c10efa424c12d836f0fba004c6c491731b0e09740048d7d002e23fc12c81cb1afd030603d8d8316f2330401e800701d601da03dc2891b15005e0048d7d000e03ac5bc8cc1012e02540618d871afe0b348434013801a00246be800701d62de4660810f1b02071c8438d8b06de10ec0098097012a5142009c0091afa001c0878d81038e03ac5bc8cc100ca2272007cb79198200fc00380eb16f201dc660400d977e00246be8d8d039e001c0758b79115a3302004c0c1001a424c00380090226365407580d501a62de4660801306de1d5400b8d85065e0c9c83a807b1b0e0d3400782f105de36646c68d0b08261cec12f85dd1b21003e00b8d85001a424c009836f20ea361c0038009065e01ec3aa80c1021e36040758b7919820194841825b1b06003c141883319ae07149c840c1800e51cc004407b802e3614006909300260dbc83a8d87000e00240758b7919824aec6c1908310e60bc46c68d990ed24b3200bd455002700240ef946f001a201c0038009021e044c6ca80eb16f2330400184c90a7235949f284b11b32364c32f86371b0e0ba466683c91b8100363be80070012) (ReplayFast.packedGroup 6 0xdf6305837c8d1f114c6944357a3f649bc099860d198a16bc3a3915d1b0a344426c845326a21a3c33587b1244e0ce40a683a303060d5c31792d904a21b141ae8aef157e2bac85688448d271bdc919427183d20f541ec8271134a268c4a392fd132509c61ec81e907b61a4c1388a3317ba1ad4571427184e20e8c1ec86bd0b4a2fa235ec69304e20e8c1ec883514711a4e13883a307b2404a138c1e907aa18341ec86bd07b209c4501869320a6285a501c88f167e4bf459e427187b60f541ec827090eb21d43e246bd94762e5c5fb92fd17d510fe0cb87f884e328945938acd1c622e2206fd00126ce179a039c16b0eaa01c403980df0bce108c39c903e810b0c7414582dc80a305ac1ea83d912220144042804d26a209c41c3843f0d79244606c9271122125be09b8bb292b32af450a8137165925165658a23026e2da218ac155031907de07d831503ee07d243ac7af22fd1a4e3498875147524463aa9095280521d61f98a168f6316bc6d3866b0fe91c964e2813712dd1c8e28a853721791a264e9835c877349bc099905a86fb19ac8fc431f93a224444ab41e98c0a07a43aa83d907aa0f6c344831f0576185c1be8a711956301c5e483b917050df61be8bf926a62dd21bed24b0e460df43e9901486fb413c1be47239422413c576431f83d21d5439e868907b20f541ed8617063e25121bed35314410c7e925875e83d31a241ea861707b607a44a281e907aa0f6c18f8617250204cc4be90df133d0c7e1ec83d507b6286c8a285b703d2186430a861724de05040a38d670b9e04cc6ec837d25b2088418f8aef21be2e5a18fc3db07aa0c7c50990df14590c7e1ed83d5063e2c6c56d8acb077307ac978431f87aa0c7c598835c863f07ac0e080a31b0107a62db8a1b228a1a241ec83d50c2e0f6c15d81e9063e359c1dc837d26a62b243d88b36877316dc4ce87b112f50df66c185e1250216dc2e7805d08aa4eb4938937f0c32185c6bf8d870c96418c1be9396863f40545768e69250107a634483d907b60aec0f48a03202907a61ed83d907aa185c34483b903d2295496f87230ec107a61ec83d507b616dc9d686890c2e0aec2f881e91ace0ee49a986190c2a17a43928959166e26745d2855702d621d45e0924d0da61b2418f8bc68e4b4d4c1f387610ebe1cfc3918a6b1442255c70e816b10e91c8e36481eb0c5210c42ab830b0e1a1c7c6c643b998f62c645dd86b514c907a651b8a03140a0f9c3b0875f0e461c941dc82ed03d231ec58c8e3314c907a604a86271c7a50240f481ed112629543cd85c70f7a3322562c227207d286e1ea886903261a241ec861707b6286c5388cab164a301c0f592810ff2322250dc3d510d2064c34483d907b60aec9408a1a946f2eec80a8e3d1455286e50d8bbb202a28ac56c8f7b1765286e5018a0587ce3c549c04a03a86e437c5764959977640549e98a2a928b29c45928bc90d6a322235ed26305b91a8e1f091a68d270f9c1f08a228d13181430b83d507b6363c34483d912b21a4c5688a0315a62b546ca86a9159d1a4e1ec83d507b6363c4ac8689128a1a4c5da83d507b61a241ec8b89175a07ac3a385b7086624841858b2d074605441058b2b1c2a07040dd835d06c2028c0c9833904620b748a2873b0d7a0df2349c68912b225145028b87172e2e346ca8b850d461a4c5c98a370da63e42502c959128a4c5409b8e2506762cc41b0942d143637ac118846708ea064c59d8e80928b4c044a249598d1225645628a13140a25041d1935314012b1656f86a915c22b145818aff1b2a2c6a562d34903d625c41d1935315892b865858b3316092b7e56f8ae515c2365456e869d0d262b9c3ed8ae89b2b11bc2af85e90b9618ac0db852092b31a244ac4d93945e17a451a46898e8e16dc8fd926f22ba1a246c28e1907fa152c25b91f892b345741d8833d12b238946c9495992960cf4712835d12b2251c9a983a11285364e86f894b13a6268c59989c69b231cdc9cb4d8f87aa1a5435486151a4e1d1c2db84bd0bce48a4a038d8e946f2e445f186b5146d363e3a385e722ba4c5434f83b1242e04a48234d8d9aee301465f9349178d0df63aa90a11d424cac1be85e69b1711cc9e44b5d994a329c77f8caa9677197414393fe9657251409b899694372d7459d8a1b16662caa6c4d2631bd20e1a6c3c5b724de35fc6948e19177e22926c0cd8105b936163a3915d1a22179a6c1d2810b6e1d5469485e7023e26ba177c2ef05d63cba6c0c31d064e50ca6bfc5b7275a49bc69f8d7d9e524d8a6bdc9e1135607ac4aa4d779952377c5374d719fc209cc18293da9adf1ccc2f34689a84e16dc3a391fb24de457424c84891f3e1a249d34d6d9c1e329a6b4c1b126912cce0f59348950f2a1c5994d679e524d626b2c3e721a9358e09681ac9a7f05040a3803694f3071453c4d3b838a4e522d3c11f0b4d10ee1d5843a85fb03f417e4d35838e43e2696c0fd2891349e28093ec9a1314f49bb4d038a264a4a09ac113026917ce03685f299eb14e4a42400f8226003a675c64719d5339601c8d02887f0be421f4ccb8a9e373a664c1b127c533162d78d04835f07640d74cc1820e469218cc0fb06312ff603693c097b304648b14bc38816433a5dfc34f1ea92df60588e348aa71afc362855319c92de6081923e9687135c8d74b41a66a386c6b94b2180b6)))) (q (q (ReplayFast.packedGroup 6 0x1cc0598a0d0d521a7c5038195141628241bec4731d450c0e35280b2832b1d1c2d791fb1b0a45741fe848526a102ce03983db163e07a401283d915da0f5456c8a11163207ac589819516460c0c4228639118222f43148eff0aae2c943a6861b06fa0f7c3b5861d0d92497498d8b01016609e21bec3db07b20f540f48025032a2c8c0398b1f15da2b645088b1903d62c4c0cb8303108a3bfc592861b0c52155c31c843106161c7c364931b16023a6413c430396320c0c21886290616155c38f86c90dce1d84592430387be0f9c1bf8b24832b2b645088b13032e2bb458c81eb0c5215a42b18afd1602418c82a8b0880e70f6c34a83d500e6224c0f483d9004a2b64589819715da2c640f5905507722c22039c1e90d2a224c1ec82bb00e640545fa8197032a41545f4419587b21a5415d8073202a224c0f48bf5032e065460383d905764054928829519e217e436486af1d5e300a0cac3d90d2a0aec0399015112607a45fa8197067a00945fc875107760f7c376876b180a1b2437985f9180613bc5ed9063226a2f5a039c69507aa01cc1be8195037721c459b419583d20f5434a837d112600945dd830300e60f6c15d8381177207ac5e481bb032a23442d7836106ba1cac19c8ee1177a285411b83ed0c52070407987230be90e0634a83d506fa0c0c2d78bbf112600945dd81eb00e61d441b0835d04620ce46d38643209e0f7c0e084330ed6028c18587f086fb01cc86f430380e61a541ea830321be2672181c073004a07a434a88930ea20f5486f8bbb03d610bc1be8303039a06ea1bec8d711a62f241c0922a860707ac1ea88d107b60aec219842f05ca0f7c376876b178e1b243798313178a1a343d88629177a0704022872320f501ce01281e90d2a224c1ed83d5026604dc51d881906fa01cc1814a3ba4de31ea512c5af177e274a449c02511261a54532489387b6224c34a8a1091271a541ea8a2b067a224c44b83d9144a1a3434b869114d2293453783fb146f0d7440c8a54944b1a5451c4a018b5e2802511c4530c3612f2500c5cf140234a250ec5630e29286e0479404942705ac1cf92789403114c9a849d38b5e49bc6948d3f08a6173a4cfd32f174d1a3e0a385af0eaa34a434784530e6e2b1469f497f913637e24b7cd2912b313648fd494589da250e3799232922f187410648c39ac606ac0ed9268913707740d54861a4e200dc32593188aa7007443043039ebe4344928830b04620a54138ce9905b900960f483db04e20c0c0128553118604cc937860d11364d4c644890d826e29c2461c0250aa60d0c306830303d20f6c1ae889b964a2c4c50886bd832e43622a9c02507aa0c0c1ed855310e22b622a9c3d506060f6c099926f06fb2b641abc96f1455009613883db004a0f540f48303166e18341ab8ac914422dcc0cb8d6486af0d5c099926f12890d5e86f8aca86070c0c8ae83db06ae0ec4306897d21be04cc93789d286af0c0c8ae83d50c1a0ec44cf4303a2ba1d1c1ed83030b5e47ec68885e70c161a548fc430384e24d4c8ae802504e20f5418183e7076225fa181c3d5004a09c40f483db06ae0c0c980815086af25641ab8ac314024bf45604357867a0d5c50e8b5f032e4e021abc1372602250a181c3d5004a0f6c1818cd315790c0e01283db0606334c500430387aa00941ec8759083e07a430781ab1c0a065c9808986810b0f8497b405188460be474d402586fa00946fb837d004a34a48fd845324de05043aa93630c1a33142d783d50c1e0f645df803701b2108c1369392804b18341be860f004a09c41ed83d507b201449a481e50d7901ce0cb8c71026e2c4a028c3d907aa0df43078073118604cc1ed81e902d600943aa890d03160d5c0c681e511360c0c39c87370bce182c68a80e900a2116c22985530a5636244378084921b0e7c1be48c387b20f541be860f07b61af41ec83d506fa183c50d83db03d200943068a2503ca0ce4511835d1425226e44d890d122e10fc4614a2587b20f541be860f07b6289435ec39f0d7928b670b88988d7b1af41a88302944b009413881e52691288e86f905b1629286e1cf830286fb00941ed837d1436288c30690df12f9288e1ed860d13a5286e1ed931506fa0c7c012827107b64c544bd83e719a50df63aa8cc524de47ec0a6811f247a0df49b0431d852a3aba012d31507aa235c012839f0639285e019802302a9285656c8cd31791281639b873502de04c23d8cbb315b250b45154025804a0c761ea899c862b04248a7402584e20f6c1ea83d90c1e05ac1ab831d00360c0c1a886bd0c160794074826922ee48d200dc01b004a01b418a46bd82d6062ca02804f02a90d5e100862f021a5012181d26924720c0c3068422863b05ac3aa8cc524de18348fd93631b221a3a138c31d06ae09c41ea83d90d7a1ec419c833b26322c9a3d8c27124de04cc1ae83568d1f48f498c814d0d1e49c235ec27124de04cc86f8356863b0c7431e86bd04e247ec1ab83d907aa119c937813321be2e3c7518b90863b1af4138872f26c647ec22c83db24de33142d787b1140a193496c82210c1e28549b090330c5e330416e831d225d285630591f923f528163979363284e497c08f8a03a6a224ea3d8c459005a196432646bd84e247ec318835707b20f54233926f0c7604cc32890df171d0d5e1ed83d903d20f54138835715d9) (q (ReplayFast.packedGroup 6 0x4cc43888bc830701c40c1889524ea175c233807107621a5c4968ea3124d225644a80710762241a44ac21100e20ec444a40bf817e01e244ac89500e20e9c71888bc8db346d4672421180e20ec446340dd829235f2038d15d10fa01c48ae890700da01bc0c78993042245740a488bd0266037436c4071a2ba236c037806d141222f443e8071263e063a038c07100de0f7c1c388c707c20f4c469401b80de006a504d15d06b21704037801b10f927169eb8e9091d7505474940dd80e24e1c30680dc91b7236c35488ea933316c47f4499380da01bc0c6497f8d7e1b1418088ca928f3e4c7204919a44e173459049178e9a288c2f346dd8dba103491148e388260bda46fc09d1c4d23760528002802350e40088e008bfb17f42a693668847035c1e984228dc72134902853b05ce1c3437143198a760c62468cfe70ba9230e8608d44912701ac2a090b88b7f1cec2dec5bf0b7a00da428cb81180a0f845e3484d8a761c342ba481583ae18ba3f8c6930fd51ec648c94430cb91e6610081148e47165438f469d84ca0a4a347cfe10d8119960d483ce8a9f153c9e74607813e33b22e3c1db24ad16b66088c5908e6318a2cfc0d101ca167a2aec6490c9634fa27bc06d009e39ba0eac1930aba01b42d6817b03aa036417f83070b8e181c39a84f68c0f075417f83070d81171e32485070d8d13de39b864b09ed075608481d50b8e10e410645c78212075403686070be603a405093ad0e6a1b122d6c10903aa50a22b6c955026e25e22aec10903aa0604a1444f78262020c01b43fd8a7638e211dc1130b3d085611d82148773342440a93e483d317fc43485d0819f14bc067852a832b022414940b39a8e1cd493540ad8c9608ba039c3d5004b02cc0ca80ad14560cf451b8195015a0094532807314d607a452f80b307b617042d283b902660c7c1fe8a690c663c0c7758a4d1e2628821fec19507aa02b451580b307fa10c611890d087fb0654056802503d2299452f83fd08ce11a43508e1c87fb065405683fd14a207a452f85a5050e3fd453643fd832a00940568a6503d201cc5358a5f0d3629bc1fe828714da1b2c6d290650e1d0ff6233848d1c3a11a21dcc195015a02cc1ea8327a1be28aa056c025032a02cc1ea80ad17761ad43e98c7a815b07a40ca80ad01660f545dc833d1c4a0c9a056c19500e60f541dc819717820c9c2d280b3026e02b40f5802507b24bac2e4899d0bd2119c5d286a1177a18cc23a8bab0d4e2f1c9ad8bc91dd6070459b80a3073e14cc50d8587122d0ee605983271ef602b2193c0ad03d607a40ca83d5077231c45d9819707aa07a40ca89d107b202b45d983fd073e230c0b5836f004a0aec9a4842f1d5639b464483e507c618741068109020604440b080eb064e341c6d48ecb0f563b0401c81c287fb1a8c5b343b981661f4c1ea8195133a0f540ca88d711a616bc05680b307b649bc2e783b906762cdc34783fb87be413a1dcd13d0165065605680b300e600940f483db07aa0f64186819507720fec980820b02a24c0435481eb07fa10c409b84f7132a065c4bf44f78b4a17a42e34431a6024c544c243fd86763894042899687f706541ea83db00e60c3405680b30d524c044a58949109a214435289550d3e0fec4a843b983d20ee4980894c87730f541ed8073061a07a41dc83ee87e30e8470a43efa60227121dcc1e90d524c044da83db07aa01cc186930102a202cc09b8195015a07ac1ec8025041617a470f4195804a0f541ed8073032a02ca1c0c69f19150656186819506074c044cc4195832a4c044a741958d6a4c044e340ad816601cc01283db07aa0f640568b8d146a2fe418686b517bd02b60f483d9016601cc1ed83d5015a2fd4519830d17ba06545f791090bd2362a0cac0ad03d20f6434f8bf4815b0f640568381180a1a6c05683d917f601cc1ec80ad070230141ea83db032a0c0c15d9015032e2fa403983d917fe18cc2d780b30576405419e92511e560a54328823108ce1754194813305ba028c0df438187b206540568be90b5e01cc5ff838117f64994751438187b20f541ed8073032a0c0c15d80ad202a065c5f48bff0166509c5eb856924a21c3c14a86c90d964f6c60140ad87b20f541ed8073032a0c343cc83d907aa0f6c039819506060c345c4819701664354039819507b20f541ed830d17c62cf43a1838106062e240cb88dd01660f7c91683f107de2fac82486c9015a2f9431c883524a216b414d85f907722f8434e8bcd07db15a40af43b9865a1c3c33282370ada13da056c3df032a0f541ed8073061a0f649168beb20921b2430e8e67167a2e241f883810606065c5f188df11ba238c05986fb01d203ac34f8be124a21c3c2ae8711015a0cb21c0c3d907aa0f6c0398195061a1a945f3430394720c3451841958b4a00941ec80b300e60f540ca85e906060e0435a86a91b250e065c88993170a0e8c34e8b27171e0cec982430387b20aec181419581660f6c1ec82bb032a4574181d01525fa28e20cac5c125d650dc09b83b1128d02ce1ed83d9016606549808968832b0f541ed807301660c34181802503d206541c08ad71622065c4bc83a30d462b1a186c30d07710e068ae83b10d520e044b589710bd225b21c0c96b1bda25c2186c3a30e8e16bc8fd8d85061a0e021dcc5af24de47ec6c2825f070313649a8419587b6) (ReplayFast.packedGroup 6 0x251e00d894693a7006c4e94a2580362892430c01b10c12afe00d8b20957b006c69f4911803624424bbc01b12ed2a5600d8edc8e37006c38d42a980360aa212dc01b04b510f600d843c90b7006c42d4a93803645c2178c01b05e11b7600d86dc9523006c8534a8f8036428a541c01b27dd01ee00d807a9497006c9984a498036497a522c01b2865290600d912a947b006c695440d8036103251dc01b214928de00d925c946b006c6984a3180363762517c01b2539288e00d9190942b006c9384577803615da506c01b22b50d5600d83549413006c7ad4a0780363d8a3cac01b0f29264e00d92be9287006c94a492d8036354247ac01b248123c600d91d691df006c8ec424580360912074c01b01d1237600d8fea806f006c01b489580363f9a446c60d186a38f452647658d4a17e2398c2850e3d17e62fc8c23107a26ca2fcc72b0bf24c044a4896b026e21c4396d31513051cae1e981988dab1a544dd45ff8c9243122fccbd70c1a06646288c35149a07ac42485ab87aa2a622b3c34d0826284a278c1eb221d066630b819885370bfc17b419985361a940cc44798e661cdc1a482f720824f6223bce1118650ae615c8cff05fe1daa236c0cf016a008c80f446b8c864ec20ccc29b20220a6c1d6819887333b5c4ae419985360664288839918322e6c6108c1b08d62bcc51f88f311ea1a5460e88351d460cb402582330b5511ae1ed8a911ee62f321ccc29b08da0e642358af50d6a2902235c5a5106a4c044a4439987b611ac6168bcf15260e645a483e1255d11ae23b846b17aa0e645a883e125ee292a235c5a5106a11e42d2834313f628bc7b685f508d63f8c36484ed14920a5436144798b4a20d41cc8a1888ef30f45e88f73152911b65d18b8508da2b3c23b8137144d11de4388b2907424042236c3db1ee62a0a235c63522964b6c39686c92619118e02c932c85370a6c61143bb80e62a6214dcc2f174a169441a8a4c83370bfc15a85fd19cd06660cd86a503310a668f3889527b1066e60b8c2303321a4461f84751d46311a0ccc3bb03360a646058b99182606645e58695182630446078c15232e1caa0cccc090d2a305460788f111de30443658ea30daa36947d7870f0e2211b423c84f1053603fc0cc905485330eec14c8463183246ec39844638532066c2318ebf184213bc83d86cb0d2a3072231c2990776066c60f8f051d461a54621429987760a642318c1a85332e845ce8ebf1735066e60b83bb0bfe30645cd88f5183e30844798c1b09de066c5e69247052e0f64548419b89de49fc923907b08d611dc14d82990d9e159c2fc81998332066c84845678ace0c4c38a4731a4fe30aa2ffc3bb0bfe118c23a927f1899118e61d8c270b4a118c7f645ff97423afc5ce4463832e29121ddc463077617fc604472b87b22a3a2ffcc0b032641521ddc8dd08c617fc39883bb179a306c60e8073146a2a421ddc7311836118c46e85ff183a308460c8765032601cc54886a3125a3db45a3872b0d920eec999473191ba285439884750eca118c46e85ff032622347518bd2911b11d475186a3262a2d3a398c73111b90eee1ef83ba8ecb118c46e85ff0eca2e622ffc7450c8617fc0ee888c91bb118c35586f30c861d2c3b581e30bfe2236946873a88c7118c2fe894308c617f439a888d181630445cc88dd17960f6451b8a8e91bb305435f86c50d920a547b68a8f07b62bc473b8a3c911b223423185a311ba30646108c1b183a01cc548892d142a2f32496cea3217e144c2fa48dd911a118c2d1892d08ea2374511492d8e6222323b2cb9d0eca2e6a446c4630d5617f44a1476588ea24b2398c83d1371118e39884ed0eca1a542318c0b286a3022231c54d0a12118c0118035140e223460c8b9b184201cc5488c1b0d821b247b68bcd07ae28fc05e8af304a602940cb8da2911b22346138c2923763a8a446c88d08ea169450688dd87b6264a446c54d0a12008c0198745187a28c454a8a0917a22a541eb8a45111a055405e88dc9463142423183db262a5042503c54d0a1200d435d904900e641023b2c73120021aac74686430de6396c0398cfa8e631cc4363876500e6281c60a8a8f182228c45e58a37981e0cb411a83d715e1281e03986c7140e288c6108a9114622f3460e8a35865a08d41eb8af294634bbc7b64a2388ea283250ac745209928365058ea3152e4dbc57d4a0b87524042503ca071529282685f85630c1a30ca503c7450d861b248268c3d1eda2f424c9cea315f6291c09b85c8925b3a8c5cf47658e621aac363c6430de61b1a398c7310eca1d1482492d90df601cc158476592861aaa398c2ff00e60ac415a822b0ec9032e4968731019524b6282863d0d8a0f14a034927816214ba2dfc0bd118a015c14340cb80364ee431e80cb01ee125c15783c30b7d241e61191c3187d23ee50382351489236e39d88d380364552463c01b047e456c32485be917b105437d876a912b19249fe412f852a04ba43ec3ab0891219e14a82c6804f12142e7401b804e006c1d6915d0035062635084a28037006c43e40dd889a11ea00dc0270756062406e801a84231ce46b7418987ae009a06ec0dd24dd060e29c84aa80e317c40cf406f8e721752013c02710fa1aa4013886680db0f847ae8fe2804f01c41cf8071004e01b41d888fa80db060c1088071074e0ec4037806d0312))) (q (ReplayFast.packedGroup 6 0x2d3c2754dab85622d626d4c50727bd368e5c08a6f193e4bdc5e34d99a832230a6cbc6491a0e088c3834d938a061b126c8c475190d36166c28cb298ff2ae465d8bc717023cc465f445d88ba179a5c4cb8918fd2b7e8fd916115bd363e8fd814326c2458499f4d8d852e28aa6c4c8851b01361e77e88d29b0b29a464a8bbd0d7a2dda33bc677052534ae6958b7e9b07360c4d386aa9b07092c3554d518a8e166a267cd831aa213142678fba9b073ed46ac84c91f6136063218d80981b144c6064d819c7e286401b4d7f914a4cf49334d7da66e1faa6b7c033094135a60c59340988b311455b4d6798a2305c2b18c349acb03540674d519ab613046ae4d4f8ce60a4a6a2d3f70a1134ae65e8a6d178a1af464e49039a5634ca44fc903113d34fe1438a31238934c67ee8c6d190e37ec6544d2b9e7a13247a04b5980121b025abcb5716b1344618082b09a0f1b0436180a111a5340602e8b8699ff01742504cf181de4232676cf0d1b8e0b047974c53990a11bc63543718066008c0a7423d80fa0dc411e4c4595464c3c5584903920631120fac0f503e91dee3bd8d53098e353a3bdc4cb0ef52ebe249859695432ebc14b8aa0988b31146294ce7852e2a8a632c55f18d9318e07390c88e070bec3814c598ac211bc6e64c4f88e6171244fc89f189d310e5248c41942a4c62121cdfd2856124c78c8e7b00ae234412180b501aa041c287903c9877066457f4c339aca35a486f4c2da1ae02d42c5862e98570c143b54c2986da051412c932d1c05309ea158dfd24d605040a38a48984b092c9418c1e849f37f42498243049e234227dc6310cb911b64c185890c0a080423684fa983f0e9c93d4c1b86960d2432e8487092e00da60cca950e3d2b86a15824315c2351a60ac49324f90916a1580b31a8e124c12285d68c7718ec6d34c13891228ba608c0331431303e8228e9496372c6c0a7456d8ada273a446c61d1119302e0cc8c2496a34d2c1e74a3d9db625024d3d26b28562d446fe495192a239fc4d3439d873a28f25f1c0ed17c52cae31d8b2a877f10441df484d81fe2132429c0ed10a52f5607e8bd48e0303d438041538b9a054a5fbc5890a652fae0cc8c4097cf16cc8b741c381e6070a5f2c53728890ff617383fc97c701148f8468386161a0a13dc39b04f52f862db8e1897bb03eca2f4bd58a7247425e7c5611fc92f2e02a8e7a95eb052c3a246858ea21cdc3428a2e8a172bc457a850a977f01742514bb58e7645842e693ba8b6b1ce42da85b3141a0db25abc47316ad2ea62398471175103c604980f088470364211468589761a12491d2f50b6e2a4a3a9c3450ea60e54136838d02de248c5064ba38e7245bc5d14ba789762e5a5d1c34915aa0ba4517440da446186c20648e9874e49ca122c1430b66091216bc2d711d12e861018190973b080c821457d8afa164420686130dfa23725ccc9eb13120fac4d345938a921c122bfc57f0b262e625cdc7350e6e07840984b358346180a540ca8116692e6630e80e8972f1ce41a592168dc703fc371420d831a074c1064b9388ce3ae25c8caf125012e3e55e926e971b06dc1ae4b8988de31925c3d227029d2e1601b8a4921812d7e2dd8b3c8de31064378933296ab0c0495c4b53849a090401b4153824a054a5a8c63f0c822b525a7c0d301ce16725a4c63d24792cf63aa93a8967707ac7524b319eee4162595c63f14052ca62a680ce964f16342bd80e896430354072820c963741149134b03a08a48f257ac54d15e12bce15a86c295e316c470c4aef81a2035430f4aeb8b621cea574cd05006d103e207841101d12b560a58ad495cf2b842e885cf090a2af2570c5b3112a2af424a85d68cdf14ac337852e95bf331424f91fa959f16c45674adb91ba17e407441ad824206b256bc55519a12b560a1803695a708141cd8ad1865e1122567cf2123150ffe1ff839b1d790b3612482cc959b285446144b7896e34a2513c31121d128662dc8a92941704840a749b58ac637324d7c6431b4d267e0cc8c55174a223c5a949958406260a43ec20310f9260e2c4862e8deb1bd437b80e88b43260c59c89830b422e124c1c99f07c24cbc5aa4949a5b20ada1dfc34d03c207741df839088ef07ac776419b8dce066c17b43998dce1b7419a904a855343445d242999eb207020cdc19b05310666154935d03320aa41eb8c3f15fa0f441ec8ba508ee206466c42d39a021daa154c2a926022522154c949055240444dc82d307420f544c1839912d525261548c3f05a62bf487983d508ed0b4e1e982a985a64c0415442d385a626823a2c5af15250b4e154901107620aa480883a1136a0aa43a281990d2a25244ca85b1250222dc4d792270242283ca0382d29293289c4a48a18936b282c1544995932a260c351819713692b1644a85d0855306644df860d11fa2b141548a009597065c7f6494992d60f8419e842f06ba25240d890d4958b2f5c61a8a4d158a413a563c0d3241d2b165d28bd707c22d4a520c0d32015246606a80e5040d223630d80e888ef2bf411a8a98833306641e884768dbb186c36e4765865e29022fcc2050c5d11de2fc86a508ee308a395c105017511de3b28bd70bf21a9430681990e56223423b8fd3149a3b7c1ea92908037006c48c48d180362342303c01b0c0d237e00d88de8b7b006c2de48c38036230a2aec01b0ab9) (q (ReplayFast.packedGroup 6 0x12843978372897308f425c824b1a95117e11e824b08be0dac11f824906ca352c1ed83d3056e0f5c20f8695133e4d3c5508a2d11a2127c5078a1888bf0f6c11e824b0b2e092411f836b04620f5c1e9841f097226045d185a108be314c5a685ad168d2e8e44a85d49303127c5078a310c92307225cc365049208fc6c4423d89723bf411e836d0e6e306c4c0823d06da0ce425c8efd174635b439987570d5535b61e983d707b61a54346899f18724d3c6fe8d5fa61e27166b68c4e930308f41b683490e6e12e477e83db07a60f5c1a389c513022bbe3398dab0d824dec6ec498187b612e477e823d06da0d1c4e28ba307a61cdc1a483d70d2a26024e2c7d100a602047274981a69e107c4d7819114820ac480488819a9e1b02072c50509fe018405893dd01ca133c074867ba6f619da2cfd37b1acd08f62cf836709720f6c1e983d71cc608f434f8747260219ec1b886811102193439d8b870b6e2f2a440c6b90d021fb457746b98fa24ef4299423d8b3e0f5c1e983db047a0e4e10a8c7f269e39fc8338711180e0c4455d423d9cc6167c25c8efd07ae0f4c20f83db1d02193c31e8287092e121c9a78981027e00dc1098d87072608f494886b91d060a4c3f58de90a0a187a11ec3d706b23c9411e8d5f10d640ac14789c4847b00f411e439389723bf473183d307b6167c22f8e81050e125c24383d7269e260409f80370c7a361c3278511083e0e4c94888810d731f4435c48819d060a4c11d877a8727084c79288810fa20a3c6f283931f0922064408e8304760a4a6c3cfe11b0d260631e841f04163f44340814f1b5635c408f937b13013a062cf86aa9cc7167c25c89a71a95361e6c38d07060a2d62727d3f90a65167e1eb83d30d2a1a344cf836709723bf420f83db0ea2088c33d934f0b3e30e46d3813f028a286449180371cf6099c3e891f70525369e7e88c4f13a1167e3a8868d0cf60f5c4d781451b1233ac1338d6705261f4404485330a62167c5484d67a3ee0cdc0898532935f3f447cd422386ce26bc11146b9851e3c6a323ce9f0c8e3ed42638fb08c8f130c2668fba8c8b234c35c809f1a0d12e68ae83d707a6107c1ed84b906da1ce4399864512924d3c323868d133e1744550caa118fd32fe34682871ae238cc6d5805310b74dec149464587a60f6c25c836d0e6e1ccc39c834b0692191422f8dab26f6485c3558d711c66020c149464587a60f6c25c836d0e6e1ccc39c897f09da165c1eb841f0d1a267c9a785d10936390c7da8fdd04ba29bc75c8c6c89730f5c1e9841f09724d3c32286478b2e0b5410a8fc31ace3f746028cbf1cc62e02322c3d707a64d3c2cb841f07b61a344cf8223093631fc7218fdd1f69088e1b383db07a6369c0a581430c8e216c322822301b21c1225cc3d307b6393c74086ab0c7a0a1c02e849d2076115460e445f914a12f422f84b90fd53a06740859707ae0f4c20f81491f32359c7ee89f49d07039c06a8b59066e08941494e4f9d020d9c1eb83d3083e1a344d78e4e9d030f4c1eb934e9bb73a045d54d139c863e52600cc01131e27e41f589ac90c7344c4318ef09a9745743554bd19ece3c7c1608de08ce7302c5e88673060a0a4a466d3bd0c5d12a66a58eef1d1612a46ed47058e0a027c20f8935115e235c49e8939269e2332740cbdb16b62a7467e8c6a9cff2f0455a8cb519723cc45bd4e41990a320c36b8c889b2f11cc6734d939d4649fc65a4ce7990a339c5d94d6b88e6321261ec24b050d30e65de8cb316ee39045584c218c920dce1b98d92983b1fac0738daa9817034c06a87068d730b5446986b901b2365a5f5c6491bd92f4617d8336979b0224100818e969b30e461e8beb169a33845e845ad8cae0cb423a85ac968f30746108c0b179a33845a3477798f6321c2b18c5a8b432a1c73685a106fa2a0211cc03d00fa1dfc3bb82391ad6085c7a68fe11ed5393e24d899f0b2e39fc721ce431c9e320273fcd311f6938e69a78e389cdf2ef46588bfb1966486c656487b8cae0cb443d4e6da85e48b41f383eb16591a8e3518e6998e2065c52a4e678e5e37b271ccbbd16ee32bc1a18e389ccb390c730c32d256232d2629c28b099d2a8624d85971fba3ed47b48c531c86393c5504d118d8a344435f4e4f88de11cc6334e4388e211cc62d4e419e6232ba71ccbbd25b62ac26fecdfd154538d67ee8d669c670a1c518897e945b12c45164c0193ea30044f64e2793e626744fa8963119a27e270ec67d200e0a4c34b82729c37263c4d6935313f1386619689ec9c23005c20f820b1c21385e4ab89c3014a376a577ce130c3e2bbc07386729c27038c0688672912b1cd4a0c88949c2325447774e0593c607ac4d64e019dee3c946f28f4b1f0a3b4c8984dfd990a4b6c5d94dfb85aa37e69a782151f3937de3bd88819f82357c2648fbc90c71314779485f90be220444788629be33d445784ba78e662e9a6dfc99d131e0d0c00b8963133a4b6c4f94b3981a609ca1a3c347145e0dcc6df44bd897a4cf445280e715e527164e28ef7167137b695286be93033bdc4e289809bd700cc6d44de981c6034419b4ddf9abe13147de46e581c6034415886e50d8209cc91082928ce70cdc88942578ce61b02072c0e301ca0ac419b86c104ae0a4a6ecccfb0525375e756832d1969373e5178e949b7f1cdc6c98a2e9b7b31fc10a8710969f) (ReplayFast.packedGroup 6 0x1a8411e82230b420dac03785ad04b2453470145ad8462181443d8d848b43088c11e806107ae16842d684a88b4308f41eb80610b4216b6047808d09d216a640a82070c5d16861b38223047a01841ed83d307ae47ec30285a1027e0514614859f006a192c74185a90fd516863408e1d15de18bc39a872f09ba1f9a11ec3d707a6107c1118dfb047a16841458061011e0db439984e1172d1686111823d0952092411f806107b60f4c1eb85a111d206342588a4102ca234c6d545a187ae0f4c03086a1044608f425482311c323842254c3db07a60f5c254406f80de175411f8249112908f603091fb047a21ac2d084e112751686030823d010e47ec04783d707a64d3c5c3873d011e1d7c4fc423d87ae0f4c1ed822323f64d3c1b5841f047a00840a2805515de384c39a872f2302438c3f685a0847b0dac1b3822300c20f6c1e983d71c3604fc2cf864b1d061fac11e8d0704ae33ec1558d2f0526402439d92d1031e179427545a19c2e258a2cfc64515dd0d1e325864484471a5c0304081a6f60cda030d15d068e0f4c040806107b6267c1258223189a227c6238a9925d22e921a3d15d068d12a61b6873706922bba1a3c3d707a6020403083db133e092c143889f17ae2a647b68c508103020412580611a9503961a380e51bbd117e8e385a1093502068ae8080868f3ec46ac84cb1f6d09d6347829284d73ec47dc8f1f1bc23b447a38ef900d637d212bc6c119f6167c149423d8d6e0024339408180c20f5c1e9841f0102088c6fd42258932304a111c3db07a6095c31e822306da1ce43998349069632fa111c2570c7a018411192670aaa1faa111c05d06ce095c1118061047a0f6c1e983d708aa1274291822504cf40ac31742258c7a099c00486c1044a0aac14990070c5d0026665800904c608ba133c63d1ae2216c6d5425780c21aaa111c061047a0f6c1eb81df0d5650642498499091228bc1b6817315aa3a0c3028d7c810301841eb83d3083e0f6c111808105aa08549a78fb90d5619747e3863f056e3dac67392c908de095c7df93ab18d22f6c6368ce116b5095e2618fc4844701841eb83d307b601bc0a581430102088c3558a490cb902060308c3d0d5501861e9869500c21a344cf406187ae020434a83db07a60184118824b0492099c135825708ce128469385ad1a55095e1eb83d307b61a5404080610462092c133826b0492095c064426b9c86195c71c425780c20f5c1e983db047a1a5404082310496099c27686051a56361412b8d97248d099e030836b24dd095e9a78657195e32c43588cb28447036406d870480c308f434a83d301021a34111806108ce07ec12b836d0e720d2c9ef8d2b24fe361212bc36700ba33fc0178c1083f7181413a40618d1a1a5411183d707a602049a783db00c207ec1b6873906720d2c9ef845e83f70184346869504460f5c1e98081269e0f6c20f81fb0fa214c47218fb31bc2376c28a8fb5021a35420fdc3670d1a1a541ed83d304ae07ec0a280c30a62344a0fdc68d0d020adc13380550a62390c0fd42678d020adc0a781250cd2389a12bc68d0a56133c721867723ee4df40fdcbd118890186346869504460f5c1e98081269e0f6c05080610fa207ec1b6833904ce150c086859b04ae020c517850108bd095e03083d707a60f6c11e869501021a3411187d103f60db419c8267021a150c048802304ad099e9a7841f0a66390c7508fb11f6a38e46fe84c7189d07ee030823d01020d9c027902b0c5e4ef42a1813f04d50186050823d0d2a0f5c1e98081269e107c0fd836d04ce4ca40308a2f068e2e9a22fcd2b1b0a4c3c6fe43479a2a0642133c4cf0c0a40d20fdc22307ae08f434a83d301024d3c20f83db06ce07ec2a18267027e0514135c75112463952133c54306e2095e302850e83f7133c750867723ee14ca0b9c14920562332037c06f06d902064428081047e09241b28d8081cb13442618d5a81031a341eb83d3047a1a54321888507b6099c1b687390e660d241a5897f04d60d1c27f85051ac6020404192fb03f6080437a80e90cf611aa040c6430102095c00b86430c42107c072893300a60a4c6f4937b200e05cc6dc84a881cb267c00b8643110a1ab432f841f01ca3d1c3e8883905620c043364081933e005c3218885083e119c07287d10102005c442841f08be19b632186c1056219f46dc895688bf183c37a426b87a60f6c321826706da1ce4399897f0d1a088c1eb823d0d2a2214356841f09364d3c336826b07a6267c9a7845e8cdb190c12bccfb04ad117e24d83d307b6190c39c873312fe107c1e9860520021a4c72e864717121b24981426b8692197c7a3826b0046117c15880e70c0a142222fcf1f1ece20e49a6872b1efd09ae7a383490cbe02f4342866d1071099e346822307ae0f4c11e8643110a0f6c516837319fe09ac09f8145006e33ac1338d6705261f44299860f144509ae32186b908be09ac67d8d671101117e35c885b08bd28b61eb83d30d2a1a34111934f083e126c5168f9490732f4441c8f66945b0f4c34a868d1c86267a349c471175211cc5ab8a4f18ba1af462b4223844649ba25cc6430d264ae4362422387ae1a54111445f9ace1ae4149423da2ba0f6c11e824b09720f4c118899f08be30e432b8ead1ad5117e11e823f08be3bf4124836b158928665de8297156116b69588e388b43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b60ca80e88c8f193498c45b58286052c1a28347263103062d785d10286052c1a283d707a64c642e7834708b2193413280c10d56139c14945ad868a0e241eb926d07a643ac2b240c19bd24df487580c1045d10663a7841904d20e222d0c01f02de49e4488938c8b3f08fc2de8da9141915961c6855990d60a4a2a9c4c10c9a00dc39d85cd275d0b062da88d10e76411416044cfa0c61aaa260c4852656032225ec8d3263109d6444827489531cd49d6446399f63a3222fc617002d01b63a686170335005e00b869b07ae00241e9806d07524d3a036c3db00120e9c1d483d308be005c4ce898f13d2258c348806d13d9117e1eb80090752301c8298b4486fb15942ac907086cb32bc6338cad19663d8464a42b5a50e1c8a13ac8d315d509ae6019197151908f65588f6d17f501b6036832c84732ffc3ed8bda8447120c56a420d914a461c35f4187a4de126a00bc00907ae0ea41d383d307b6005c4b189f5255e26b20b9ce0512ad05960f589e281cb25442178bfa80c334c47218fce8013002435380608103023c106927280c3002434d83d307ae107c1ed800900c20594307817301021a949a7823901ca1f4424d899f05160a3c3028e431bc23c7c7bf82c314fe2aec54289ff0d7a2ab20b9c46d1bfe162431782010c160bc460c40e5933e1c2c24d823d01ca07ec2a88cf71c8600d40178de11ab20adc54a91e301da3d9c7bf878505c20afc859416580c24c04040800907b60f4c1eb869b133e4d3c0b28c390472088a0b2c3d707a60f6c0048081030e1a6c9a7899f02e6018420f869103f606b411f824906ca117c9d78c53018614c42818037051605942dd92890262290451d41ad87ae0db439c87330e6e0d241a58373283225fc01b84ff01061b9454a82931fc24c2c139418780121a6c11c83d707a60f6c040934f133e09d404083d707a6267c11c8061030e40ac0bb83db0fa200241b5934f028a0d9c0b98511083e07ec22f8ea9035a191c140828f0e2e38041358ff1098623aa0c3c0090d3608e41eb83d307b60024040934f00c205141b3841f133e061c13acc3904473f641be8e7e830f07ec22f80e482e70f5c040800907a6107c1ed82230d36126c4cf934f02e61f4411c828b06da1ce439982751292061c721846284eb088c004806102e60a2c1b6834b0472022404183d307b61a6c1eb8081133e4d3c24d841f056905ce1e983db0012088c34d83d70102267c9a7849b00c2107c0b98691032206340728b2114822cc4a2b81fb0e121c7a111c08107ae018400483d3083e0f6c09f81450d36126c4cf827501121a449a78223056b07ec323859901b6039c2a186e9056a1c6a231cbd1252109d611c83db01020f5c00483d3083e126c4cf934f01ca07ec111ce391c86364a0fdc8a5097a00d45f541879c72313c7ec4173875e12c40c3408190e6018600486a700121a9425480090d36088c0b983db0102162403087d100a650ec29740618012018434d8223010216246ff83d707a60f6c11c84a902e6260c33e891908c614bc22a84a100420924139836d05261cdc54a86e503f502061eb83d3047212a4004869b133e09d404044a980c249ba111c0090d4e088a160ca8f06d9088e030817300121a6c24d85530b6a17420b9c0090d4e002434d86a502e608e400483d707a6107c4cf822304ea0b042c48d0d114a191a160c99f04ea107c689423d8e56330c05e871f099e008c99e41738bae018600486a700121a9403080090d360e4c1608173001208e4030869b05820d9c1ed83d307ae267c02e8467083e08f425480351ba6162461694131bed12a60a1805d08ce28c430791811b1e1cbc6f689f324fe27a2160c06105820e4e1b88cfe8583018402e823900120f4c0a182c11fee024406880d50666055c38f9287228e187c51886bb065637c2160c3d707a60f6c11c806108ce0dac00482c11ba60e4c38b871d0a460a4c5788fe104521b046c98d848727119c4cf823d072622946b291f88727107c6fb42c190be050c02e8ad514622fac6df423d95023a8c543406180121a9c00486a523f60dc4004869b04720f5c1e9841f133e01849de935104ea3e647ca84c11f2d01861eb83d300121a6c4cf823d23f61a041b88239083e09d41e9836b0d36267c1ed82c1056e0e4c267933d27561c7c3958060872716242ca80bb00c10b0625e80e484eb2a04736837d150d08f68fd800907ae0f4c35386a5044508e6348800884474d3c040c41f135d01864b189e9138611c45e8400987ae0f4c20f83db06b2018425f823d0b42023c11186a9001206440c6922901020b5410a934f1ac2394c76a803b023601f43bf907f027206d42318de681030f4c03085a1011e00240c68223047a0f6c254823f049205942d6400980c216841c98ecf0d52023c11183d7047a12fc1e9841f07b60d641b3836b00ba04fc05a800905aa08549a78d611e4e379c11c82c105863dac9be8f868013167c1a38e830fd602040048274872701842d0808f04460f5c11e83d307b61aa41c9866d06d608fc12493f50b5919b61eb83d307b6088c03085a1011e21cc35486a1072608f4254836700ba04fc2cf8347006a3a0c3f584a3001214143608cfb052637a430f45ad95060d1c60e45a1a2ba088c1eb8c00895308f403084e7095108f68ae8223047a0b541eb83d3083e37e211ec3d300c2) (ReplayFast.packedGroup 6 0x1834112891722920adc22f929110f60c447ee8714847b1d341398e130526186c38192990ed5089607383d70e9a185c11286a10bf609ac9378149047a0d143f6422581ce185c40a860d01ae08941a293190c6210742fd81991ee231b46308c6907da31aa20ec24b0c7e190456a926c844b183430b80e707ae035c11287770bf5089640a85af07ae092c1128149047304cc23b422586da08942ea40e78c1a035c1eb80e7068a22042ff841d0d5208e425a8839028a04fc91c8a1b04ca12c401b483981ce220420e86a90c1a08e425a813307ae11da25ac3450bfe035c20c926d047e092416886170c36226c28488790d8a281401b4239883a1aa407383450bfe21cc98c926f0c9608e220ec0d701ce220442d423990fe2b52073c3d7096a217c35480d7107218344a4861704ba039c499808f1d46119c47582390d92263c0c781690e9a1dac2f08b4f0839263e3a684d50ed5252642f86a911a70f5c11e89ac90bf035c25a883910b7404435548398e9a092c350863d187a216c41c44b58e9a035c43985af10be4044355926f0286052c3f3887f11a612d46e7485f8c7a30f49dc885e8b97119c2e58c851906339c7d78c86927f476c17b4933978229ac64c808516f523ae6c88c6c91d3195439386330b92320a467c8c51cc22336196944a918b32bc6588cad118a3eba2fdcc67195e2ef45348c95118a065c2fd48cb97f632bc5de8b7719fa2ac2462ca19195d21ee6238a99215e313243cc90b126224043ed892890a3142c9958af0902b24d444c88d7115e240446789148fbf16ec607423d847a27d23bbc44303311cbe5518c5b014a2952339cce9127e000a31acb67190a2a8c67e8bb284e709cc3ef8c2a88ef26b44b189c312ae11dc4f1425d84ba2fea1b4c03701b2507416940d786d2035a221cddb1ee2368431a8cb484d730145fd826b17fd03964fa8963135a270c5e789be81af039406b83a907ae0e5400b869b0d4e06641d384431fa219ca221c39506c7183400b40d7872a005c07280d70d361a9c1b184428ce726b44f189571676270a221c5af0e9a3a542ea8dd322c21932144cff320ee1daa12ecc9514d22ef40428b7681cb0f6c072421b93c6255c466904e81cb0f4c06b8395002e0e9c1d483d70c1a185c93789f513da226c10d80e504b9086e1058291051a0a2435085971fa20adc32e863f26a2086c4df42b7918a40ec22182b71b8a27fa06bc3db01ad0bfe5fa92fd17d105960b281c0847b233411e425d953a2a8c3ed8ab0847b4abc4b142398e1e3db412e40e581ca039e5fd823917d1039646692ae81af09fc1d383a9072a0f5c1e9836901ca033406b83af283a226446b88c9040e21e2072c36907a60e5400b83a707520f5c072861701cd069e06881a681cf008c010867305fe039c3b593fd20821b0a073c6c901ce18f4937860d13ea1c3c12e8777047a3db411c445f90a2368a17fc0230e5e2052073c02300421bec37c82b10a121b12072c3d3072a005c03680e5072a117a072c8e907a60e5400b83d701ca1dac0f1841d01ce0bfc36086c30c921422072c395002e0f4c474889b075202f41b4836305220a341d383d70d921bec37c80e50bfe14242ed897f11d61834074820b13ea4c0c08a40e5872a005c37c83d311360da41b185ff0a12039436287350262234a072c395002e1bec36483a907a623a405e836304fe0e9c1eb88cb0b4616bc43d83df1266183407289ed133a263c3a1834325c524ce61e86a123fd21ee44d89f510f6258a475cb9b11a523a61ca874d002d23364ce83e1131d21ee7b68bdb14722d145ca8bf5014a21ea44fce7b00aa030c05a852b01aa397a44ac24b072a49b409f828304ca00dc306941e910b1cd459e488184960e549368c3d00ba1a841e98881029204fc81d85591a7d22061a2824b072a49b461e86a10c7a2ed43a7805d0d364ee41eb93bf0556122456a8d7d01aa02447414375807a0dd243dc1971b35217e1128fa890b7017431e93b9207640e421e8e3290731d341b687390c2e25fc30d9336902b1d8c9fe86be871b00dc5068265102901463aa834507ae00dc132838900a20e3234ec755068a1bc430d861d0c2e2c0c72a80e9152a2c9c297852b0fa202c42428037141a1a72337c755068a1bc430d861d0c2e3954353866f164e007435845538296050c2a948158e3a0a4a15ac333056901460b880508fdb16bc39d91fb0c624982395c7550d4e2b7a384c3d7271a0aca372d3171d662f8235bc2770847092411f834507ae1d546cc838d071219240b784231419127e24f8a0f14622faa349c34507ae0acc141816b0d2609a409f85bb02620f4c73a41fb8eaa0d141e9926d0d0216b42ac81fb0e2e1a043aa86e501421adc4618d011e5907ee13486c10d8644542c68585152207ec382c17112751b96297852b00aa1a9c8e346b98d86160c88a45ad868a0e3487a85ac855749b40a1814b11a60d141e983d70b6237ac56a8265045e0aac9c6838e8d6300bc05080cd275e033c2c284a086e7234c1b980368d270b341a283d705660a0c211826511a6230a2acccfb208243842ac8386895312a4a0c4507806e141c38d468f8e3e4ef414946738dce19cc0cd871f0e5e43849ec467b802e1b9c91183d70c3a107417f93d90e6a186c30b874d0336111c9738a9519ee19fc1499137035919ce0cd85831ccd)) (q (ReplayFast.packedGroup 6 0x240d692e708f217fc9ec8a0d0e6a4e22087c0810d4e0f5c040869b011a27a40cc810f010a05962398d92821f0f5c040874d01ae039c23c93d906da18c410d408d8102186c3a6800910e616bc937814302960d9c2608cf7242d02165d98b6717d2339c7f1408187b6039c004808d10e602041a2861705060b341328085027e043c0b28114843708c432941659132242c46b92fd12290456461803706e63acc22c80c8821f0b341a28009112a18fc8624085850609dc93640818c2e0f5c046800910e6039c040810f028a0594118845f022a086c499825d1d46119c1148a7f13fe0214556421b85fe28e208ac3d7172a2f045de8a850c6619442338228821f04fc0a2813310e61834350836704960f5ca0f8a490cba3a5423385a3021e17245b386a317d1043e5d98bbb250a2e92040c08d07ae18340738115010208c430b816481031d341eb836d069209cc3558081011e49cc087829282cb05948df8bfa82cb24cc0b2832d14d10596499832d177a2ddc0428c94822b00241258c1f184a1ce4399873706920d2c24384971c660da2046c61704ae0234118823c811b086c12b80e711a60d1420c874f07ae002493683710d020ac430689ed13d23a8c23393af1ace0a240468bcb163502361058419111a2df404689ad02661d3c0a7811f0716106c446891f0aee045436180a309da059452f943514a90a266d381988437086c12bc8d30e9e039c004824b0d42269c111926d0c2e0dc412b826b913e197212bc3710e9e125c6808885029d08f670c89e884530f5c0048f6d1fca1b242ab852b0a661f448fb823d016a0a4c01a822901aa095c287423d8fa247dc02a8293167202d2111c24b134e30f431e93b9090e125c5c3836d0e6e28bc24b865c8437133c00440e787ae0e9c4d68395074e183410d40d785120a6c49f40c1843626b2037c3072719018624d81990b2e3f44030400987a6035c07383db01820024354826b026608f41eb82aa8013035c0738009262a030406b80e700120d14037826b05660ad411182b7868a1a0437242b580120d1498b875507ae092c2d6826927fe4e3491492788567035c073800907b60304135813307ae1a4c155c60508ed09ae0048345262e16dc936823f049603945818eb327bd039600492f524da09243aa834507ae108c463826902de4e3493c406f81ae039c004875501820d14444806f0286052c072885080df035c004806f0581039644480090b3e0aaa060c0d701ce039411e86a9018108f6004834507ae48e450d82b304d24872060c0d701ce00243aa80c104d608e41348681047a0ad41b8864d177e0f6c40a813301ca0f5c9a284f708ee183c2ec88dd09d508f606b80e700120f6c3aa80c104d61a4c11c837101ca1a9c67d826904790ad635080e484d7035c073800907b60d149368231047e092c124826b102a0d9446186310ca509ae06b80e700121adc936423980120dac2d640e581ae039c004931501ae039c004834501ca088e91c82690e11039607380e501820fb411186ab07ae035c00483db102a1d541c68133056e08c42d6826908ee0ad411c85810c1e03a211cc2b50b51088e06b80e700121adc07383d701ae00241ed8755018203941c6813304d61a4c1b88681068a16b42ac86b90e2e1a041b88559047218c437486c904d209546db81330eaa4e341c5811f02e221ac0a7801d05e22a5408a81e50446110c659426b81ae00241ed83ed07ae09ac11885ad1cde4de4112438d81ae039c004931501ae039c004926d0182039435b843c81cb030406b80e700121d5412585ad04d21c241ed869f07ae1a6c0724223871a1cfc33340c181ae039c439841d0d5221fc8fd86a1001216bc2e886a907b6088c11f86a70181107606b915d08ba035c073800907b60d1440a841d0e561aaa1c6cbc114d6416c64c4051801201449de838c883b16bc20e934485830d14936823f04960924160445d81ae039c004875507b60d144408ade888731bc62a8da1197110f611882b707db390c48342b79cc20d92135ce6f119a23a211ec23d27fa1b0a11ec5550e0d08e66a28dec844b09941348daa80df035c00483db110249b411f824900de127c4c040e787b6185c07386a701ce01b43528815044a035c1a2826b0d3604cc1eb860d0bf6066411e847724720b3413288c30c6208e2135c0e700da1a94135869b0bf6035c112926d04621a9c732819884d7039c03686a5102a1a6c30d80d707ae183493781491b6e082c11283450832187454a80e904d606642bf808d022909ae1128345263218c41eb860d24de039c352806d02661a6c2fd8239047b2ffc6d08bda84733dc46308a511756374462f422587ae039c352806d0d3617ec22186a70331039e06b901101ce18341eb874d01ae089411c88cf10f208c411e8345160649b4099847724720b340b58265006e10f422e423d81ce08e41eb8225118a09ac31a8ddb08ea185c751893284731a8435580e70c1a035c1eb824b04720d1493686170266205423b9239059a04fc1328b848473185c11e824b07ae1834073822501ae205411c8145027e29241f6865d0b72165c15b823902661d3422985cb0bce05dc22f877b10f50fb6125849d0cb908f61eb860d044a0adc30b823c856f28e45ed8bf917d236545eb423d81ae092c1b6873707ae039c1a4823d051e19746b1834b0e72) (q (ReplayFast.packedGroup 6 0xc400f8252892f121c24b86591599110e3aa84428977266401485d088d71bdc23544778c1603a212ec63d08ee0a1a05ecc47156a32dc5e78c6881071a6c8ae860d0d1a0974041831f02a213041e884bb0c0a02f225dca4d14d629bc538828314a102f626780030b7e02f410a82d5097a12ec70644cf92c602944e144c18d1a0974041815122ba0c7c30683d10c0a0e1c10a82d51136383425e84bb14d628ac5088a7114aa29b439f833d0b4a4c4225ec215193a326455692e9177112ee0cb899c870f0f44306863d169209941128c21093e1fac1c38b53069e3f1c117876505260e3c29185f30c5d12d62338231050d10663a78418896332f4964917b197112be31e8b58893f308401b8b53092e0a1a20cc34d0826106416944798c7a331a23bd03b1b55119624384971429118e53681371909117e641813714d51176551813713fd0e1e2038171070d0e36198838d15a61124178862d0e3d111e0cb8b1288870d449d2425f84be2f9a21ec70715e6142401a86491b55102e07482f118962bca15cc009057249bc662840b0299099606a84ff0af2033a056c34f04ca088496c80ac884f190c25d8503084d0ae615c8238884f1214232440b86a2047c2054083840600242868082884715a47c440c380ae030a20ece3519523194628441ba4fe195c7518845046a2aca205c26d1dc9100e02d8252851310842048ad70c3a1d9414480e8875313fc57943a7869e12ba12bc34d04ad0e5637a86c081bb477406e4393a0c628021c6c1fd27e50e2e24784ea86e34b9417b81e3164d0db6883910086d74c4c3294369888e1b04157803686cf078c213436581f6431a1b1c81322f90ad61a982b486971f54387434980e60f721a2c4750b910c8e3a788e285ff190c52542d7a1ce3a8a166c63104d50b0631986d30ccd0ae68fd860f198a49bc241814d0056047c488860b15b50ac627b805324f9088e9da82928107080c1cd8223280a0ac40418154856f04342cd42b58c961f8a159c5b11bd50ac60198b5e804f16cc01342ab8012462a0e1c03903850a9e2278be485370eac4c8428983fe1122141c6d3260d09ce2c8808b0f3109ae983911f0d924f4212eca010471081e9dc82870c7a1264103425784ca1f8a125c7251299092620983dc848b0d34509424397224a0445b84550a1508fe91387b0847b16bc3aa816b21c508e69378cc50b5e097c59e814c845305ac5954223840605ac0c5421b8eaa407493c4207891231020fdc40306fd07de0b493ca835b07e40ff810e834f141466380f7054e00dc2de8603025a52420b6d3b723c50596172842b03ed053e27686c924cd052e335893a821f4ee408740bd817a02ec00f81a6828b19d4661862e8287276427789c2827f1784275411584424832087c6fb0df203a2073c05705ad03962cb8faa81af4b6415c40c188161bf2046c29509da4712042cc15048502066518a6903d62fea030cbc3257100261e98008802f31ec23a8c608013002434a8017001209b4040828310fe00241a283d70ea20e541368ee502de0a0c34683db0ea62bd42d6875104da159420c86970d220e4c6b3860d00c102061eb8009002e0d141ca826d1dca05c414183db24da08fc12487531b12033444c88af11ae24d41038dee802f005c30b83db07ae00241b1808d018203940a4808104ba021434b80d681cb04fc0a280170012190c37984632676396c34285d9152503061eb808d07b602041b1926f0182232c04280d70d2e002206bcd5f133d03061d383db002e002432186f308c64cec72d84bb1d1203041a4834b0d0a438450680830ced0306004836d1c7e2832046c36307ae0302040c68d001300241d4915c80130f4c00440518b6e3a52004c0090102005c1ed8345011a014406b869b01ca08fc1248b030d620452072c0170eaa0d141ca800924da16b413282690dca043c58d8371029d035e04080170eaa0144046839507b6002434982230d6e07ea028c08d010249bc06b814b0286002443980170eaa09141ed9063068a0e542a984c1005a014206bd26f0296050c040801707ae0d1425e893d1262235c476873f07ce1d7a046c3d70102023406b82310496375c73740d781ce039404080170eaa02341ca80090b5a09a4087837101ae2c6c15b814f80ba2f2a06bc08101ce005c1ca80e50eaa16b4134810f07b602341a283d700121a8406b938d0c0a082c7e8827d1dee26b2087c709002d035e1b880d700ba09aa073c081011a085400b8345072a0f6c004926d047e092c1248b03022a22bc4948939229624d2072c00920c6360a046c081002e0f6c0048395011a1d5434985b5047208941348223068a0f5c06b801d00ba015429986ab09ba1c142bb40d786e216840a7408d802e1d541a2839524da039411f82491b321cd43228a05035605b4a1f93a281030f6c004808101ce02341a2841901ae187430d810f02ca19bc34d808082cb00241a284190c3a186c087874f2632052c1b584c1134e1934016869c821f1b9c9738b271831035e073808d068a1064004808124da1a6c11f82490c3a035c5818115005e191c35840d78dce4b9c5938730811b039c04083d70c2e035c087808d0d360592087c3d70e9a1b9c1bf893f0d4e19fc191836b0cf61a3a06bc08101ce1a6c04683d71136043c06b81658d4e232c04281650331035e1eb874d01ae) (ReplayFast.packedGroup 6 0x137481243878efe1e2c3be81e71e76044c79982e7021a34cc03281071b8e00e404981111dc603ac1c38bdd10663ce40e38e7d024e02ac28b93e11e7d02ae05582bf258a3cba1c3c113020e371c0888ee303ce3cec1b9877f0f16035406685410a7e3cf479f845b264e14442c382d9114a40b471585d90cd6489c55f43738efe1e2c7998f0d1082350c8a18e2b0a2e06cc79f83059ce63aea0f3c1131e660b9c0868d3300ca041c6e380390126044477180eb060a3cf42a08f43099652343be877f0f0a201c5ee88330f161fbc79c81c5038e3aec73e83291e1a450c16181e68653049c0868111019a0ca46e08755070a15645474329824e03342f185db0956112c55f430589ae114c7fe81131e660b9c0868d33020e371c01c809302223b8c2f08e7d060a14fc79f852304a205c42f886051d76165c8ca86871e9e38aa182c1c701d643ea168c9c703d6252a098c9190cfa237c89d813084f738b45914271942a0e3a05ec27b156a29ac05e8c8300122c7c22f8edf195a0c145ff8271178227b4168887116f60e7c34d8419196e08547b642d194d62ad405e8c8300122c7c22f8edf195a0ae675a84b51c4102f61828bff156a02f41888cb705a2002458f91f306b60d843948133049b338c32a40bd80122c7c55a830517fe29ac05e8cad23e63ba205ec0bd18d2002458f893109263f1c15c8231049a480446842b9817a31a461389ec817b002455a830517fe29ac28887f323e632b4350869b017909ee1b98271860a2ffc1388b7b07c20e22138ca6b04e232d413d8cb900122c7c19e82b918d20d74099845f0652329430485d119320df62d18aca8653002458f833d065232dc1ae845f071629aa194c2b918d229ac1c382bb060a2ffc49581bd0e160ca465281eb209e3d7c1f183e506fa18a215cca6b00122c7c19e8e250572320a1c6c3df0ed61b24314842b0e2509c61388009163e0cf453592510326065c64c8e2506ba320c09981b50b6249f4301940708ce13b428f8c6884e30c145ff8271071329ac1c4904f194909c614a83b7060a2ffc1c38009163e29ac1c48ca521a23d7c118830b04e10e2e1828bff03d60ae49848c68871309ec1c4438780122c7c1c38cad23e643421c3c27b1972183455a83870d3632da1c3c305194a2ffc3508fa7188d09ee1c3827a86530f54194830517fe2f041f383898c1a32e2194c32907aa0e241ed8b1e87132f0453586c921aa065c64c86090ec232e21b9c3d517810ca61ea832917821c7c2ab858f0b12311c6348009163e1a6c656847106e50e1e535830518662ffa1b9c33d18d20c145ff8a6b085e2e34290434f834a141a182c30507a22f0400490df163d0c160048b1f026649bc22f42d18d3632b215cc39313d90a26359872906b909ee0048b1e84bb0b541828fe116b108963a1873f1705088e510813716cd081e004884482e318049fe4153804233ba056c09723c1022604480ad1a36131c68e40ad8992132c78540899e0e345c2698f0881070a3c6ab866304fa34ca034c3d90d4202245a4808307364ee4004808916921d5434f802d004200d47e380ad1886054c03440e58eca19b2044c63d27720e6c1e8869b08420a241d3868d1b55020e1e893b9093e1a8434f802d07361a6c044808316a502261038fd101c9020e34f8b490c7a4ee43aa802d073600241e88035004616e41ec8e330cb625dc2ea8069863e001a016c069086e020c0168069080a10241cd83d1057202240b8863d0d421a341ec8b59070e4ae412e417187b201a42028407005a11dc044839b005a01a4203840508120f44102862f01aa1d548ae800914462374086822305a205c48c98d2f055505c60118605087a160c25c408987b200b41e88069080e101420585950bf100b6016808380120f441d183d901064ee4043c8d7086a4344460408384060f640348407080a10241cd83d10106021c3178af30a9203a40448595181612e46a74087886e01a2041c16b00d2101c10184050c5e10ec548406995a60e6c3aa827b005a0e240b881fd00d239e49cf85e704d2152c07440698c0a05c43068ffb02de09ec1cd817107a22b4c1ec82b9005a0e24222825b04d20e3c1a7860522ba1784041806906e6021c1c540698012054433c80bb09d60c7c0018e2b00d238ea041c3d107b21d54235839b04f600241ec802d071a457404186aa82e30e6c1ec827b005a0e341c4860d15a61124190822502e21534074422587360f4473c9399101e089213dc39b02d6080c13d818e805b0024016839b07b24ee400e82530056457415c886d029a10d471143898eaa0f641e883890e721cdc4bf438987361d545699279071205c413484768b9731a4636935b18dd172622e8a768b7b1a7c61d43b1876231422dbc69526a10dde3a08376876345741d889bc8b6b4ad462345b387423af22d6c7d714fd16a61aa83ce8b431cec110812d1505167e6238c550dae31322c8c11f22c22afa247c5850d3215fc24780570a6516062ec90248aff087c00482528acb08d42b24577846a47922b2c009159115662ed85e30441154e2ef85d90441143e28691c910a9143629b85132215142e34693508a071a7c0cc44ff807e01e486680f51dcd13de00f8d6e899f034c8ef44c59c9233742628e4685c7152438340e5883a0392034c2e306de0a2c71180691a31130678b8962897b)))) (q (q (ReplayFast.packedGroup 6 0x11545188bfd04561a0c16e89fa80a301bc01e838701563d04699807f1dc6188c0288e7d070a04a42f08dc11e7a01746d987fd0bd61704063c00902a9014603f8ee3070e001481387832205001603f8ee3038e00f41c380ab1e8203ac69a883f22fe0dbc0028ebb1b3e10a4028407f807a0e1c06a80d101a623d46e38ce50efa201c3d5807f1cfa45fc2e38eba80ff00f439b838701563d0406a8385025217848f58f3d040207fc0c193e509aa1094692844b1e7e0f1c30b821c80df00f439b87330e720e1c0558f4101aa034c0668f3900de371c03f8ee30212264c6998f3305ca031c0e681cf1d7639f42f08f3d19ca1df4403818327ca112c79f81710b4214441ba40c79a6600e4049838701d6443203fcf3903ca01fc699810b08923d0c03f8d3302163ccc21582e5039201bc6e3838701563d04311809319e2239c46c827310c901fe0e4806f1b8e024c01e838701563d04075806500723d0c3118051291a1df43c187ab10661f1c17783e914f2058475d8e7d079a48a2037c0ab1e82040408281031a663ccc771842b039201fc7a140518c463a1201ec38701563d040758f43023a34cc0378dc7020a040c7998ee30c46014479d810d007a031ca468f390f0610ac0e49072821b14ec29c85371e8a3cf479f85d90bbe149c99040c780de371c0288f3b00b23d0c08e8d3302063b8c0558f410c460414799838701d600f4a4694410f0e1c2c38688271e8a15bc8de851125a619a201ec0511e7601bc6e381031dc6047469980ab1e820334002803b007a38ac78680c71e7a1c0473e85e30bb61642063c06f1b8e040c771811d1a660e1c07585e11cfa071c8a040519e860474699806f1b8e040c77180ab1e82188c0828f33070e106427f87830f0e1f1c413884d0a1a3d1479f8051018e07d4214842b1e721da4445842480df079c79d806f019a0354069810d1dc6264c799811d1a663d0c1c380ab1e823394979877d0f0e0aec16182bf1026209c7868f2f22be493c7a286ad0d76340c79f41e780de033406a80d3021a3b8c4c98f33023a34cc1c383e325e5070e29b8f3e80df033406a80d3021a3b8c4c98f33023a34cc0498065070e02ac7a080eb0a22145428c8f3f1e761154a0581710d5a3aec0378f450a760b9c3868ce50efa20c441986e10dbe0734956406f8a2202ac7a085151e7e146479d845502e23aeca0586ad0bfa033406a80d3021a3b8c4c98f33023a34cc203931d1e5e1cec17082bf0ec601bc15087dd038501be1da83b71e7210e4037410d823a34cc01c8f43070e02ac7a08623291a1dfc3c187870f161f1c4138a791d76079c79d810d0a22145421e410d870e02ac7a080eb01a20b64054856f1c5614dc08641e7823a34cc7a18039070e52343c388270efe1e2c0558f410c46034428c8d550a1a0b640f3430f871638aa08ecf43070e02ac7a080eb01a204040848dc71dc6188c08e8f3b0a320c3c0db81b31c563aec1c580291e7e17c429b836310a90c3e0808dc701563d0408e8f3b0a323d0c0848ee30c460e1c0758d550f1e1e4c3e388270ade031c8d841f38bc239f208ec11d1e7a035422984db0b0104760808dc701260424771810b1e663d0c0558f4101d603342358f3b00a611f428885151e7e11542fe940b0cf205c42f88ebb036607140f9819f022e047446d85e31cf907ce29c806b0c461efc3de87b7104e1e6c3e08d2d061e07ca23ec0ab1e8214e40848ee31e860e1c5ea8821103e42dc405878b234210860808dc702123b8c16c8e2b01d603440548421036617c423bc0291d7511ae0848ee30202371c0558f410a322f5422fc821216e4fa21bacf331e1a0dd48778d42888b3aec21ec8a71e7d108607580d105b202a468481e6883304046998f3d070e03ac01f80790efa02ac7a0840b900e33d21f1c2bb05860afc7868f2f00be0f8a203c5110a32153c22a8f3a87c7196c2bf43759a660dd4786438f83663aea028c38701563d04075856f0a2240041c380ab1e8203ac2ba884d0e163d14338931d00a2302a1c3c0ab1e823d0c2698d3302163ccc2638f3d099a3cec0ad8f4505ce14ec0848ee30c4604046e380930e1a03ac06885e11cfa019c0e38573020e467c28a81e79c5604361c58f3e820f06dc84787e88157041c0868dc71a66478c0f38f45021a34cc05581131e850ca69628eba843f15fc797411389a2132c79d811182b63cf2055c77f0f161df440387dd021a34cc0838dc70072044477181131e6603ac10f80c5018e07240e281c71e723aec73e9229289e049c9f083b51e5e02ac79f892f0a2e3c3479d832906e7178479e421f8f061f1c3bf878b0efa1edc0868d3302223b8c0838dc702263ccc07580d306e638ac0db88411a9207bc4298f0d057610ac79792b9043e3ce41da88f922ae3aea1b9c77f0f16079c7a2810d1a66041c6e3803902223b8c0898f3301d603441b9838b014e450c42982bb070d0e2e0d98ebb0242156a1c4d2f31a860aec15f83879e1a22c479743739e7e4dcc79e84dd1e7e4dcc79e8f3f03ce3d140868d33020e371c0ad87170ce23cec605847d0c9e06620f3cf4301d6044c08681071b8e044477181e71e7634cc01c84d1291a0dcc3c187c70efe1e2c3c080651e66035406983871d7606cc0e28be310a602a405381ef1b5e3cfc7978511057610ac2a085fd25723ce479e83c708b6) (ReplayFast.packedGroup 6 0x14400280630a4a0e0a031c0eb00c60434699808f00dd04360758051097e371c67287850fde1dfc3c580750116150c0318005021a3c34094859d0a224bcc6a182bb19da3ccc3ca8de903ae078400493cb02a104a6385871d0e2e3ccc7a282e7213d043607580510116150c031800500b612fc00486a10d4e05542ce80310a22094c15d92f28117018c086886b1a663cfc02880eb097e137479e808b00aa018c086811f018d043679f81291e76014407584bf000a39f426e84e91e7a34cc01f810d27ca371c40688110706409c3c3851122fe52341dc8ebb02c23b8a03ec07d1a6504a602884e301d5022e0868dc680a3018c7a08f4301163cec02e80510c463b8c80b8e7d1e823d0c02886231dc6022c79d80eb097e07d479e84e71a66083c6d985f1204e45fc75d86011e7e0ee40868511025101460458f3b1e8203ac0318051040239f40dc853909b23cf2100c05d202d06e6028808b1e76017403181f51e7a06e40e58ebb242a0f4c6f141f581163cec26c80ea83733d0c7a080eb097e40a409f877d0372516c69941b981163cec27380ea80a303ac0dc8050827f201c3d584ab002a0572028cf411dc603f40458f3b00ba03ac25f8d3303ea371c09f8ce50072063c3c381e1104e0e2c79f853700a107d607e8005070605d628885271e7e14dc8e0403981fa00e4672877f0f061e2c3e380a9254229e4288844482c317c41e4413f80c6282c1c7894e811705d477181d7011606046d6408b80c603ac23381751dc604fc73e8f411a6643343be87ab1026022c0b0417588ce03ac03181751cfa04fe435813e82eb03ac0ba8d330373023c031806e82eb05640f2806300ea063c03740f1800a144428c83831b8d03ae099806322ba3d0c0048fd31fa20d74438833924723fc206ec0092885018e09985c100c63d047a180dd01d63cf40ba8e7d01e207d46998201136e063c52181e50bd620a43fe87ab0f0645fc67281b8840303ac79e820108a617340318f4103ea34cc07c8f4301ba05d473e80f1000a188c771855103ae4d44816821d1d7645fc813878319ca0b6c6e38f0d0136154c5c78208843b017404e8121141221a2100c1f51a66018c7a08f4301ba03ac79e81751cfa03c42e08f3b116e43343be87ab043a188c100421d9d9243320fac0631e823d0c06e80eb1e7a05d473e80f100ce40ac77180fd0c46071c47b821d1e7607d422d8027181a3cfa10ec0631e823d0c06e80eb1e7a05d473e80f120563b8c31188f7038e03f4033845303eb0a3c4278f331e8a213429d82e70ef103c60338005099a134c79d8d3305160a3c0ad902b1e1a3ccc7a28ee301fe14ec173870d0c46071c0788dc7247e1444293857301323cfa0bac37301d73d0c0318f41000a03ac0fa86231dc6075c0ba820881d703ac2d78f4300c63d0426384a701ba001473e85e70eaa1d341078d332056013c0488ee30292188c17e8af7186e2d2c1fa833b06ed083e6d98701204e0806771917f07923aea075cf4300c63d04263853901ba001444480eb1cfa186430a80e905be0bf4771902b1a6603e46669375039e3aec79c886908023752075c8b700ba22247a180631e8200140fa86231dc6075c0ba90890c2a083c07580e9080a09c20facf4300c63d0426380dd0b8226dc2f581770ffa36cc69940dd80c6256479e9063097e3d0c7a085c1000a0e0c6e380451e76120c2738d331b66044481387fd1e7e17ac3118ee303ae05c41048ebb02ea45fc73e404599ea011428c80dc83cf4334289844f26be1dfa031d1fb09c6018a094c3971b8d018e031800516863cf40358f4300ba3ddc26785970b322a4438585350a923cfc7a2871d1a423ccc6e382e7022234cc815810105163b8c73e8f0d038e03c2031c00500c63cf42a291fb091637cc7fe4063a3f63d0c29485231b8e3cfc031811d020305dc7fb40638a463cfc29e852900c6371c249848b025201ac7a18511000a39f40f381f5099604020facee31cfa071c0778141031e0a2c1478f0d1e66010c6a182c30f1a1e2485e87af17ba0b848bf8f3906523cba0f3c19927ca0ee440685f10a8e187c81381dd02c345fc75d41299e8647ec294848b0a46371c79f902b023b34cc088c4cb021b114429e936519c9042e0a8814d024a173a084d14f0fa1040e28a9004820302bc69940eb80ba115c22c934520650356079943d0151034669984d31e85033629d8a351e8902ae20587fa80ff14643e7406f80120542028c5150add00f60db830e800b00f40558f4100a23cec0378d33219a1df43c388070f56204c4138cf51e7a17847a18e7d000a45fc79c8ebb220a04b4715807f1dc6022e1e485f10c02215479f407f8c46143469b8f3e80df014479d803d070e02ac7a080eb01a2042c080810900de3ccc6e38ee31e7a17847a18e7d0c46071c0838e2b009e01fc3c687af105645fc2f58ebb0b82487c6f1407f81563d046aa921303660afc75d8f2f078a21a2037c0511e7604046e3804501563d0428c8cf51012202c3c5842080a302ac7a080510a7614e40888f4480a33d0c0378051007a1ccc39c838701563d04066810b0212014c7998ee30c4601fc2f3845309b60d5450a935120d2197c3ac87690dc63d1203fc1091dc604046e3810b1e66014c01e87330e720e1c0558f41019a0e1409485e1242e3cf404581771c5606dc020912d1e7e)) (q (ReplayFast.packedGroup 6 0x4715804119ca018c288900102e217c406e8eba822f3d043858f431e7a14e40008e2b0082131c06a85151e7e115408b8ee30a2203cc002854d0bfa428412d81d724de1ab416f8dcb1e1a45947978795020e01ee273807a822f14e40008e2b0082131c06a85151e7e14443118d2d10461f1c53c81711d75043625f800501e2240c38e837a820f34cc78692031e65040e000926f0002040c02c852708aa0622081d26f251501ee9458dc701e6040c22a8f3d0a720004715800500a6024424e85111e8601ec0bd8ee305b243945ea407b9e7a028400080051cfa24ec0c5854d04b60b7c0089375039e3aec79c891b140e01ec36041039e7a04062638f4281e312fc22a88a50002001407881011e820dec34381868203155c25f800101a249bc029849c81e312fc45284550002148c068926f00a6335206ec0011c5606d408d877d0efe1edc3c5819f000238ac0da8005039a3ce42a68a07125a0582066ce7d038e000471580ef000a1fa408387ad0c421e2c16c85110a2e3cec2729254818f1fa473e406f800238ac0d8811b1e8601bc8cd8d3300ea3cea03ec0011c56046c0e287bb033e17c40028a9100fa3d147a182511e760004715811b00a2466c3d088070bc23cf42a0934680fb0bec1838f33007e3ce203ac45500a6139449b406f800238ac0e291b11e82014407a85711e7617841288f3d0be2132c69d4051838a0004715811b1cfa014469980f517b215c43dd8f3b033e01562f8825080a30794000818b1cfa38ac08d8ff71e76466c027d1b30f4100fe07d9126807b144428a849d00b2371a019c0011c5607840eb81dd1cfa3b8c75d81b103e100a686691070a1900060008e7d007a0dca000c0011e7600a40908ebb009e00cc699803f236a01f2019c029000204942e7806f00aa023c01e8f3d000a014400081230066007c015803104024d446e38d810c0a0e0c81a852a80ab00a40928123006600f479e854509be4092027c125024600cc01e8f3d00023cec7a184bf099a07d2014c0011e763d0c01484d1009d00a60ac800100523aec0638055009f013c69940559dc6000479d80510c42001403a808b031e1e0c3e38a791b8e015466d906a818f00a475d8f4300a218848bf87b5204e20bc3c185eb0b82031c699818100dd031e0028ce51b8e41ac1ed9446809f013c8fd80c68053056400081dd1a6e343c43480291e7e173c2f880cd01ba063c02780c681bb000479d80510c4218b40c08f410a1e34ca066c3d302a1022e01f948c807b00f400091fa807b001401e8dc700e641aa01ec0510c4203347a0803d1cfa1814307862d00523b8c0458eba807b037400080a3007a14c206ec0f11e7e14f406e40f1800a0e0c6e380cd1e820144310803d1cfa18b47718305011721d453c403d819a3d047a180011e7601444358d330c5a07849f08ee3007a022a06ecf4300023cec26180510c42473c08b880c819b3d0c0008f3b09860144310853901e203cc22f856e80033d0c0008f3d019a3d046608dc701ba3cfc08e810300023cf406e8f3f0a7a03347a08cc11b8e014431084e5020240ac73e8ee301de04340d986050c1e11da081c0011e7a03347a08cc11b8e3d0c0288621097e132c699810120560a2c1478e7d1dc63c3479981c700860b0c0b28dc91e7206cc75d81db0782055a06ec0cd1e82000479e8f43000a037469984cb000a03347a080dd1a6611542918cc11b8e33943c187fd0206170427193ba82073d0c02886210bd5037622a852304a213949dd8f510d360dea066c0011e7a3d0c0028539098e03340818821103a1e0406e8f3f02ba371c6728d3310d601bc0c08e7d1dc6071c09f415d8a4e0e0a081c0011e7a3d0c26380510c42040c699820f1b8e4aa467241178ffa17ba081c0011e7a03340818f4300de06047718bd50a22023c9dd41038012285a06ecf43098e058a066cf3d1e86131c29c80510c4200140668455004e3cfc91f8dc701e6040a066c5c11e7a3d0c263853900a218842f588291056201c41093e51e7e18142a693fd267214446e380f30add00060668d3309b60174002809102ee39f408b80dd00a205746e3902b1dc600040a486050c1e0d2401483b51d7606cc6a640cd82ba371c08b845300ba03347a08ffd0ea203742e681750a22351c0b682bb055633b4811809f045600da0bac4d71ffa151402e8005113a1a1c2cd40cd82ba371c08b8051019a144428a8f3f0c0a4002066cf4309a633943c388270f061f1c3bf878b01da0144310856f0a7614dc7a28f3f1a6e02841c48ebb1e6629e40668ee282bb3d0c6608f4102ba34cc07c84d306da083a0aeccc100a2136c133411788a601740288621000a00c40158117023e048473e8ebb039608246e3838319823d040ba815d0f6a209c1078d3301222b9c28584a0841f33047a0800507063d0c028862101f2134c0dc4175897e136c69980f902e9082608f8e7d02423aec2298201097e136c36c8d328403047c73e81211d76072c0928123022e3d0c028862102ba1ebc81387c50f0629e4771902b1a66339426981f59e82151481241c38d1a459a0dcc5110a4e070c2b741619e5e214c799415589ae15142cd8ffd0d0e2272068c0d11e8104360e381f1027e1f02075cf4505ce3cca045cebb00a218842688d4119ca3d043c187c714f218b4771406399ca03b48f740518116) (q (ReplayFast.packedGroup 6 0x4715803b03c60014022854712863cbca46877f0f1633046e381b7014e214c67682851e6501167a180111e7e000471580051e82004c07e86231b8e026c4788f45008a34cc01d802909a65234a208f3b0efa1e1c38680590fba209c79981b901724b1c07382bb1e5e3c3410b9368808b0a3c0f280131b8e3d0407e8f430c46013c0228f3d00d60134002809b11e23d140088f3f01323ccc0b18318808b001404d88f11e8a078c0088f3f0aa20114074894305be0be47978f33109a1c3441282a7105a3cec36f845309b6472a027cf43000212fc2639341024a3cf2022c011000a21dc0f189430779004e0008e2b036e004a00fc0730fa100460008e2b003e3aec08d80111b8e3d0c002804f0a2214942938f411e7601540228d33219a03e43bf87a30f9606c47668ee31e7a075c028914e808b013c0088dc70a4e3cec2928f410a223d0c0008e2b00ae011479e4057809e00446e38055000238ac7a185271e76170c2928f41099a175c00f8ebb08b6015c2708a3e80af3cec7a18f41099a144404a80011c5600140d88ee303ae453c0bd8e7d00ce072c270828f109e3ccc1fe8f4480ab00040088dc7009e149c2eb8f3b000a38ac00f8ebb023614442928f41016a00047158f430b860124266804d00ae34cc78690cd0efe1f2c83f8ecd0902333c79e823512be01462f0818c809f00446e3800501760004715804f1e7601242a6801f1d76046c04a80111b8e3d0c00282bb00a2008c02680570a1242846998f0d0be21ab403284d11a763b8c12d82df054a3cbc10b829f0fc21e043b990cd089a3d040318f3c80a300446e38005016d013e00881031b8d01160558ecc803f00446e380050c02077469b81ab003e0f5405a40119e860004715804100223b8c07781b70026150c0228ebb0c02094479d85c327c239f408c8d1f1c12188428886ff0e9a037a022c0111dc6000471581b700263d0c08d81c500a2078402287a5233601bc79d87c304a21ee403840458f8a01f2008cf430142000471580451a6603b40278f3d099633940088ebb036a15c406e801300aa3cea008c0451a663d0c0278f3d099633943c187fd000238ac300801104a23cec03ac5c30bd900460228d331e86013c79e84cb01da00447a0404f808a075c0028d331e860284000804f1d7618047f481a903564f84096818d07a204c2027c45b01da000471581b50ae204740788f3a808b3d0c0008e2b000a011422d80751e76170c05784df1ff201dc03d8e7d00fe3aec0278d7280ff40d432180a103a228ec03f8395055a4e2a057c04500ea152c05180011c56001400981b51d76074446f80af264e489430082592042187c45e889a815f34dc03fc8a5014200c400f812d1b02489203ac00109b6014c09f40459e86000479e80451e7601d47a084c700fd011679e8f43018a000471581e50b86130c02280af00fe4d1c80785410e2e3d12068cf43000238ac002817b0122014c79d92772861031625f84e900fd02be2e1880d0ffa18a42f5407f9e7a00047158f41002603cc0da8ebb00234f8473e8539000a180412d889b05be00440e783c11e7101ee0e9817b1e8600047158005114a024495b85dd00a63c34004868d0ba63cec2e1896d139208d418a895e80ef00047158f43000a01dc2918f3b0b8617c40008e2b0bc2180473e8ebb03962d0203bc54b200218142cc4063800a1374292854b0b3201cc0a24039851e3cca00ac015097e3c341618f330026000471580410e3a0a3c2cb8d330a2203b481740159e1a0b0c79980a319da004c00284e30e3a0bd415d837b066e002447d926707a24df2009c0391e660054699807f0026017c32d80d11a720aec15f821e80730a1400940158516004e00a8f0d000238ac01c811b1d76027408c8e7d00fe3d040798041000a0a3c0578f3302f60b0c8a18f431dc61e443118dc900261fbc0628f39062e23c40904015802a1f646994015820e34cc0008e2b0072046473e811b1d76076400a807f1e8203cc02080a3000a33b43ca80770efa1dfc403878b25423cfc086854b03063cf201cc07f00723d040008e2b0082028c0028f4301aa115408b807b1a66018c6728d390a221dfc15d907f027604e42e0835902ae041c67682f5066e0564251802107a243820acc69f0d4210745d089be82af196c89c407b80fe0354000805300f6136c09fc8a5025749bc0e1407b80fe03540008e2b008201ec288812b02761e843db8455000238ac0b8867921423aec2f88cc9266a3b8c0e681d51e7104ae06a807f08aa01ec28880530b82139c24e407b9e8201fc06a80f3000238ac02080a90f1a1e9409d85c100f5045e26380f11e7903567a1807f1e8203cc0008e2b00823cfc28a80a90f1a1e4c3d28827027603546998117098e17a479e901b051e056c79981218e1a3d1208bc07f000238ac0208f411e863cfc28a80d51a66014c2e080a3225a3cf422984db236d0356269806280ff3d0479d807f099a3d0a03fcf411e7600047158f431aaa1e343d280f30b86466c00a807e80733d0407980011c5601047a180391e7613342e18d5500fe1e3400a812a80731c2c7a080011c56010408b845300723cfc28a853701aa12fc34893508073045c0788f431e82000400281211dc6188c01c8d3300a6136c04881258bc2062a090c11701e2114c08e8d3309b61a44452411d8142) (ReplayFast.packedGroup 6 0x3b8c00780111e7e3cf40008e2b203234cc7a181110996371c9f28cc1101a3cec3fe80748027002c77180111e7e0004715803b01f200a403c8f3b0f0e209c2b785110a2a2de46e3400f9e7a004479f84510a7a39f40078033096600543d6880b09ea18e43568d090be21ecc3fb865f27ca002c771800503ae004c3038f2f007e00e479c80411d760f4444d404188521b241fb87430ccd00e62aa876926a9004e79e80111e7e114429e8e7d001e00cc25980150f5a202c27a86391a121ecc3fb93e500260004715811900d602647a283bd0db6198436b828b1e1a011c3b88219007244cc75d403f80160104771403980d6004479f8099000238ac08c8451008e1dc4109800b1dc6075c29e880b09ea1ab468485f100723ce40e7803f008334540808f40807f10a41fc83b5035500e61e5936a802b004479f8f3d1cfa003c228853d00260004715811900d6002c77180991d0e45fc882836f1d763ce41458f0d008e005427a88170ee6085c797843911fd0056002809d11e2004435680148067000471580111e7e114429e800510122034405902709ea3a1c8bf91050d5a0dbc75d8f39013a23c400ac3bd0636436c1e5876701ad004e73e8f3d00223cfc0008e2b1a6600ec00a801327c900566998f3d09963d0a006c0011c5604640058ee300223cfc04c80050066403c294800d1b8e03b43ba9375039e3aec79c84391ba9003e0008e2b1cfa004479f8f3d0a7a14440078f3b0a2e371c4378d330a5a01248e78013901a20448138787017e15aa007c00f1e82144479e800b1dc600140098dc7002a34cc27280338c5a495200ac0111e7e04447a1401380de003e28880111e7e002c77185150a26371c5bc8f3a801b1c7438b80ea801707940088f3f000238ac005853d0a7e3cf47a2800f001a34cc01d948d0efa1eac2f080c6801b07940088f3f001614f479e85371e82000426f800d1e7617840008e2b1e86170c0f280111e7e39f40c581192682018c6e3400f9e86000400284bf022634cc42785e10046062c048400d824a3fda005cf4303ca002c7a2800f022634cc0068f410026013c6e3400d80163d147a1800f022634cc02a800d1e7207240f280111e7e02640008005002a3cec7fb818b03c217843038f3d1e5e0bbc035879d0fde0a2c1478f0d15f23cca00ac00b1e8a3d0c00781131a66004479f84c31e7a015c6e385e10199003e0058f45001a3ce40e48f4300223cfc04c80011c56001400a8d33007603d4a4680510efe1e0c17282ef0f161f1c7998607001e00cc0ee8dc70c463aec1678f41036215c48b48f3a802b003479c8055007e00541728038807f01ac79e806703e500560058f450aaa003479c81c900223cfc04c80011c5600143cb879d10661e2c3f787c1001e371c04d804d002a06c405a8ebb0576077407482fb21523cca00ac1c900223cfc04c88330f8200fc01c400f8392000471581b70026352401f81ef05763ccc214800e8017003479c81c903ca004479f8099000238ac36482f300163cec0228dc7008203bc0db8013002a01446998ff70316178479e806b08a2224c92180830f8200fc799405180ca014200ac0011c5601146e380ef001a3ce417981c91e86004479f8099002a34cc03284cb21763cf45ec81f2802b12fc0228dc7000238ac0db80ef00163cec0068f3905e61b240e481e500223cfc04c800500a602440c585e11e7a01ac3cb919f0f16188414580151a9101160058f3b1e86079402280711a66013c037407180b2001426984cb1e823cf42948154808b003479c82f30392004479f8099000238ac0228d3300ca00ec07a8051a0da5232022c00b1e76003479c82f31e86079400080451e7a01ac028806f99823d02028c0111e7e026400280fd0c461e7c41381b9247d011626d85e11ad1002e0068f3905e607247a180111e7e02640008e2b08ce170c0228d3300a2019c005806b1cfa3cf40318dc700ae01bc2898f410bae137c479406f80223cfc22780011c56012423d87fb1002204c3d384f3027617c40d88e591d75018e28b8e0880a3004479f80991e86003479c81c905e6011469980011c5601442618f3d00ae371c077851723da1e5a02bc4bf03ca00049a085e1216901460088f3f01323d0c0068f3903920bcc0228d3300a2015607d803880a3004479f809903920bcc0228d33089e000471585c3009242ec3ff847b0a22145c4378dc6808b019426880f520da022a006cf4303ca004479f80011c5600140f180450a8e250c79780511e7601242e1844f001a34cc0c8806509a203d4045877d0efe1e0440987cb08f6145c6e3809b11e23d140568d3d038a071c2f88ebb1cfa06bc093840f23d500360008e2b1e86014479d85c300223cfc002800d1e8a21dc4788dc7013a145c704811b1d7500360008e2b00a23cec02481e3000a01142a389431e5e07940088f3f05da0034477809d01363aec42c8dc71086145c482400d80223cfc79786af1e7600047158f3305163c3410b890f1aea1f946e3881b001a14444374051808a014469984e503c600142a389431e5e0044145828f1e1a3ccc02a8f450e2e0c1c3b4859323a646f202ac0fb042e004479f80011c56001435792111aea1c2c8a98dc680a3078c00280450a8e250c7978f4300223cfc04c80011c5603d402884cb02263cf47a285e105da4c9473e405181ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2672056c009076502ae08585d6814f01cc04d869512c23a8c053846723f6257a053c4731d461a544b0409b814e026c1d840a7937e1a7c05583d912ba0f5c00780a700e102ae4d0872d0a06270434a8ce11375029e11a832d0da9026e35289be8123051c0a082b3142a09d2045d2e70731020e2d7842680ff192c12b407da856093a03dc39f074d01e6321834680ef01c434f869b18aa1a3405e85b51df501d66198bd680e326e49808c3e80df3dc423882cc80cf01cc03393011631019e0388ae500de2c5c0338a7480e32c641d6915d163101be3528b1880d73f7c0978f6c80cf28f442440658b5e109c17f40639a4e069a02bc23506220b2c1b081b710910136a108e0725b500ee4e8846913b1007e1818bba803300ec2be862e8027013453f40118012003e008897b001e0062008c97b0e8e25ec0098695262a25944ba897912fa41346708968801f25ec007801f12f625a402b831112b60f544b3860d12fa486c00840578e2a155c6ce8432803f25ec4b88969003e259c1ea895b06221c543548fcc803f25ec4b8801f12ca25a41f08056801f003c00880190cbe18344b8912912da0f44186401f803e25a43a787591282413c1c685690d5216f202bd04f128101562af852080a729dc55185c91d6901461e88bc4809f050c4f9404780122bf2022c8450dae2c9201ec223159100e68fe8ffd04c1003631f865c800b00e41e983d5000a141402880cb0afe123c0068f2100a5001630b83d500720f4c34d83d10d4a1a9c348800506a6011c67c940117ed00161ea803907a61a6c006803d12360a1435286a70d22118427e8115008a0012023c3d507a600e43998353159e33e4a0085330aae011a01ec3d50d36013c01c83d3001a1a44353828504ee014c2d88f21159e2cd4301857f078200f438b8309164d00f601e87630e61014e0298f010a55014e2c28f010083030c29840398d36010401c80518a0a12a43e4832b0d860d3c0d186eb05e22c9c493404f803a2224358403987a200e201ec52f009e033a01cc69100720f5401e852f0a56016430b80b5009f04149c2404d8aca2dda01ec0390082185c01e4049804e2ba201ec5890e2e1c742ab86a50d4e1a4401e8047817a2d7402486251dfe3df201ec589284a0f4c2d88b350c062c9c0d283c10612098c01f8ae8807301041e980a109fa14043008005007a00841a98f350b5200e41ef81e3152a1a9c38f86a50aae16242c68523164e103c20a80bd044a47ec3af8f7d0c4a32aa002c0a10e661cf41e783df03c61d9c54a869100721c7c352858d081e3a5c05e875f000a29c45c18e31191100f63488eb307a6118428084fd014213b41e8873b069a0d543538cf70d4a02f43028617008e2d740248ec31efa00f4313404994da32146018e0f1c79011e57382e9092a0ac410583b30266011c761884510e22dfa023cc55007a218a020c0410a0a140423083c30d22011c39d92d90c99011e02084fd008e1a9435386910c2e011639e84fd0a0a0a54837871f0aae162474b80450b3e39045ae85e90c49011e04f8619152901163ad8cbd21e232ca020c3c5228900fe573825e807b301c65581eb14e100ee10281fd01821844074403384621fca011ce7b016a3a3c064401f802625e200cc6a512f10056209834d0cc9004e352897a80231a544ba400f8d5225aa006c0350046094a005c00b00e62a7a005c009160a31ec00580131759002e00583d117bd002e63d800b16c200245828ed70019002e2148011175a31ec0078c7906220024582842d07be16cc63b800b0019004663d80110027434411a800c80230024582400f8d4a31ea006c69f18e9002e5ef90f3046a2a7c63d800b001a0f545d6400d96c20e8490d901118f9002e8798237046a0cec3a1887100162eb41f091a7085a10bc1bc83130362347a005c3d5153d001642292dd16490006005800f0002136479d4001800238ac7a185c3000a34cc0088f3f001e002c01d84bf03ce13747a0400b800a34cc0058f3b001a13447a1400d80163cec002800f000238ac7a192770b8626cc0c685e50eae308a005c00d1e8200146998f4309a6002c007845300223cfc00085e10bb206344d885d10079002e00680110a5e01640058ee300e64cb2006c00f03e6003c0088f3f02b63d1429f80051a66002c771862d00190016007801509b6002c771800500a602440bd8e7d000238ac08c80111e7e004c7a085370132056c145828f1e8a3c3479982e701fe1c343ba9211039e3cbc79c8551140d005600784e1000238ac79d80111e7e004c7a085131e86170c26680150a56302200ac00124ed004e00784df0002004c7fe80530255004e7a1800f09be002c77180011c563cec2e180131cfa05ec80c93410bae18146e3894b1cb206d475d40139e863cec00784df05163c34009801f1b8d004e0008e2b0232019c0088f3f089e01240058ee3013200540098018802b004479f844f0a2e000471585c30092005423f811900163b8c119813d00261ea200ac00b1dc6200c009c7ef0252403a007c00f1e7a002c77180111e7e000471580151e82004c80c8d33120600ec07c84f8802700547a0800b1dc6003c0e98f3d00223cfc0028621002605ec0848dc701e614548dc84bf01a1004e00a8f4100223cfc79e853d1a66240c009401580163b8c3168014805349bc18f40158016) (ReplayFast.packedGroup 6 0x2a6411a8a4d1dbe0d84611813306b61ca412640a387aa0eec0048afd0d3601c411a82a8807700ec051864f021606640868111225223944ef41118d4a23944f8410d8c9e27140cc410b80122114354846300760dac11a83d9156d028e01d935d190900ee01d80a30216002401d806d190a294c00581eb02a2254c10583f082170024422803b16c6028c4a9887081474c04642403b801221140858ca7180629b423181eb007638c45bf403b801221143a6942d21be1fe4217846708ea2f140e0819307be31ac05183d51e1e14c43b584610075042e00488450c9e1aa40cc8473016a50b4531410980120d22083d0d11789041665891e90659040e1938a1081ff4d74014930103fe03fc00480c307b22304494843521e504065de823515b103fe9dc80ff035a07fc20640ff8d3e00a207ec24104c60a4a07dc291051e112207bc5550ed501ae14383110e1601ac7b687150d92499c34680bd0da61a8462a841d0c1219e2035c06b01ee03e67b686d3013101ae188863d01f214449358f6d0e2a1b242b4853b24ce4f6c663806b09da0a541638043009a183448e8c91255e212492282f3120903e618887150c1a3f7207bc0f7179e31ba07bc28708ce0c4431e926b19123db4364926727b6331c2768295194249141638e4b036a29c2069c5e918e103160c987f880db2fa498089a2801b1224006405f8442017c20185d2809b0134306800b17d229540f5806d190a10bc0268be90c1a002c52a874d07be0bdc7bc8c8680db01345f4860d001607ac7bc842f190e0f7c21992230dda1b2405e917b057a03e2026c60d0e9a0aec485804d0dba034c19a80c503f60dc403640c5990a0f445d9800916124e0c30b8e68809b321c06283d1190a1d340048b0917660cf402684ad01323202062c009190e2c241e88bb3018a08d4640800916120cf431e86a10546308c36480f681f31a6c1968c8081ef44d4005409381261e5a07ac0930ee503ce2cb849b083a0fb47d040f191e24372077cc0b05aa0b8c2a4837b0fe103b675780bc81d732cc4478bbc81cf1d6400840df8d3e2c3206ec69f13a9036e027883d13ad02d62f48c4e802302d41f78011016a0024980824b014211cc75a4011a602004206cc695161d02d68ae83a1014212fc02786950169035e306804e815720f402740a180e6013c05080ab01b21a8455680d7192903660508c2e81af08d419680c98d2e02f2055c0a100122c4a050c6a90a05013e650869f192e1a540278c9b05ae31ca027cca10d52013c0048b14809f30c4239942d14c100ee18086bb1c1500a601d89ad009e00a400490df001d026e19e8eb100df158c1438467106e053c387404f87a22672014c009026600a201dc073009e27d401d89f30d36258c004800f1db227a2027c009001e013c4f4807312c6015c4ab404f8012026c027806f01420f5404d406f826601f418f404f807627cc06d804f00dd026e4b1803b13e61a3485780bc80df369404c403b80de02f400480ab133a00ec4f4832d07aa130201dc03b138603244fa80ab133a0f543508963179e026a037c0ed007603244fa89c30d2e01bc04d40c98d2202f4055899d07aa00ec34d89630012003c4e189e9098215dc1b0846708ea04cc93b89d08157002400780df0076270c31e80ab04620a1c233869b13ea09ac073403b80e600ea055c009019100ee06e80ab0012003c06c80dd0156035c4fc80db0012003c31e80eb21a208c41438e3708ce00ec3068fd081d718f4004800f086249aa06fd0d100e6130206ec009001e255c07589f501ba037c4f440dd81d627d406e89d10c7a0f549358963046201aa076c68d13d103ae06e89d10012003c1ea89630d3645ac4f440dd92ae002400780eb13d23b7c06e40eb8012003c09b82b881cf1a844df40db81b6185c4fc40df80ae037206dc0d7133a0f5406d89f512c6181421481731091036e34d80d7133a036c06ec3d512c5036e4f48009001e08d41b08009001e08d43b6831e81af0024007807301ae27d434d80d98982434206bca2712c5026634680bc812f190c07b4095960228440528a768127002404b80d701b202540498819037d025e04b807301b622a4352809881b7025c0398857012e01cc04c83a3114220f434a88b319c206f204bc0dd0132024c04b925b094a036a06ec0090132496c06e40d981b2221c039888301321a9492d889081af036404a8093110e22d492c88e08133026444b8095012606fc099928101ad026644b80950126244c0df8133013249bc4844099812a026492240d79212496406b40dd8d4a22e206dc6a50d3e249206cd35d01ae0f4467988d481af002445f40a1801e437c055409f813e028406c80db23a903565288bdb03d63182068c4531e9d03362238ad88197031c0a640c9a1a2003a063c0c702de1d5406440c7818e16ec0b783510eaa00240a893f1204608e2064c4d927e1031e1cf816f08861d549f8855127d5031658490d11765030e20686fb111900ae0158a0e80472b8401380850926051c45b8022817f002459140b98b5e1f9a05bc2d11345017e02f82aa816b404493785af23f6169c48b402b806200ac57384f6816707e40fb40af85c2085c95140ab933a1aa4057405b89260214059805b015502be057899b0d3e2672057c009001e026c05782351146195c099846708e6175c4cb40af814e)) (q (ReplayFast.packedGroup 6 0x3d641ea8ab081cf039c1f58b77069a0f7c50989e881cf328c8278a6881bf389464040dd977a32cc06e8605194503765998a6881a729a46408ab11962034c1e88bbd01b74bf406cc6170021034e7bc8bfa819332cc069804701921d0474e84b716ed03263ad86a719621b4c06440d3897e034c5bb85af10e617448ba8b1c81af0f445fd40d38b5e0d3411e8d230eaa05ac7a983bf2566190c50140ab80122c72051c60d1945024e304801080d701ac1b0407594d2020482d8bbc80d721c4009406387aa2cb2030c6cd1089013e1ef824480671e2c04940158d921b4c07640118022018c00a8b7300c24d4c06b401580c6018403a8a5f002a013c0518c331772327c62f80ab192a034c64e83d5155a0c44019806a81a7018c030807514be00540278c331772327c36683d51eda2ab2058c561008d02ae031806114be00540278c9f00ae0442051c063122a028c055807b15cd02ae03a804f00c6327c52f801500c230cc5dc80ab192a015c06940ab80c6297c00a8c711c4208c4a16846701461a84114865c80eb035c0084063814602ac03080a30746013c0318b71143e005434f8b6d0d2a015c5b78a7d24360f54597406380c24d4c05580a2802b00240518b1307460052027c0090d4a2c4c34d80a30d4a325448a8a5f009e01ec4e98c71026e3ad42398062809f1a940308075009e4d4c5b940758c1a0042030c06117ea1a5403a40a38052037403089a50146261c085802881474c5401440a188e6011a03ac06117e200443528bf326b6035a00acac301be01840048ae307d61a9406c8b10802300543528010802b004434d8c95022200545dc8075001245ac589407580122c4c52f8c7107aa3b7c556401580122c4c8688015192a08d408840158d36004600a801100ea327c5db806117e629740f5934901b501d60308015001201d45c58a3315c60cf408990de80eb004400a8075145202841f38a5f0d2a38a452d40a1802a004403a8a5f009e005400880e700eb07ac03a80778162028a03ac1eb00ea4d245dc4075814215a40f5834b0e29004600a806117da007c03a8c8b1922323c008921b191901d634f8c90802b01d403b838100ea01dc00a806117da042e9a9801081b338a406c40df8022037a03ac075002a01dc0308009022a042c571411580c20cec085887102273894099926f00d9042e0f5904f07d6028405880da802b01d400a8061167e2dac0858b70822301cc556407780ea327c030807717e9042e7bc83d514f9034e1ea8aac80ef32440f583d510922ab203aca5f002a287c0308a3326a6004403a401580c2005402780d300ee297c519810b07aa27f42d98f6f14b504361a6883a82170f7c03b80611466034c1ea92af13f901de069801500c201dc08583d51515042e069810b002a01dc1ea8aa4821700540698077021a0f54556864f021504360f5804f07aa2ab45538749085e0f7c1d085b319ae2aa412a873f058101de0278061001201dc0338f7915c501de030810d21ee01dc7bc8f6f1f1a322a086cbf51ef23242069c00916220f545558f8f21ee324a051c6a9008d00563ac801501b6327a00ac0a3002a3242051c0d30145042e34f8aa681cf039c03a40d38eb202842b4841307aa034c0f58a5f13fa412418886c90e25034e3ac80a1016315a431440a380c22fd407380778d3e2fba030d35d07b20f440308c9f177201dc34d8c9480ef2ab4004885d1625018655680091626018403b8c9500d2327434680bd095a0f445dc4077846a0cb486880bd07fe2ee2030c3d926ba018464a8009162643dc55640618d420f449ae80a318be011c030849316e61a3405e8077177202c402780d30c1a3242069c0d320c101869ae868d017a01dc5b9806119220f445dc860d009e02c63698ec680c301dc9ae83d90ad2108c02783d10e1e1b243658c9d050e01849ed40a3a6ba0f645568a5f00ee02940518c9101621d64050925309da1a3498380bd0d921b2c9338c9c8163013c350804705060262051d35d14be01dc1ec8aad005202146388c590d42011a042c9cd23f6155c4024077810a01dc9ae8c9507b24d747ab4085a6ba1a6c64f407780124d7458940758d3e296200ac0e7070100163a7832308260efca0d9333146e1bbc37686f1069a001459382791cae02c4295848528360d343ef8f53002a08b401b4071847e000a031c6a7008f0024023935d00ea01dc5e98077148e028c042807700c601c487b8a9707aa30cc5cf40a3808e01dc34f869503323122042c07700ea2bea03ec5971f5901de039806300e201dc03e8085279a2a6a042c0470d4a4d6c1d8407d80fa002403b8aff14e6011c3528f6f076101f603e935d008d01f6544806300e200249e68adc80ef140c02340758d2a011a031c69f008f011c526807700c63154085807480c7018c3068c3480c706640428c4d0c7a01dc1da810b17ae028c1d888fd1ef22a6403e809b182e38bc031407d8146042c1d88bd71ef22a640f58085189a066403b8c2f0d6a416c611813300fa0432042c10b17ae028c1d88085186a3de41dd408580ee0cf47128c230d5a06641ae8133010a305c30485d106fa30ba03bcba50b56042c5eb80a30762015c7bc8c350c1a01da085c3d715fa29340888c23026e437c085411187ae2bf41e887d31749043604d8c1682170f445d240a380122bf434d80710146) (q (ReplayFast.packedGroup 6 0x8615d80550a0a190c04b8d11004200c411589228037019c019801b164a2c8c831804715b22304211888f017a2b2466280648037418c02382bb18422c8c2b488c10e2a0c2c014926f171e47ec061874d0b5e0eac2ae801b044e0652019cb2315b2001406686c90d96001c05e874b006633443b58ac907be0d0c96d4033819a2c8c00286d10d9e0aec9658ad900ce144445d8aed06220b141638043255e3de442483e503da00ca066c2bb25960014591806721e2013c066917b017a1a2c02380d79fa64182066d063226a011a044d2cb000a022406640d5a1e245ec04c804e81130014965868d0111034e346804e819b1ab4003917b017903265128a0081671a84027408588ce4a14023407d8ea216bc321807312fd01864ff81eb151900ee6448b6707e62eca012c6a50d361a443538047017a013c03080b30ed2183403e8025082a105c1ef8073010a368401d8b270e3e2a541998b2880c301f4039800900c102d6238804681671a4434d837f24461b2438b86a5017a02cc16b804e8167001403980090d22013c20d907b08ce13b4353852b07d90226878804e810b01f41e8802480fb01cc0598719010a0f4434d86a500fa0e74014408581661c5c353804700e61d3c306800907ba104c1a686a5010a0a4413f839f0722082c0b985e1011102163a780850826185c08640b380e600249998cd10491022e0a8820b12a225cc70f408580e60024191863707b901f6004808680c3013c45788c11dae2322012c6a5004a0184002808b02110186039800900c229dc56c8ac90686185c0048ad914220334753406180c21a4405e863921ce1a6c328804e80c301f434d804f10ba018203ec0730d36013c551860d0d4e011c9488d8b13fd01ee19e833b166d018603d8b3680b721c453f403f960208d454e403b81aa10bc5ed4039a4fe001201ac035007d008e34880bc800b01cc01c8c03156e00ec65d8a6d000a013c02b8206800b1a840028c6b156e00e4601803b19760c4490c8046800b29b40048005007632ec55b80391806211402b804f0046016a01dcab7001201444224005801221140308ab7000a00e45368cbd180630cc01d4061990a00145368cbd0012211476f804f0d361a3465d8055a6b602f2028c69b008343dc027403b87aa2f1201cc0730012211455b8039009e08d41e8810680730f4400488450072118c86f8bc480731a6c0148a6d07a22f1455b80051976068463580a5010a329c92984ed24de2bc43508038800b0014601805100122114536804100e6042c55b400580e6001465d8a6d0c1a329c7bc8ab6800b29b43068ca700c201f41ea8ab70d36013c01d800518d61a9c052804708e2015203ecb7f0c1a329c0398009108a2adc03d807d156d01ee19d90ed009d0186030807b00fa01cc55b407d94da3de434d8cba80f700244228bc5067a013c03990ed156d01863068ca6808300244228a6d0d6a321201ccca7002232ec0238569197a0ed45368197111e2dfc97e8c85005207a47ff839f1d95007655c8ab70d9a2aea003cb2500c22c8a000c6a10d1a01a41cd833106421d54169821505aa001c1cd827d050a00044234007883a01f2000c27d051e0a34346848d008e00041928007064a0cc41e883a50cb20a3c146868d091a011c243849306420cbc7e880b30eca00746bf80c3075203bc3bd401d864a011c198832f061640343bd933d244636f2003c32f0d1a1a6c2498467000e321c00e84690021007634d868d02fe10dc911847907a231fa003c0bd091a011c2498467000e2a8c005804d08463222003c30b08d200440bf8711016a488c23c8214800312fc2218001034205ac03d908b115a4f1c00384650cba2d4c0048a171f45001e00e802f267e348a000c69b034212fc01c80410012054400084bf0d3e02f418f80071c9213142c586630cb61964728829301de48bc309810e808300240a88cdf0d3e0c7a01cc8a500724bb4295852f0cb6125c14980e1273500e645280391ffa091c02040b5886e4822054c34d0e7500ce01980a8811f023c5ce40aba4fa0042048c0b5008d0206237804680eb172467392cb026e3634231404f805202045bb8075009e03aa040c081009e2ef4055833d019229a406f8755009e24a494083930122090a064c07b1252274c008804f177a320497e8a688103013c5de80ab067a24a45348a2501bd013e06b80ab01a6079404080c9190229a402789830145034e53480c9190204dc07680d2810329a40648c81026e01cc55884291946020407340c980ea03740698111019227a2088c075196604449a98b76822301cc03a80dd01a632cc53489e9073e0d34088814514260f7c208842f19a612ec0f28440809f01d46598073156227a40698cb126a64abc0278b76822301d465989e912522b9c9a9807b16ed034e5de8075196630cc53440a3a85a1a9c1f640758c1a185c0048b1d01462fec6518a690102034c640813701ce2ac41ea807481cf3d6472640d3814602045348009163a2fec039926f156204cc14c40758022028c0048b1d177a29a40408075087e04cc9378c80814729a405183d1177a002458e83d91562039c069810ba4de185c099801119b2065c735925081cf0f64073808b8e9a185c04581fb0335039e65783d1177a002458e8a690c2e00440cb938307b22ac206eccb301ba181407340ed8382) (ReplayFast.packedGroup 6 0x119c0048027001a013c01a83ab1e3a01cc21a927f15ce0014325804307a24db402283671f31010e0358042808b004c02780df046a04041f98b24806f47ec0048467004e0034027803500e649bc09980e10cad003693791fb0cb61a6c0d0800d0672009c01b8133007a00d40228597083a025c0a4814723f612241ae8027006a019c4608ac914222bb41aa935303d62b64592905b01b101160068339004e00dc09980350c1a0d740048ac9164a4d4c576400d801a00f45958fa9004e00dc01a863b017a04cc0048225018e21c40224097815a082c0b98ef48107107c9a78f98806f009c01483ab004e00a48fd803d001a04cc04e8037205621bc01e83d7004e0f440f48096806f00340138029010608442a885af007a47ec2448733274e02745958141028e00d40c781f903fe087401b807307a203041d2888c806f1224a118a45228e00dc13780c92141020e013803d001a00a404e841d0b2e47ec2448b2b0282051c2d78fa90106063c0fc81ff1d8a0344a1180e9006e0f440f4914721424dec07e40d18aaa15442a69267042a038a041c027001a00f40148b2b1f52027420e91fb08ce05040a3902b01a2009c2d78555010615442a687f524ce001428d85ca81a300f45958fa9013a47ec2449423006e00f459580fb050210ec0f18943045d027610189cd0c160adc0c74011804e00a2006c00d023e00d42d780d1028e47ec2448011277218f401b8355056a0abc7d48ec504c61a6c2574011806a003406881470342047c013800501ae1904524809d0021035e01a800d01a247ec24481470b5e035c04e85e3128d038e7eb8d79008e3f6a06bc027000a00d400680d1028e068408f85af0022178c7c94011a3f6122401385af171e28c44808899002213bc5c98073115d034608f9371230646041e980e302a6053424c828725062d42006c11f006a003461391ea801b00340398035075e00f42d7800901ae03c40b48abd07ba1a6c06889cd0c162b1c2f1822701c9034601380f123f60024039803d083a119c1ee8035075e2af40b48177211216bc2f1822702fa10dc3b280f718c6112418580d081e3047c01a91ea81af047c01a817923d5025e04b841d01ae040c76581b31de9034638a8c6d1572373453740c9a6f605f2063cb2502161d7a05cc8a3009d00f634b86a10b5e173c01380bd08ce00f4013d26f0d3e1d1c01a86a9260202e48fd80d1004e00d43a3930101721aa42db40a9808e354a01ac0350d3e331493780a9018e47ea054c0a900120532054d26f015200d40b58b2b0b5e1d5439d833902660024064835d118102a6350803580124c5401a4087914603c201ad26f006a02a4937814123f634a4229814700e6119c0438861000a49fc0274035806a47ea078d0df150902a693780f123f616bc054803502d6052c50040f1a4de47ec4b7803481af10742cb8ddc811b00845808b2314ee0c443068a1d00cd008604680208037006c53b4021964629dc5928021144e2bb2010ca77076a001c5928b2301ae010c0108b0881af0ed40038b25142200b456483f301ad023653b83b50037183400d4015802a1f32037c06f04623dd404682c881030204078410f81861892086c32d0179010e1eb80431649042e56483eb15d9042636980bc807f2c0401f835a820f030c0269290820b16940268aa281e3030c23440ed89de41ec07686cb106e02f434b80b481df1a3410a40eda52e321a044c0bd00120f64076860d16462c9436983d115b2022400340ed809e02f4076832d046a18341ec935b157503b61ec80090209034e2778004819b1a44066407580ea2a1205dd0df150a2eac7768a2a811f4d740144075814a2eaa022cb8126b62e0a01ecea3009d008e00488190046080c9ae831e80474d7430680bb103200241ec80eb07a2023c56c803d000a001c03a869b009e43c40048045004500f60048819005a223c01e408f801202ec07583d1026e28ac40c800907b21724047800500ea1dbc05e885d01a5023e004881907b21724047802d007a0fcc3e68741052a1d7436493db009e02849b740eb921a2c9205dc3d1103200241ec85c90c1a32245848a5501760cc41858bb301da06d416580eb046a1554069900281db002440c83d90b9243649c1803d005a0012075c5c9058e0b2c14a8075046a4f6c02740bb8c1a002440c8b09063e0f445d9833d10fa0f7c1ec85c9191202ec13d92db000a00b48d6803d002b0a5400a8ec68177002440c831f07a221f405d90690e4600b434892868177002440c831f07b21724584869b009e08d443e8a551216023c09980f10e5e02ec24d83ed0ce6370c0ed84bd0339023e004881902661aa4047831e81c3013c01f801310e229dc6e68a1081bf16b455d409789222eba018c0971a2200440188a6681531d5405440899d8e00b45644007800e022206ec68b009d035e59287410eba035c35e83d115b1035e5928b230d92001c36980bd012e48ca066cea30179011e2658046819715a402340c38bd2011a008c6030021025e282801081071854008405d8c0a004201ac05d019500be017803480cb50641b440439646019c83180470ad24d6c05e870f002a020c3a885af25b223045c780288037036459180670036418c58485a515b220d4508401b808e006c7d38aec8037011c59180670036035a010cad900420044019d2fd1421)))) (q (q (ReplayFast.packedGroup 6 0x4c002401d8a3613bc23a8da50039004e04d8013009d00c60008073006900ae004801700562c04584808101b100ae00b86210032009420e802b000a00c401c803d00e6041a01ec06d09e2295201cc0c31d6d00c662d80c30072057c04c402b80020cf4018802b06b900e602783ed0b8900c600b80190002026c00b802500320fb441b89450d55006606c8017001200945918001067a0d740998c0506b631b40068c87010200a400c86a1009e08cc7898b811fc639c497880ed06c900660008009004a2c8c19e90ed0165005e01280170c1a32a200bc60d00320014012803124fe003400b4031809e1a3405e86cb0d4200c201bc00509de000414b8db10e4e17d201ac025001202345764031883a1c3a00cc073000200c43068aaf003221740274019806218340068aaf18c2299405290ab003100c6004860d00cd00060398003000100be9e6804e80331d34004863d0b7e01c2000c073004a00245e38bab15b22a140008019003e28ac020806f01a63dd200cc001175601cc542800911ae00945e38a2b00ea00bc350804f02020cb43f980bd062200645ca402f8162373428e8467016a13b4277804f000a47141438b5524cd00060048ad900e62eac0128093178e2a1400f8a2b136a119c7bc8b95005e06ec1b080bb0736102408081e500021122017c13301560d5a00ec0dd0179004e23a87db106e251405e401180e6000e00680110026000c1e8801d0d36013c012802f1576322476f8a70805f0cec1ac9353151a50dc722401d8d36013c0068a7f14423b7c5b3401b86be08c43508085050d000e0018013170200340088e2d10e1004e001801106b20034009845d00a209ea009c3d1069a004c4ff8a8d00360074557802907f649a200ec00d0022000c3aa83d10026006c55189ff157222bc1a6869b005205ac84580a302ce2f34134846d04ca03a200dc39f0051004e00180110026006c49c8029069a05ac1cf8bcd24f2182c20740138026006e34d80b8802729bc6028ca91aee039a001c0130006159c014400387a2006c009834d00220d6400e802f00220d8400d8013069a1d540088359001a08c411a807f009e4ee431e8287047e230c233849700b23ad43978002805f0f4400d8013069a1c2c0088359000a0074451804f01de0d847c08288803b003418f943702d60e7c9ab92ae80370f440068aa313fe004400d860d155e0184062801308260d3478793331a1600a41cf821a80370034008845d15460d6455d801b00a60d842338231050e013c050869700a9004e1e88013003a29fc55d935315190076009801106b2003400e802710e22e0a00ec01107a2004c00e802f006200345b38edf009d00c607c8b44805f0d640069353286e21c200eca7114424d4c51c401387a218340098a7f14422dd47bc8b4480270044006801300220cec306800d003a299419d90ed009e1a8408380cb0c4900760068e250099006e385801d003500ae62d813714a1009e0758c8880370014008800d1546117400d80bd13fe22ac1da8e251d6a0d848bd833f0682012c6d283d1089e2a3407a87e1053a02bc175842c8037006c53f834d04da422c014401b801a0044009c45d10e1004600483d1142229dc5768011004a18345918f7900cd00460068aed1612284453b8b2526a62b241a6801116463de418892af1092019c1ef805d20aa064c0d988671e1d00460068b09142200a400881e503d6019c34d805d009e260c82a85a5160206c41a24011885e0f7c509400d80e600441188027001a013c2d7800900be1d44086401180e6009c01e8011006e155c0048013003600ac55c80cb155d00ae0068009004e00f400880370aae004c00d804100ce032c591401b939a023a009c027001a013c01a90e7007249fc0028073003649bc3068133009e195c32880130e4221c4063401b804e003401b80110aae00f401a85af083a47ec017801b24de341401592ed0aba012402180308073009c00690e7009e00dc01e927f000a49bc662814d0d56077c0918e3e806f009c006804f23f6119c0664011801200dc013800d009e00f42d78047007200448fd8d0508ce00ac291927f00ca00143068579013e01e457386c50fd61d4496c4039804e00e40238037005215ec2c48025004e003402791fb08ce148c93f80050692508c01e800d23f600ac2d78d0515ce0abc38d4039808e009c01b800d009e00f401a801123f649bc233852300720f641e889950b1a0e9493f80050aba1afc09a82f103c60a6a01cd1fb08ce009c006804f00ca02241e8807d00710196039803d1dfa2b9c01391fb08ce49bc006804f006a16bc93f80050aba1b14157822b1f5200c2023c02700ca011c5804065a3f6119c013804700e602542904047801a47ec233926f0266009c6da804e808b1bcc05e4043806a0d5403282b50e8a0972018c04f24fe00140188657002601148298a7117924be45924037806e002400880430037009c0068073004a1d349378133007a47ec01584670b5e3414027927f000a4bb457388db06a6021c00d4043802200f4006803723f600ac23385af1a0a0024017802724de013c01a804324fe00149768ae70aba01ac0c2827f051a0ad49a7841f1f0635747a48f231f8236ec023877d1f76424c106865f247501ae7d5808300ca0ad4427828101523e92021c011139a00dc937813323f6) (q (ReplayFast.packedGroup 5 0x4403681eb0036248400b401b802201b40f586210036007a003c011000d007e000801100da4d242178bb107be0d341d09269000f15b4003401b8022000400cc06d03d601da00bc01100da2d9456080571866018c53d40158d3e0002009c6a9000100469ae8000800f00241058d7b02a23852002c6950001000e3528001801a01cc00280170e16002400380010042000c56c40078012001400b870b00e6006c001800715b20044027802127663a8c05e801315920e6c016869701e5004e002807300062b644478b24802301cc004800515b2005c3858007164a006c03480151591001600d8013000a00441ec8a8480270aec0018013000a2ecc7108a2a802700145d98013003e005c1ac81010d42032c087401380e60d6430680130036008c00280170e160d741b0833900062f245428101011e00b4346908107be00a2009c01b0046016c002801300062f22009c00500260d6400d8023000a000c02e807b166e1694725835f22a2119c11884fb0201001619e800506ba006c01190aa800b0d64002831f21bd00161ac802f000a009c86f4005805600bc19e83b500322a8c019803b25b600c40024033802e00ac551802f067a0ed400d803306b90066015802f002e0ed400d86b513fe006486f8033a1a204cc11a8f13009e032c03480328033005c35a8a2107e60062017c01b07b2036400d874d0002005c310870b020a17dc2fa883509da27fc01783df076e03dc3b586c9006a013c01b80d5000900de1d581ad0d421124568823b019d00d636490f1279a0114002402f867a46b496d8295000a1b1c8e2802f017900ce34680170e1602f410a8f89096100c600b8c89002a2d9a00bc01700361a9c34d804f0066028401880350046392c02e4035809e0284004801b07b23f4c9b792908067006c1ec8009009e2c2487b8aa28063005c353869b003a013a00bc01b07a202fc5e38017190d00ae1ec801a805302f410a9066803b02842e2401b801200441a440198e820064084875c80331d043ae86c90d9a1f3418e80048027000c5d9400180260f6400040178d6a29ba000c0170012003458480010066036200bc0010032005c002801b052e39dc06c401b8032000400680db1545005e000800d00320cf400b8e251545005e0008017001a0cf4026813719b208d400d804e8033007400c8a50803b009453740198002003400b80130ac629544ff80290756007400280ff01b202044258018803b1ab401b80d880270034009803100020cf4004802b0d42013c039803e8033169466c8e4b068a08c4233804f003a0a1c0024013802601340398aa28027000400b803101b200642b1802b003a) (ReplayFast.packedGroup 3 0x844ed860d13d5008e0118e288037007c010898d13c2183400d89f6802f008400b4007801a1834003400f8042003a00dd3530035005e0068016800f001c52b401d931200744c2402781423a8a008c011016d0096008808a8003029c000402380222e62010d3010001007e98a8000803700444d54019802226a200bc94b000f001c00a800126022722003c009000245741d080070016005c3068b0b0c1a2da4000860d0035005e008800100da4c049a98984800f00440008019002e1884004801f00021a941d083a3000d007e000801f160e2d94980856d10e1007e000802516162da400dd30106761a2200bc0090006))) (q (ReplayFast.packedGroup 2 0x60068001002e000c00980150042003c4e789e701424f244aa4001801a005c0098015003e008400e80070eb2004c00a801f0042003c01180211dae0002003c0170026001c00586210051002e006801500420092003c00d0042009c003800b0196004431540178006004c00b80c300364d6c0138029802a) (q (ReplayFast.packedGroup 1 0xc010800680070004001802113ca1834000809113b9000e00f80210002262c00593530005002e010800113dd001e00689ca8007001400080210031) (ReplayFast.packedGroup 0 0x26002400a80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35824 : (runProg 6 (evenMask 217) (s35824,get4 s35824 0) p35824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h60 h61 h64 h78 h84 h94 h107 h108 h111 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s35824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z802,(R Z4937 u78 78),Z802,Z802⟩,⟨Z1581,Z5646,Z1581,Z1581⟩,⟨(R u111 Z2336 111),Z7057,(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4048 u12 12),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5221,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1738,(R Z5777 u60 60),Z1738,Z1738⟩,⟨Z2657,(R Z7223 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),(R Z4548 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R Z5371 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1902,Z6766,Z1902,Z1902⟩,⟨Z2873,Z7463,Z2873,Z2873⟩⟩,⟨⟨Z583,(R Z4800 u12 12),Z583,Z583⟩,⟨Z1373,(R Z5506 u60 60),Z1373,Z1373⟩,⟨Z2064,Z6886,Z2064,Z2064⟩,⟨Z3353,Z7698,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z4964 u60 60) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1602,Z5669,Z1602,Z1602⟩,⟨Z2454,Z7081,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4195,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,Z5271,Z1047,Z1047⟩,⟨Z1762,(R Z5837 u60 60),Z1762,Z1762⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7289 u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4668 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R Z5413 u60 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6794,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2939 57),Z7532,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z625,(R Z4826 u12 12),Z625,Z625⟩,⟨(R u84 Z1429 84),Z5528,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2082,(R Z6913 u108 108),Z2082,Z2082⟩,⟨Z3412,(R Z7743 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3895 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R Z4994 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u94 Z1643 94),Z5697,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u121 Z2542 121),(R Z7124 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4308 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,Z5317,Z1082,Z1082⟩,⟨Z1819,Z6713,Z1819,Z1819⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7343 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z470,(R (R Z4735 u12 12) u78 78),Z470,Z470⟩,⟨(R u57 Z1245 57),Z5437,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1996 7),(R Z6829 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z7592 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4848 u12 12),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1476 94),(R Z5579 u60 60),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2136,(R Z6942 u108 108),Z2136,Z2136⟩,⟨Z3469,(R Z7787 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z87,(R Z3994 u12 12),Z87,Z87⟩,⟨Z943,(R Z5035 u78 78),Z943,Z943⟩,⟨(R u65 Z1703 65),(R Z5736 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,Z7158,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z329 71),Z4431,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5342,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1854 116),Z6741,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2849,Z7404,Z2849,Z2849⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4779 u12 12),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5466,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2042,Z6855,Z2042,Z2042⟩,⟨(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),(R Z7639 u108 108),(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4886 u12 12),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1554,Z5611,Z1554,Z1554⟩,⟨(R u111 (R u107 Z2233 107) 111),Z7001,(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z806 u78 78),(R Z4942 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1586,Z5653,Z1586,Z1586⟩,⟨(R u111 Z2430 111),Z7061,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4072 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5235,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1746,(R Z5788 u60 60),Z1746,Z1746⟩,⟨(R u116 Z2694 116),(R Z7244 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4583 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1177,(R Z5380 u60 60),Z1177,Z1177⟩,⟨Z1919,Z6770,Z1919,Z1919⟩,⟨Z2877,(R Z7470 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R Z594 u108 108),(R Z4807 u12 12),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1389,Z5511,Z1389,Z1389⟩,⟨Z2070,Z6890,Z2070,Z2070⟩,⟨Z3372,Z7705,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4971 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1606,Z5682,Z1606,Z1606⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),Z7096,(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩⟩,⟨⟨Z269,Z4243,Z269,Z269⟩,⟨Z1058,Z5287,Z1058,Z1058⟩,⟨Z1771,(R Z5850 u60 60),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7296,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4688 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),Z5419,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1963,Z6799,Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z7547,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4833 u12 12),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u84 Z1435 84),Z5532,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2093 57),(R Z6922 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3418,(R (R Z7755 u28 28) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3931,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z4998 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1657 u128 128),Z5701,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2550 121),(R Z7130 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4364 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5325 u60 60),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1825,(R Z6721 u28 28),Z1825,Z1825⟩,⟨Z2825,(R Z7356 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z482,(R (R Z4739 u12 12) u78 78),Z482,Z482⟩,⟨(R u121 Z1270 121),Z5446,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),(R Z6835 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),Z7600,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4862 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,(R Z5586 u60 60),Z1485,Z1485⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6964,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3473,Z7798,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4006 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5045 u60 60) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1714,(R Z5745 u60 60),Z1714,Z1714⟩,⟨(R u116 Z2640 116),(R Z7169 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4451,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z5347,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u116 Z1863 116),Z6747,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2854,(R Z7419 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u107 Z526 107),(R Z4786 u12 12),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u94 Z1326 94),Z5472,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2047,(R Z6859 u108 108),Z2047,Z2047⟩,⟨(R u111 Z3257 111),Z7655,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z768,(R (R Z4892 u12 12) u60 60),Z768,Z768⟩,⟨Z1558,(R Z5615 u60 60),Z1558,Z1558⟩,⟨Z2253,Z7009,Z2253,Z2253⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z810 u78 78),(R (R Z4950 u60 60) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1591,Z5658,Z1591,Z1591⟩,⟨(R u111 Z2435 111),Z7070,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨Z189,(R Z4111 u78 78),Z189,Z189⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5248,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1752,(R Z5821 u60 60),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7253 u28 28) u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4642 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1197,Z5394,Z1197,Z1197⟩,⟨Z1924,(R Z6775 u108 108),Z1924,Z1924⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7502 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4812 u12 12),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1393,Z5516,Z1393,Z1393⟩,⟨Z2074,Z6894,Z2074,Z2074⟩,⟨Z3378,(R Z7714 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z4981 u78 78),Z864,Z864⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5686,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2507,Z7106,Z2507,Z2507⟩⟩,⟨⟨Z286,Z4250,Z286,Z286⟩,⟨Z1070,(R Z5301 u60 60),Z1070,Z1070⟩,⟨(R Z1790 u43 43),(R Z5860 u60 60),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7300,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z436,(R Z4704 u60 60),Z436,Z436⟩,⟨(R u84 Z1226 84),Z5424,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6807,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z7570,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z653,(R Z4838 u12 12),Z653,Z653⟩,⟨(R u84 Z1440 84),Z5548,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2115 121),Z6927,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,Z7769,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3975 u12 12) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,(R (R Z5010 u60 60) u78 78),Z910,Z910⟩,⟨(R u1 Z1672 1),(R Z5705 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7136 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4413 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1107 94),Z5329,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1833,(R Z6727 u108 108),Z1833,Z1833⟩,⟨Z2829,Z7362,Z2829,Z2829⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4745 u12 12) u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1277 121),Z5451,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6842 u28 28),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7608 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4866 u12 12) u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5592,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6976,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3498,(R Z7814 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4020 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R (R Z5056 u60 60) u78 78),Z961,Z961⟩,⟨Z1724,(R Z5766 u60 60),Z1724,Z1724⟩,⟨(R u116 Z2645 116),Z7181,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4471,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5352,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1885,Z6753,Z1885,Z1885⟩,⟨Z2860,(R Z7445 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u107 Z538 107),(R Z4792 u12 12),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1352,Z5485,Z1352,Z1352⟩,⟨Z2053,(R Z6865 u108 108),Z2053,Z2053⟩,⟨Z3319,Z7666,Z3319,Z3319⟩⟩,⟨⟨(R Z780 u12 12),(R Z4898 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1565,Z5627,Z1565,Z1565⟩,⟨Z2295,Z7040,Z2295,Z2295⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z819 1),(R Z4954 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1597,Z5664,Z1597,Z1597⟩,⟨(R u111 (R u107 Z2440 107) 111),Z7074,(R u111 (R u107 Z2440 107) 111),(R u111 (R u107 Z2440 107) 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4116 u60 60) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R Z5256 u60 60),Z1038,Z1038⟩,⟨Z1758,(R Z5830 u60 60),Z1758,Z1758⟩,⟨(R u116 Z2704 116),(R Z7268 u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4654,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1206,(R Z5401 u60 60),Z1206,Z1206⟩,⟨Z1937,Z6787,Z1937,Z1937⟩,⟨(R u116 Z2911 116),(R Z7518 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z615,(R Z4819 u12 12),Z615,Z615⟩,⟨Z1424,Z5521,Z1424,Z1424⟩,⟨Z2078,Z6900,Z2078,Z2078⟩,⟨Z3385,(R Z7736 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),(R (R Z4989 u60 60) u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u94 Z1635 94),Z5693,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u57 Z2518 57),(R Z7114 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z296,Z4303,Z296,Z296⟩,⟨Z1075,(R Z5310 u60 60),Z1075,Z1075⟩,⟨(R u107 Z1802 107),(R Z5868 u60 60),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2758,Z7313,Z2758,Z2758⟩⟩,⟨⟨(R Z461 u12 12),(R Z4724 u60 60),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨(R u7 Z1984 7),(R Z6814 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z7588 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4843 u12 12),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5564 u60 60),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6937,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3443,Z7775,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3984 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R Z5030 u78 78),Z935,Z935⟩,⟨(R u65 Z1695 65),Z5712,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2589 116),(R Z7148 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4421,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 Z1116 94),(R Z5338 u60 60),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u116 Z1847 116),Z6735,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2837,(R Z7373 u108 108),Z2837,Z2837⟩⟩,⟨⟨Z493,(R (R Z4750 u12 12) u78 78),Z493,Z493⟩,⟨Z1288,Z5458,Z1288,Z1288⟩,⟨Z2032,Z6848,Z2032,Z2032⟩,⟨Z3211,Z7617,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4881 u12 12) u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5597,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u111 (R u107 Z2226 107) 111),(R Z6988 u108 108),(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,⟨Z3505,(R Z7829 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4036 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1001 84),Z5208,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1732,Z5771,Z1732,Z1732⟩,⟨Z2651,Z7208,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z341 7),Z4495,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5357,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1897,Z6759,Z1897,Z1897⟩,⟨Z2865,Z7453,Z2865,Z2865⟩⟩,⟨⟨Z575,(R Z4796 u12 12),Z575,Z575⟩,⟨(R (R Z1364 u28 28) u155 155),Z5498,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2058,Z6877,Z2058,Z2058⟩,⟨Z3326,(R Z7689 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z790,(R (R Z4903 u12 12) u60 60),Z790,Z790⟩,⟨Z1577,(R Z5636 u60 60),Z1577,Z1577⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z7053,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z803,(R Z4938 u78 78),Z803,Z803⟩,⟨Z1583,(R Z5648 u60 60),Z1583,Z1583⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7058 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4055 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1007 84),Z5223,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1740,(R Z5781 u60 60),Z1740,Z1740⟩,⟨Z2658,(R Z7228 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),Z4558,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5372,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1903,Z6767,Z1903,Z1903⟩,⟨Z2874,(R Z7464 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z584,(R Z4801 u12 12),Z584,Z584⟩,⟨Z1375,(R Z5508 u60 60),Z1375,Z1375⟩,⟨Z2067,Z6887,Z2067,Z2067⟩,⟨Z3355,Z7700,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4965 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1603,(R Z5670 u60 60),Z1603,Z1603⟩,⟨Z2472,(R Z7085 u28 28),Z2472,Z2472⟩⟩,⟨⟨Z247,Z4202,Z247,Z247⟩,⟨Z1049,(R Z5275 u60 60),Z1049,Z1049⟩,⟨Z1763,(R Z5841 u60 60),Z1763,Z1763⟩,⟨(R u116 Z2709 116),Z7293,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4675,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R Z5415 u60 60),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1951,Z6795,Z1951,Z1951⟩,⟨(R u57 Z2940 57),Z7534,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z641,(R Z4828 u12 12),Z641,Z641⟩,⟨Z1430,Z5529,Z1430,Z1430⟩,⟨Z2083,Z6918,Z2083,Z2083⟩,⟨Z3413,(R (R Z7744 u28 28) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3898 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R Z4995 u78 78),Z897,Z897⟩,⟨(R u94 Z1644 94),Z5698,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2544 121),Z7127,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4312,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,Z5319,Z1088,Z1088⟩,⟨Z1820,Z6714,Z1820,Z1820⟩,⟨(R (R Z2769 u118 118) u125 125),Z7346,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z476,(R (R Z4736 u12 12) u78 78),Z476,Z476⟩,⟨(R u57 Z1248 57),Z5438,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2007 71),Z6831,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R (R Z7593 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z705,(R (R Z4857 u12 12) u60 60),Z705,Z705⟩,⟨(R u94 Z1478 94),Z5580,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2151,Z6951,Z2151,Z2151⟩,⟨Z3470,Z7790,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,(R Z3996 u12 12),Z88,Z88⟩,⟨(R u84 Z944 84),(R Z5038 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1704 65),Z5738,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z7159 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),Z4432,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z5344,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u116 Z1856 116),Z6742,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2850,(R Z7413 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z522,(R (R Z4782 u12 12) u60 60),Z522,Z522⟩,⟨(R u94 Z1315 94),Z5469,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2044,Z6856,Z2044,Z2044⟩,⟨(R u111 Z3254 111),(R Z7647 u28 28),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4887 u12 12) u60 60),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1555,Z5612,Z1555,Z1555⟩,⟨(R u111 (R u107 Z2234 107) 111),Z7002,(R u111 (R u107 Z2234 107) 111),(R u111 (R u107 Z2234 107) 111)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z807 u78 78),(R Z4946 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1588,Z5655,Z1588,Z1588⟩,⟨(R u111 (R u107 Z2432 107) 111),(R Z7064 u108 108),(R u111 (R u107 Z2432 107) 111),(R u111 (R u107 Z2432 107) 111)⟩⟩,⟨⟨Z185,(R Z4082 u78 78),Z185,Z185⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5239,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1749,Z5817,Z1749,Z1749⟩,⟨(R u116 Z2695 116),(R Z7248 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4584 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,Z5381,Z1182,Z1182⟩,⟨Z1920,Z6771,Z1920,Z1920⟩,⟨Z2878,(R Z7479 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R Z595 u108 108),(R Z4808 u12 12),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1390,Z5513,Z1390,Z1390⟩,⟨Z2071,(R Z6891 u28 28),Z2071,Z2071⟩,⟨Z3373,(R Z7708 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4977 u60 60) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,Z5683,Z1614,Z1614⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7097 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z270,(R Z4245 u60 60),Z270,Z270⟩,⟨Z1062,Z5289,Z1062,Z1062⟩,⟨(R Z1787 u43 43),(R Z5852 u60 60),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2713 116),(R Z7297 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4701 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5420,Z1222,Z1222⟩,⟨(R (R Z1971 u110 110) u118 118),Z6800,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7548 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4835 u12 12),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u84 Z1437 84),(R Z5540 u60 60),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2100 57),Z6923,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3422,(R (R Z7759 u28 28) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3967 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R Z4999 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1659,Z5702,Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z7131 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4382,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5326,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1827,Z6723,Z1827,Z1827⟩,⟨Z2826,(R Z7357 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z486,(R (R Z4741 u12 12) u78 78),Z486,Z486⟩,⟨(R u121 Z1271 121),Z5447,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),(R Z6839 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),(R Z7601 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4863 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,Z5587,Z1487,Z1487⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6965,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3489,(R Z7799 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5049 u60 60) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1718,(R Z5748 u60 60),Z1718,Z1718⟩,⟨(R u116 Z2642 116),Z7173,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z334,(R Z4462 u60 60),Z334,Z334⟩,⟨(R u7 Z1143 7),Z5349,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1866 u108 108),Z6748,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2855,Z7427,Z2855,Z2855⟩⟩,⟨⟨(R u107 Z529 107),(R Z4787 u12 12),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u94 Z1331 94),Z5481,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2048,Z6862,Z2048,Z2048⟩,⟨(R (R Z3259 u125 125) u128 128),Z7659,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z774,(R Z4893 u12 12),Z774,Z774⟩,⟨Z1560,Z5616,Z1560,Z1560⟩,⟨(R (R Z2264 u12 12) u43 43),Z7017,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z4951 u78 78),Z811,Z811⟩,⟨Z1592,Z5659,Z1592,Z1592⟩,⟨(R u111 Z2437 111),Z7071,(R u111 Z2437 111),(R u111 Z2437 111)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4113 u60 60) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),Z5250,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1755,Z5825,Z1755,Z1755⟩,⟨(R u116 Z2700 116),Z7258,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4643 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,(R Z5395 u60 60),Z1202,Z1202⟩,⟨Z1925,(R Z6783 u28 28),Z1925,Z1925⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7505,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z599,(R Z4813 u12 12),Z599,Z599⟩,⟨Z1421,Z5518,Z1421,Z1421⟩,⟨Z2075,Z6895,Z2075,Z2075⟩,⟨Z3380,(R Z7723 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,(R Z4983 u78 78),Z873,Z873⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5687,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),Z7107,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z289,Z4251,Z289,Z289⟩,⟨Z1072,Z5303,Z1072,Z1072⟩,⟨(R Z1791 u43 43),(R Z5862 u60 60),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7303 u108 108),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z440,(R Z4714 u60 60),Z440,Z440⟩,⟨(R u84 Z1227 84),Z5425,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6808 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7578 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z654,(R Z4839 u12 12),Z654,Z654⟩,⟨Z1443,(R Z5549 u60 60),Z1443,Z1443⟩,⟨(R u121 Z2117 121),(R Z6928 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,Z7770,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3976 u12 12) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,(R Z5017 u78 78),Z915,Z915⟩,⟨(R u65 Z1689 65),Z5706,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7144,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4414 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5330,Z1108,Z1108⟩,⟨Z1836,Z6732,Z1836,Z1836⟩,⟨Z2830,(R Z7366 u108 108),Z2830,Z2830⟩⟩,⟨⟨Z490,(R (R Z4747 u12 12) u78 78),Z490,Z490⟩,⟨(R u121 Z1279 121),(R Z5452 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),(R Z6843 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7612,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4867 u12 12),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5593,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6978 u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3500,(R Z7819 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4022 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z5196,Z969,Z969⟩,⟨Z1726,Z5767,Z1726,Z1726⟩,⟨(R u116 Z2646 116),(R Z7184 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4473,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5353,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1893,(R Z6754 u28 28),Z1893,Z1893⟩,⟨Z2862,(R Z7446 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z540,(R Z4793 u12 12),Z540,Z540⟩,⟨Z1358,(R Z5486 u60 60),Z1358,Z1358⟩,⟨Z2054,Z6868,Z2054,Z2054⟩,⟨Z3321,Z7668,Z3321,Z3321⟩⟩,⟨⟨Z782,(R (R Z4899 u12 12) u60 60),Z782,Z782⟩,⟨Z1566,Z5629,Z1566,Z1566⟩,⟨Z2313,Z7041,Z2313,Z2313⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4955 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1598,Z5666,Z1598,Z1598⟩,⟨(R u111 (R u107 Z2444 107) 111),Z7075,(R u111 (R u107 Z2444 107) 111),(R u111 (R u107 Z2444 107) 111)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4120 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,Z5257,Z1041,Z1041⟩,⟨Z1759,Z5831,Z1759,Z1759⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7273,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4655,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),Z5402,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6788,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2914,(R Z7522 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z618,(R Z4820 u12 12),Z618,Z618⟩,⟨(R u84 Z1425 84),Z5522,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2079,Z6901,Z2079,Z2079⟩,⟨Z3386,(R (R Z7737 u28 28) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),(R Z4990 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1637,Z5694,Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z7118 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4305 u60 60),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1076,(R Z5312 u60 60),Z1076,Z1076⟩,⟨(R u107 Z1805 107),(R Z5869 u60 60),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2761,(R Z7322 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z462 u12 12),(R Z4730 u60 60),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),Z5432,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1987 7),Z6818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7589 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4844 u12 12),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5570 u60 60),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6938,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3445,Z7777,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3986 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R Z5031 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5715 u60 60),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2602 116),Z7151,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4422,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 Z1119 94),Z5339,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1848,Z6737,Z1848,Z1848⟩,⟨Z2838,Z7377,Z2838,Z2838⟩⟩,⟨⟨(R Z514 u12 12),(R Z4768 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5462 u60 60),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2035,Z6849,Z2035,Z2035⟩,⟨(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R Z7623 u108 108),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4883 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5606 u60 60),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u111 (R u107 Z2228 107) 111),(R Z6992 u28 28),(R u111 (R u107 Z2228 107) 111),(R u111 (R u107 Z2228 107) 111)⟩,⟨Z3506,(R Z7845 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4038 u12 12),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),Z5212,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1734,(R Z5772 u60 60),Z1734,Z1734⟩,⟨Z2652,(R Z7211 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),(R Z4506 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5358,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1898,(R Z6760 u108 108),Z1898,Z1898⟩,⟨Z2866,Z7454,Z2866,Z2866⟩⟩,⟨⟨Z577,(R (R Z4797 u12 12) u60 60),Z577,Z577⟩,⟨Z1369,(R Z5501 u60 60),Z1369,Z1369⟩,⟨Z2059,(R Z6880 u108 108),Z2059,Z2059⟩,⟨Z3328,(R Z7692 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z791,(R Z4925 u78 78),Z791,Z791⟩,⟨Z1578,(R Z5641 u60 60),Z1578,Z1578⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7054,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,(R Z4939 u78 78),Z804,Z804⟩,⟨Z1584,(R Z5650 u60 60),Z1584,Z1584⟩,⟨(R u111 (R u107 Z2428 107) 111),Z7059,(R u111 (R u107 Z2428 107) 111),(R u111 (R u107 Z2428 107) 111)⟩⟩,⟨⟨Z182,(R Z4064 u78 78),Z182,Z182⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5233 u60 60),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1743,(R Z5784 u60 60),Z1743,Z1743⟩,⟨Z2665,(R Z7238 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z4571,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5375,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1905,Z6768,Z1905,Z1905⟩,⟨Z2875,Z7468,Z2875,Z2875⟩⟩,⟨⟨Z586,(R Z4803 u12 12),Z586,Z586⟩,⟨Z1379,Z5509,Z1379,Z1379⟩,⟨Z2068,Z6888,Z2068,Z2068⟩,⟨Z3357,(R Z7701 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4966 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1604,Z5671,Z1604,Z1604⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z7087,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩⟩,⟨⟨Z267,Z4235,Z267,Z267⟩,⟨Z1053,Z5285,Z1053,Z1053⟩,⟨Z1764,(R Z5845 u60 60),Z1764,Z1764⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7294,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4683,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),(R Z5417 u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1954,(R Z6796 u28 28),Z1954,Z1954⟩,⟨(R u57 Z2941 57),(R Z7535 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z644,(R Z4830 u12 12),Z644,Z644⟩,⟨(R u84 Z1431 84),(R Z5530 u60 60),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2089 57),Z6919,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,(R Z7749 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,(R Z4996 u78 78),Z899,Z899⟩,⟨(R u94 Z1646 94),Z5699,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2547 121),(R Z7128 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4340,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5320,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1822,Z6715,Z1822,Z1822⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7353 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z480,(R (R Z4737 u12 12) u78 78),Z480,Z480⟩,⟨(R u121 Z1265 121),(R Z5441 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),Z6832,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3045 121),(R Z7596 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4860 u12 12),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1481 94),(R Z5582 u60 60),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6955 u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3471,(R Z7793 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3997 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5040 u60 60) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1706,Z5740,Z1706,Z1706⟩,⟨(R (R Z2634 u52 52) u179 179),Z7162,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z331 71),Z4440,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5345,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1857,Z6743,Z1857,Z1857⟩,⟨Z2852,Z7416,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z523 107),(R Z4784 u12 12),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u94 Z1319 94),Z5470,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2045,Z6857,Z2045,Z2045⟩,⟨Z3255,(R (R Z7648 u28 28) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z758,(R Z4889 u12 12),Z758,Z758⟩,⟨Z1556,Z5613,Z1556,Z1556⟩,⟨(R u107 Z2235 107),(R Z7005 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z808 u78 78),(R Z4947 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1589,Z5656,Z1589,Z1589⟩,⟨(R u111 (R u107 Z2433 107) 111),Z7067,(R u111 (R u107 Z2433 107) 111),(R u111 (R u107 Z2433 107) 111)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4094 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5245 u60 60),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1750,Z5818,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7251 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4588,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1186,Z5391,Z1186,Z1186⟩,⟨Z1921,Z6772,Z1921,Z1921⟩,⟨Z2888,(R Z7491 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z596 u108 108),(R Z4810 u12 12),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1391,Z5514,Z1391,Z1391⟩,⟨Z2072,Z6892,Z2072,Z2072⟩,⟨Z3375,Z7712,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4978 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5684,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u111 Z2489 111),Z7099,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z271,(R Z4246 u60 60),Z271,Z271⟩,⟨Z1064,(R Z5290 u60 60),Z1064,Z1064⟩,⟨Z1788,(R Z5855 u60 60),Z1788,Z1788⟩,⟨Z2719,Z7298,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z430 65),(R Z4702 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z5421,Z1224,Z1224⟩,⟨(R Z1973 u118 118),(R Z6802 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7557 u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4836 u12 12) u60 60),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u84 Z1438 84),Z5544,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2102 57),Z6924,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3424,(R Z7762 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3973 u12 12) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R (R Z5000 u60 60) u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1663 1),(R Z5703 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,(R Z7132 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z318 71),Z4403,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z5327,Z1103,Z1103⟩,⟨Z1829,Z6724,Z1829,Z1829⟩,⟨Z2827,(R (R Z7358 u28 28) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4743 u12 12) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1274 121),Z5448,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6840 u28 28),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7604,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4864 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1490,Z5588,Z1490,Z1490⟩,⟨Z2171,(R Z6972 u28 28),Z2171,Z2171⟩,⟨Z3491,Z7802,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4012 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5052 u60 60) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1720,(R Z5750 u60 60),Z1720,Z1720⟩,⟨(R u116 Z2643 116),(R Z7178 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4464 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5350 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1871,Z6749,Z1871,Z1871⟩,⟨Z2856,Z7437,Z2856,Z2856⟩⟩,⟨⟨Z531,(R Z4789 u12 12),Z531,Z531⟩,⟨(R Z1338 u122 122),Z5482,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2050,Z6863,Z2050,Z2050⟩,⟨Z3317,Z7660,Z3317,Z3317⟩⟩,⟨⟨Z778,(R (R Z4896 u12 12) u60 60),Z778,Z778⟩,⟨Z1562,Z5625,Z1562,Z1562⟩,⟨(R (R (R Z2266 u12 12) u43 43) u60 60),(R Z7018 u108 108),(R (R (R Z2266 u12 12) u43 43) u60 60),(R (R (R Z2266 u12 12) u43 43) u60 60)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4952 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,Z5660,Z1594,Z1594⟩,⟨(R u111 (R u107 Z2438 107) 111),(R Z7072 u28 28),(R u111 (R u107 Z2438 107) 111),(R u111 (R u107 Z2438 107) 111)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4114 u60 60) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5252,Z1023,Z1023⟩,⟨Z1756,(R Z5826 u60 60),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7261 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z386,(R Z4644 u60 60),Z386,Z386⟩,⟨(R Z1203 u20 20),Z5396,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1928,Z6785,Z1928,Z1928⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7508 u108 108),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z603,(R Z4814 u12 12),Z603,Z603⟩,⟨(R u84 Z1422 84),(R Z5519 u60 60),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2076,Z6896,Z2076,Z2076⟩,⟨Z3382,(R Z7733 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z4984 u78 78),Z882,Z882⟩,⟨(R u94 Z1633 94),(R Z5691 u60 60),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u57 Z2512 57),(R Z7108 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4263,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1073,(R Z5305 u60 60),Z1073,Z1073⟩,⟨(R u107 Z1793 107),(R Z5864 u60 60),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7308,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z446,(R Z4716 u60 60),Z446,Z446⟩,⟨Z1228,Z5426,Z1228,Z1228⟩,⟨Z1977,Z6810,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z7581,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,(R Z4841 u12 12),Z657,Z657⟩,⟨Z1447,Z5550,Z1447,Z1447⟩,⟨(R u121 Z2119 121),Z6934,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,Z7771,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3982 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R (R Z5019 u60 60) u78 78),Z917,Z917⟩,⟨(R u65 Z1692 65),(R Z5707 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7145,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4415 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1110 94),Z5333,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z1839 u52 52) u164 164),Z6733,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨Z2832,Z7369,Z2832,Z2832⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4748 u12 12) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1280 121),Z5453,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z6844 u28 28) u108 108),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7613,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4877 u12 12),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5595,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6982 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3501,(R Z7823 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,(R Z4028 u12 12),Z141,Z141⟩,⟨(R u84 Z998 84),Z5201,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1729,Z5768,Z1729,Z1729⟩,⟨(R u116 Z2647 116),Z7195,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4475,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5355,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1894,Z6756,Z1894,Z1894⟩,⟨Z2863,(R Z7448 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z573,(R Z4794 u12 12),Z573,Z573⟩,⟨Z1359,(R Z5492 u60 60),Z1359,Z1359⟩,⟨Z2055,(R Z6870 u108 108),Z2055,Z2055⟩,⟨Z3322,(R Z7669 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4901 u12 12) u60 60),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1571,(R Z5630 u60 60),Z1571,Z1571⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z7047,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4956 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1600,Z5667,Z1600,Z1600⟩,⟨(R u111 (R u107 Z2446 107) 111),Z7076,(R u111 (R u107 Z2446 107) 111),(R u111 (R u107 Z2446 107) 111)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4190,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5266 u60 60),Z1044,Z1044⟩,⟨Z1760,(R Z5833 u60 60),Z1760,Z1760⟩,⟨(R u116 Z2706 116),(R Z7274 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4665 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R Z5406 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6789 u108 108),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2923 116),(R Z7526 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z620,(R (R Z4824 u12 12) u60 60),Z620,Z620⟩,⟨Z1426,Z5526,Z1426,Z1426⟩,⟨Z2080,(R Z6907 u28 28),Z2080,Z2080⟩,⟨Z3388,(R Z7740 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R Z4991 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1638,Z5695,Z1638,Z1638⟩,⟨(R u121 Z2538 121),Z7120,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4306 u60 60),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1077,Z5313,Z1077,Z1077⟩,⟨Z1814,(R Z5871 u60 60),Z1814,Z1814⟩,⟨Z2764,Z7325,Z2764,Z2764⟩⟩,⟨⟨(R Z464 u12 12),(R Z4732 u60 60),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1242 57),Z5433,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1990 7),(R Z6819 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z7590 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4846 u12 12),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5575 u60 60),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2126 121),Z6939,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,(R Z7778 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3988 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R Z5033 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1700 65),Z5716,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7153,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z4429,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),Z5340,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u116 Z1850 116),(R Z6738 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2839,Z7378,Z2839,Z2839⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4772 u12 12),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5463,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2038,Z6851,Z2038,Z2038⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7633 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4884 u12 12),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z5609,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R u107 Z2230 107),(R Z6996 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4042 u12 12) u60 60),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5214,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1735,Z5773,Z1735,Z1735⟩,⟨Z2655,(R Z7217 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z343 7),(R Z4508 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z5361 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1899,Z6764,Z1899,Z1899⟩,⟨Z2869,(R Z7457 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z578,(R Z4798 u12 12),Z578,Z578⟩,⟨Z1370,Z5502,Z1370,Z1370⟩,⟨Z2061,Z6884,Z2061,Z2061⟩,⟨Z3351,(R (R Z7693 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z794,(R Z4929 u78 78),Z794,Z794⟩,⟨Z1579,Z5642,Z1579,Z1579⟩,⟨(R u111 Z2332 111),Z7055,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u78 78),(R Z4940 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1585,(R Z5652 u60 60),Z1585,Z1585⟩,⟨(R u111 Z2429 111),Z7060,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4071 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1010 84),Z5234,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1744,(R Z5786 u60 60),Z1744,Z1744⟩,⟨(R u116 Z2693 116),Z7241,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4582 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),Z5379,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1914,(R Z6769 u28 28),Z1914,Z1914⟩,⟨Z2876,Z7469,Z2876,Z2876⟩⟩,⟨⟨Z593,(R Z4805 u12 12),Z593,Z593⟩,⟨Z1388,Z5510,Z1388,Z1388⟩,⟨Z2069,Z6889,Z2069,Z2069⟩,⟨Z3359,Z7704,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4967 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1605,Z5681,Z1605,Z1605⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z7095,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩⟩,⟨⟨Z268,Z4238,Z268,Z268⟩,⟨Z1056,Z5286,Z1056,Z1056⟩,⟨Z1765,(R Z5848 u60 60),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7295,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4686 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),Z5418,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z7538,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4832 u12 12),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u84 Z1434 84),Z5531,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2091 57),Z6920,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3417,(R (R Z7750 u28 28) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3927,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R Z4997 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1649,(R Z5700 u60 60),Z1649,Z1649⟩,⟨(R u121 Z2548 121),(R Z7129 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4362 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5324,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1823,Z6716,Z1823,Z1823⟩,⟨(R Z2771 u125 125),(R Z7355 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z481,(R (R Z4738 u12 12) u78 78),Z481,Z481⟩,⟨(R u121 Z1268 121),Z5444,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6833,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7597,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4861 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,(R Z5584 u60 60),Z1484,Z1484⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6961 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3472,Z7797,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4002 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R Z5044 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1712,(R Z5741 u60 60),Z1712,Z1712⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7163 u108 108),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z332 71),Z4441,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5346,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u116 Z1860 116),(R Z6744 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2853,Z7418,Z2853,Z2853⟩⟩,⟨⟨Z525,(R Z4785 u12 12),Z525,Z525⟩,⟨(R u94 Z1320 94),(R Z5471 u60 60),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2046,Z6858,Z2046,Z2046⟩,⟨(R u111 Z3256 111),Z7652,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z761,(R Z4891 u12 12),Z761,Z761⟩,⟨Z1557,Z5614,Z1557,Z1557⟩,⟨(R (R u107 Z2239 107) u108 108),Z7008,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z809,(R Z4949 u78 78),Z809,Z809⟩,⟨Z1590,Z5657,Z1590,Z1590⟩,⟨(R u111 (R u107 Z2434 107) 111),Z7069,(R u111 (R u107 Z2434 107) 111),(R u111 (R u107 Z2434 107) 111)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4103 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5247,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1751,Z5820,Z1751,Z1751⟩,⟨(R u116 Z2697 116),(R Z7252 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4631,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1191,Z5392,Z1191,Z1191⟩,⟨Z1923,Z6774,Z1923,Z1923⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7494,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4811 u12 12) u60 60),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1392,Z5515,Z1392,Z1392⟩,⟨Z2073,Z6893,Z2073,Z2073⟩,⟨Z3376,Z7713,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z4979 u78 78),Z859,Z859⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5685 u60 60),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7101,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z272,(R Z4248 u60 60),Z272,Z272⟩,⟨Z1067,(R Z5296 u60 60),Z1067,Z1067⟩,⟨(R Z1789 u43 43),(R Z5858 u60 60),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2735,Z7299,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z431 65),(R Z4703 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),Z5423,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6805,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z651,(R Z4837 u12 12),Z651,Z651⟩,⟨Z1439,Z5545,Z1439,Z1439⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6925,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3425,(R (R Z7765 u28 28) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3974 u12 12) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,(R Z5002 u78 78),Z909,Z909⟩,⟨(R u1 Z1666 1),Z5704,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R (R Z7133 u28 28) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),Z4408,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5328,Z1105,Z1105⟩,⟨Z1831,Z6725,Z1831,Z1831⟩,⟨Z2828,(R Z7361 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4744 u12 12) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1276 121),Z5449,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),(R Z6841 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),Z7605,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4865 u12 12),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z5590,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6975,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3495,(R Z7808 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4018 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,(R (R Z5054 u60 60) u78 78),Z956,Z956⟩,⟨Z1723,(R Z5752 u60 60),Z1723,Z1723⟩,⟨(R u116 Z2644 116),Z7179,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4469,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5351,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1879,Z6750,Z1879,Z1879⟩,⟨Z2859,(R Z7444 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z535 107),(R Z4791 u12 12),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1341,Z5483,Z1341,Z1341⟩,⟨Z2052,Z6864,Z2052,Z2052⟩,⟨Z3318,(R Z7663 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z779 u12 12),(R Z4897 u12 12),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1564,Z5626,Z1564,Z1564⟩,⟨(R (R (R Z2267 u12 12) u43 43) u60 60),Z7037,(R (R (R Z2267 u12 12) u43 43) u60 60),(R (R (R Z2267 u12 12) u43 43) u60 60)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4953 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1595,(R Z5661 u60 60),Z1595,Z1595⟩,⟨(R u111 (R u107 Z2439 107) 111),Z7073,(R u111 (R u107 Z2439 107) 111),(R u111 (R u107 Z2439 107) 111)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4115 u60 60) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,Z5253,Z1032,Z1032⟩,⟨Z1757,Z5827,Z1757,Z1757⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7265,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z387,Z4648,Z387,Z387⟩,⟨(R Z1205 u20 20),Z5400,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1931,Z6786,Z1931,Z1931⟩,⟨(R u116 Z2910 116),Z7515,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z609,(R Z4816 u12 12),Z609,Z609⟩,⟨Z1423,Z5520,Z1423,Z1423⟩,⟨Z2077,(R Z6897 u108 108),Z2077,Z2077⟩,⟨Z3384,(R Z7734 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z884,(R Z4986 u78 78),Z884,Z884⟩,⟨(R u94 Z1634 94),Z5692,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u57 Z2515 57),Z7110,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4295,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1074,(R Z5308 u60 60),Z1074,Z1074⟩,⟨(R u107 Z1799 107),(R Z5866 u60 60),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2757,Z7309,Z2757,Z2757⟩⟩,⟨⟨Z459,(R Z4722 u60 60),Z459,Z459⟩,⟨Z1232,(R Z5429 u60 60),Z1232,Z1232⟩,⟨(R u7 Z1981 7),Z6811,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z7584 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,(R Z4842 u12 12),Z663,Z663⟩,⟨Z1461,Z5563,Z1461,Z1461⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6936 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3441,(R Z7772 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3983 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,(R Z5020 u78 78),Z928,Z928⟩,⟨(R u65 Z1694 65),Z5709,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7146,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4416 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,Z5337,Z1114,Z1114⟩,⟨Z1845,Z6734,Z1845,Z1845⟩,⟨Z2836,Z7370,Z2836,Z2836⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4749 u12 12) u60 60) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1282,Z5454,Z1282,Z1282⟩,⟨Z2030,(R Z6847 u28 28),Z2030,Z2030⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7614 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4880 u12 12),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5596 u60 60),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6985,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3503,Z7826,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4030 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5206 u60 60),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1731,Z5769,Z1731,Z1731⟩,⟨(R u116 Z2649 116),(R Z7198 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4487,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5356,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1895,Z6757,Z1895,Z1895⟩,⟨Z2864,(R (R Z7449 u28 28) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z574,(R Z4795 u12 12),Z574,Z574⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5497 u60 60),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2057,(R Z6874 u108 108),Z2057,Z2057⟩,⟨Z3325,(R Z7688 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z784 u12 12),(R Z4902 u12 12),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1574,Z5631,Z1574,Z1574⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z7052,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z4958 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1601,Z5668,Z1601,Z1601⟩,⟨(R u111 Z2451 111),(R Z7078 u108 108),(R u111 Z2451 111),(R u111 Z2451 111)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4194,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5270,Z1046,Z1046⟩,⟨Z1761,(R Z5835 u60 60),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7283 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4666 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R Z5410 u60 60),Z1212,Z1212⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6793,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7531,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z621,(R Z4825 u12 12),Z621,Z621⟩,⟨(R u84 Z1428 84),Z5527,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2081,Z6910,Z2081,Z2081⟩,⟨Z3390,(R Z7741 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),(R Z4992 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1640,(R Z5696 u60 60),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z7122,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4307 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5314,Z1079,Z1079⟩,⟨Z1818,(R Z5872 u60 60),Z1818,Z1818⟩,⟨(R (R Z2766 u118 118) u125 125),Z7336,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z469,(R (R Z4734 u12 12) u78 78),Z469,Z469⟩,⟨(R u57 Z1244 57),Z5435,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1993 7),Z6822,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R Z7591 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4847 u12 12) u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1475 94),Z5576,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u121 Z2128 121),Z6940,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3449,Z7781,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3992 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z941 u20 20),(R (R Z5034 u60 60) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5730 u60 60),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z7154 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z4430,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z5341,Z1129,Z1129⟩,⟨Z1851,Z6740,Z1851,Z1851⟩,⟨Z2848,(R Z7379 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4774 u12 12),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5465,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2041,(R Z6852 u108 108),Z2041,Z2041⟩,⟨(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),Z7636,(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4885 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R u111 (R u107 Z2232 107) 111),(R (R Z6997 u28 28) u108 108),(R u111 (R u107 Z2232 107) 111),(R u111 (R u107 Z2232 107) 111)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4044 u12 12) u60 60),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5220 u60 60),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1737,Z5776,Z1737,Z1737⟩,⟨Z2656,Z7220,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z344 7),Z4535,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5362,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1900,Z6765,Z1900,Z1900⟩,⟨Z2872,Z7461,Z2872,Z2872⟩⟩,⟨⟨Z580,(R Z4799 u12 12),Z580,Z580⟩,⟨Z1372,(R Z5504 u60 60),Z1372,Z1372⟩,⟨Z2062,Z6885,Z2062,Z2062⟩,⟨Z3352,Z7697,Z3352,Z3352⟩⟩,⟨⟨Z801,(R (R Z4935 u60 60) u78 78),Z801,Z801⟩,⟨Z1580,(R Z5645 u60 60),Z1580,Z1580⟩,⟨(R u111 Z2334 111),Z7056,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35824 ok35824)
