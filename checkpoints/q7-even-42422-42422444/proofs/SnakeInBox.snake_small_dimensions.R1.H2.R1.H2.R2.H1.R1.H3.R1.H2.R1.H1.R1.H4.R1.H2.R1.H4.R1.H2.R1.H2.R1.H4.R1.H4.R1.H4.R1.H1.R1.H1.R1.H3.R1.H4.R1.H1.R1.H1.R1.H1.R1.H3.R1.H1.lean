import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s24892 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659287601196) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1130507971886301232) (lf 15235113123) (lf 15235113123)) (lf 1486246156383641666) (lf 1859763)) (node (node (lf 1433745) (lf 119859653066816) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 7010456383720266088468) (lf 97318390292645) (lf 97318390292645)) (lf 981902380672499858) (lf 3260685)) (node (node (lf 10256777044239291965458) (lf 136354475212896) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 819754100241744018) (lf 1008928926708973774) (lf 3342661)) (node (node (lf 103914654638229) (lf 1130514567211335702) (lf 103914654638229) (lf 103914654638229)) (lf 12953575601) (lf 1630363545429098538) (lf 119856968712216))) (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 1130534361105285182) (lf 15369281669) (lf 15369281669)) (lf 114362766885004) (lf 16577650871)) (node (node (lf 5436219409) (lf 119860189937736) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 118757591285786) (lf 3154468903) (lf 3154468903)) (lf 66526963769431) (lf 3195163)) (node (node (lf 48929945346057) (lf 1130493675550572552) (lf 48929945346057) (lf 48929945346057)) (lf 11437512784544503578646) (lf 123710025179297) (lf 3277151)) (node (node (lf 6375596055) (lf 1130522264061280282) (lf 6375596055) (lf 6375596055)) (lf 15235326147) (lf 1941677) (lf 128653061865496))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652258) (lf 16845979722) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14966989007) (lf 1153058959936815292)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 114360350015526) (lf 1450033) (lf 1450033)) (lf 1117015867454570696) (lf 3162411)) (node (node (lf 10805780617) (lf 1130493675819008012) (lf 10805780617) (lf 10805780617)) (lf 4228276267) (lf 15369789635) (lf 3539313)) (node (node (lf 53330676293661) (lf 1130534359092019232) (lf 53330676293661) (lf 53330676293661)) (lf 56630151028807) (lf 1080995317913796814) (lf 105563585773596))) (node (node (node (lf 1206988891270283277) (lf 109964048269376) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 10994736874783114616866) (lf 93467615510536) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15101206729) (lf 3318163)) (node (node (lf 10182728842672787832836) (lf 8634112172065223917654) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174686381) (lf 8781587032269226901566) (lf 16174686381) (lf 16174686381)) (lf 1126021967331803290) (lf 3424567)) (node (node (lf 119857237680274) (lf 1130496974890811412) (lf 119857237680274) (lf 119857237680274)) (lf 4362592287) (lf 1099008066820014244) (lf 8486204919017992585240)) (node (node (lf 123708011454609) (lf 1130514568285077542) (lf 123708011454609) (lf 123708011454609)) (lf 48933703852101) (lf 1153054011597390000) (lf 98967589650476)))) (node (node (node (node (lf 548883) (lf 125355869110316) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1130517867491098672) (lf 55528894341157) (lf 55528894341157)) (lf 15772278987) (lf 2007269)) (node (node (lf 1695919) (lf 8634112159970596012096) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 7969849205141493235732) (lf 97318390243469) (lf 97318390243469)) (lf 48934106488855) (lf 3211535)) (node (node (lf 118209782161559) (lf 8855491124144743727206) (lf 118209782161559) (lf 118209782161559)) (lf 169328347742228) (lf 1004422578034032798) (lf 3293511)) (node (node (lf 846764701413228692) (lf 16845553686) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115557105825) (lf 9224444023324234498218) (lf 128653061865496))) (node (node (node (lf 2483134469) (lf 136351522422836) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 1130525565414785092) (lf 1368103) (lf 1368103)) (lf 1695823) (lf 25233924214)) (node (node (lf 14026940557) (lf 125358687682646) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 7674701306558673305632) (lf 7449468967) (lf 7449468967)) (lf 66526426882073) (lf 3211553)) (node (node (lf 84122774184073) (lf 1130507969201946632) (lf 84122774184073) (lf 84122774184073)) (lf 9076653868811560468630) (lf 141302345441441) (lf 3457381)) (node (node (lf 12819112095) (lf 1130493677161185312) (lf 12819112095) (lf 12819112095)) (lf 1613893) (lf 62129856929839) (lf 94568469331996))) (node (node (node (lf 9740205143287027277828) (lf 8043744286519220420662) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1368201) (lf 16846028880) (lf 1368201) (lf 1368201)) (lf 16040845519) (lf 17248952545)) (node (node (lf 12013707411) (lf 1835104) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 104465013653546) (lf 62125695672337) (lf 62125695672337)) (lf 1117015867454455960) (lf 3391789)) (node (node (lf 7969714099905612644488) (lf 1130507969470382092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 172627486654490) (lf 15504007331) (lf 3375481)) (node (node (lf 87046200935750735069642768) (lf 1130507971080994852) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12027664488512367419458) (lf 1076488969238724782) (lf 119857237147676))) (node (node (node (lf 11611021453) (lf 125357211287616) (lf 11611021453) (lf 11611021453)) (node (lf 129204361715875) (lf 8781505937789120135176) (lf 129204361715875) (lf 129204361715875)) (lf 16174948497) (lf 3482023)) (node (node (lf 99516339658901) (lf 8486511200076538052698) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686353) (lf 13153910852) (lf 16174686353) (lf 16174686353)) (lf 794653) (lf 3440955)) (node (node (lf 18143888236557) (lf 1130514567077117972) (lf 18143888236557) (lf 18143888236557)) (lf 4228309023) (lf 13208400242012121219142) (lf 9150359763266782461976)) (node (node (lf 8265006124671624741008) (lf 16845684774) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 114912455598217) (lf 1666396739890462770) (lf 105564659515436)))) (node (node (node (node (lf 1335429) (lf 136350985551916) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 1130534360165761072) (lf 12148056227) (lf 12148056227)) (lf 129207314800843) (lf 8121147479)) (node (node (lf 2214731789) (lf 131954281152576) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 87970996813846) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1108007568621101266) (lf 3326223)) (node (node (lf 963870386017198226) (lf 131957099724906) (lf 963870386017198226) (lf 963870386017198226)) (lf 12685058197) (lf 53332690018337) (lf 3244363)) (node (node (lf 1302559) (lf 1130494776270176282) (lf 1302559) (lf 1302559)) (lf 9445602264933595480224) (lf 15906726117) (lf 8412679151501408124952))) (node (node (node (lf 9463472261) (lf 105565330604086) (lf 9463472261) (lf 9463472261)) (node (lf 1324114369164197927) (lf 138002668585030) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 7449747535) (lf 2056427)) (node (node (lf 14027071633) (lf 136353804124246) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 114359947362336) (lf 12819243183) (lf 12819243183)) (lf 66526426767385) (lf 3195173)) (node (node (lf 10805780631) (lf 1130522262853320712) (lf 10805780631) (lf 10805780631)) (lf 2039991) (lf 1153045214162190496) (lf 3391851)) (node (node (lf 14966579355) (lf 1130507970812559392) (lf 14966579355) (lf 14966579355)) (lf 125907571876035) (lf 13503521126143666798638) (lf 98966515908636))) (node (node (node (lf 10268844169) (lf 119858981978166) (lf 10268844169) (lf 10268844169)) (node (lf 1450121) (lf 16846143582) (lf 1450121) (lf 1450121)) (lf 62128917192777) (lf 3162371)) (node (node (lf 14161207443) (lf 131957099724906) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 104465416306736) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6107586587) (lf 3260721)) (node (node (lf 6107160603) (lf 1130525561656688652) (lf 6107160603) (lf 6107160603)) (lf 12953559197) (lf 1876069) (lf 3473785)) (node (node (lf 106113677910173) (lf 1130525563267301412) (lf 106113677910173) (lf 106113677910173)) (lf 12027736550504854511682) (lf 202317723713584) (lf 1277980))) (node (node (node (lf 11611119757) (lf 136352327729216) (lf 11611119757) (lf 11611119757)) (node (lf 128654538793122) (lf 118756383326216) (lf 128654538793122) (lf 128654538793122)) (lf 5839151171) (lf 3211529)) (node (node (lf 810731505810817156) (lf 126458467762266) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 434227) (lf 999917870841004102) (lf 434227) (lf 434227)) (lf 12913153249393756454942) (lf 3350935)) (node (node (lf 18143888187405) (lf 1130488178931875862) (lf 18143888187405) (lf 18143888187405)) (lf 105565935485086) (lf 1108016365720846502) (lf 100065759117336)) (node (node (lf 2885984291) (lf 1130511270018580522) (lf 2885984291) (lf 2885984291)) (lf 114362699776136) (lf 2056439) (lf 109962706092076)))) (node (node (node (node (lf 1597603) (lf 105565196386356) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 1130517868430622782) (lf 11611185285) (lf 11611185285)) (lf 14027415693) (lf 16712130791)) (node (node (lf 3288473609) (lf 125357748158536) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 118757322850326) (lf 3288719403) (lf 3288719403)) (lf 1108007568621101206) (lf 3227927)) (node (node (lf 18143619768341) (lf 1130484879457419272) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 6510223393) (lf 3244369)) (node (node (lf 2080595991) (lf 1130511268944838682) (lf 2080595991) (lf 2080595991)) (lf 5570601027) (lf 1974509) (lf 123155503644696))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 138004682096710) (lf 12282355879) (lf 12282355879)) (lf 6375989319) (lf 2056381)) (node (node (lf 1543675923) (lf 131956025983066) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 118758262374436) (lf 16040452267) (lf 16040452267)) (lf 119311441666201) (lf 3211559)) (node (node (lf 88520954912905) (lf 1130484879725854732) (lf 88520954912905) (lf 88520954912905)) (lf 1581209) (lf 6778806339) (lf 3285391)) (node (node (lf 8191210140627843104918) (lf 1130517866417356832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125907571875973) (lf 132507192058063) (lf 100066027552796))) (node (node (node (lf 1155085) (lf 126456051843126) (lf 1155085) (lf 1155085)) (node (lf 58827026571307) (lf 82472499068936) (lf 58827026571307) (lf 58827026571307)) (lf 101553901350691461298454544) (lf 3227907)) (node (node (lf 1220629) (lf 1966192) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 12751257662) (lf 16174686383) (lf 16174686383)) (lf 122610245066907) (lf 3424565)) (node (node (lf 120407194837147) (lf 1130488178797658132) (lf 120407194837147) (lf 120407194837147)) (lf 864795044384964764) (lf 125909316706469) (lf 3416479)) (node (node (lf 106113677893777) (lf 1130500274633703462) (lf 106113677893777) (lf 106113677893777)) (lf 40136939708425) (lf 1153054011731837104) (lf 8855473069064303984668))) (node (node (node (lf 385055) (lf 8486466149786613104704) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 7010528436916257636364) (lf 24741897609229) (lf 24741897609229)) (lf 14430134467) (lf 3326217)) (node (node (lf 47832447049751) (lf 136354072559706) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 118761215164496) (lf 12148170915) (lf 12148170915)) (lf 123710025162959) (lf 3473729)) (node (node (lf 103914654638235) (lf 1130496975025029142) (lf 103914654638235) (lf 103914654638235)) (lf 35738356162593) (lf 1108016365720846502) (lf 105563317338136)) (node (node (lf 11476983971) (lf 1130522265135022122) (lf 11476983971) (lf 11476983971)) (lf 1663051) (lf 2056419) (lf 125355869110316))))) (node (node (node (node (node (lf 286725) (lf 8634058105779951190060) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1130511270421233712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1486246157188972619) (lf 1728691)) (node (node (lf 1695889) (lf 123158187999296) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 7010483405318030360596) (lf 97318390292621) (lf 97318390292621)) (lf 1761367) (lf 3293453)) (node (node (lf 87421443301523) (lf 128658162139236) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 1008928926708973726) (lf 3162439)) (node (node (lf 103914654638221) (lf 1130517865746268182) (lf 103914654638221) (lf 103914654638221)) (lf 12953575585) (lf 1630361895557480490) (lf 123155503644696))) (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 138001863196740) (lf 125906229502117) (lf 125906229502117)) (lf 129756332376204) (lf 1117028512710705334)) (node (node (lf 9731940489) (lf 126457259802696) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 91270202834976) (lf 4228243499) (lf 4228243499)) (lf 53332287348761) (lf 3244315)) (node (node (lf 18143619751945) (lf 1130494775062216712) (lf 18143619751945) (lf 18143619751945)) (lf 12819292327) (lf 123710025113761) (lf 3318163)) (node (node (lf 6375858207) (lf 1130525562596212762) (lf 6375858207) (lf 6375858207)) (lf 14161633475) (lf 1957999) (lf 9150666008041444212760))) (node (node (node (lf 7231862348606289805445) (lf 128655075131446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 1130534361910591562) (lf 11879637157) (lf 11879637157)) (lf 16040730831) (lf 17249018097)) (node (node (lf 5570256915) (lf 128657893703776) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446959) (lf 118758396592166) (lf 62126769446959) (lf 62126769446959)) (lf 1008925627905540248) (lf 3195179)) (node (node (lf 119307817394313) (lf 1130494775330652172) (lf 119307817394313) (lf 119307817394313)) (lf 4228210715) (lf 15369789603) (lf 3359091)) (node (node (lf 35736342700049) (lf 1130494776941264932) (lf 35736342700049) (lf 35736342700049)) (lf 56630687899719) (lf 1080995317913796782) (lf 109961632350236))) (node (node (node (lf 1206988891270258692) (lf 117660629778496) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 96218878664867) (lf 96766150443016) (lf 96218878664867) (lf 96218878664867)) (lf 16174948553) (lf 3326211)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 118760007204926) (lf 132504104607917) (lf 132504104607917)) (lf 1126020317460381850) (lf 3522871)) (node (node (lf 119857371898002) (lf 1130500273425743892) (lf 119857371898002) (lf 119857371898002)) (lf 35738356211759) (lf 1892455) (lf 9150287705672744402968)) (node (node (lf 7084274890716363292816) (lf 1130517866820010022) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 44535120437257) (lf 974947) (lf 100067101294636)))) (node (node (node (node (lf 548899) (lf 126455380754476) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 1130522265537675312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14698504387) (lf 2007221)) (node (node (lf 113261375897744) (lf 126456722931776) (lf 113261375897744) (lf 113261375897744)) (node (lf 6936768500368374268044) (lf 104463537258516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 52232641372183) (lf 3244303)) (node (node (lf 118209782145171) (lf 128658296356966) (lf 118209782145171) (lf 118209782145171)) (lf 12685058227) (lf 1843297) (lf 3342663)) (node (node (lf 846764701413228684) (lf 1130534358420930582) (lf 846764701413228684) (lf 846764701413228684)) (lf 12953460897) (lf 9224444023324234301610) (lf 131951596797976))) (node (node (node (lf 2483200005) (lf 1474612) (lf 2483200005) (lf 2483200005)) (node (lf 1324087980348203042) (lf 16845930564) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 5436465227) (lf 206716307161176)) (node (node (lf 10805715081) (lf 126458199326806) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 104464342564896) (lf 7449600047) (lf 7449600047)) (lf 66526963769417) (lf 3244321)) (node (node (lf 10268893333) (lf 137997836664840) (lf 10268893333) (lf 10268893333)) (lf 1499317) (lf 1153045214564909264) (lf 3539301)) (node (node (lf 14966595743) (lf 1130494776672829472) (lf 14966595743) (lf 14966595743)) (lf 55530236715075) (lf 62129856897103) (lf 7895981168451274506268))) (node (node (node (lf 1188989885118226436) (lf 8486466144289054965814) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1450149) (lf 1130534362313244752) (lf 1450149) (lf 1450149)) (lf 1071978771065200842) (lf 17248952513)) (node (node (lf 14161191059) (lf 128658162139236) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 114360618450986) (lf 62126769446929) (lf 62126769446929)) (lf 1794139) (lf 3178801)) (node (node (lf 1269787) (lf 137998105100300) (lf 1269787) (lf 1269787)) (lf 172626681348122) (lf 15772442819) (lf 3408249)) (node (node (lf 87046201075363972919820304) (lf 1130511269615927332) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12027736546106405347394) (lf 1974385) (lf 123155772080156))) (node (node (node (lf 95118293049477) (lf 126456722931776) (lf 95118293049477) (lf 95118293049477)) (node (lf 95669055742114) (lf 107761266884616) (lf 95669055742114) (lf 95669055742114)) (lf 132506252353681) (lf 3547567)) (node (node (lf 99516339626117) (lf 123159932829786) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 114362363281476) (lf 132504104607889) (lf 132504104607889)) (lf 191321466421276) (lf 3473723)) (node (node (lf 2214830107) (lf 1130517865612050452) (lf 2214830107) (lf 2214830107)) (lf 11732417495893667069982) (lf 131407143526567) (lf 94568200896536)) (node (node (lf 8265006124671490523280) (lf 1130534359494672422) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 119310502109321) (lf 2056437) (lf 8043645201829859950636)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 1130511271360757822) (lf 15369281699) (lf 15369281699)) (lf 129207314768067) (lf 8121147447)) (node (node (lf 3288473613) (lf 136352327729216) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 104463671476246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 999917878962176150) (lf 3195157)) (node (node (lf 963870386419859607) (lf 136355146301546) (lf 963870386419859607) (lf 963870386419859607)) (lf 12148056213) (lf 53332689952801) (lf 3293515)) (node (node (lf 2214846491) (lf 1130496975293464602) (lf 2214846491) (lf 2214846491)) (lf 1597507) (lf 1941739) (lf 8634040080386325397528))) (node (node (node (lf 10000343173) (lf 7896071254737473241142) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 138003205521478) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 5302214727) (lf 2056411)) (node (node (lf 14027202705) (lf 1753174) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 118757993938976) (lf 16040468655) (lf 16040468655)) (lf 123709622509769) (lf 3227941)) (node (node (lf 119307817394327) (lf 1130525561388253192) (lf 119307817394327) (lf 119307817394327)) (lf 1581237) (lf 1859683) (lf 3441003)) (node (node (lf 12819095703) (lf 1130511269347491872) (lf 12819095703) (lf 12819095703)) (lf 15369543875) (lf 132507192090855) (lf 98966515908636))) (node (node (node (lf 13490069641) (lf 123157516910646) (lf 13490069641) (lf 13490069641)) (node (lf 96768164659336) (lf 1130534363252768862) (lf 96768164659336) (lf 96768164659336)) (lf 12396644407632502259728) (lf 3187075)) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 118759067680816) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 6107521051) (lf 3309873)) (node (node (lf 6107127827) (lf 16845471756) (lf 6107127827) (lf 6107127827)) (lf 12685058221) (lf 195719848542276) (lf 3539321)) (node (node (lf 123705863954589) (lf 16845668388) (lf 123705863954589) (lf 123705863954589)) (lf 1646665) (lf 202317723467824) (lf 8043744272225569259548))) (node (node (node (lf 774704907479523460) (lf 1572928) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417261) (lf 7010429357724455305228) (lf 1417261) (lf 1417261)) (lf 5839151123) (lf 3227913)) (node (node (lf 1237015) (lf 8855491117547673960538) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 14496235590) (lf 3557187603) (lf 3557187603)) (lf 12913148743045081579550) (lf 3375425)) (node (node (lf 1946329101) (lf 1130491477466808342) (lf 1946329101) (lf 1946329101)) (lf 864796144030826654) (lf 130857387704486) (lf 100065759117336)) (node (node (lf 2886000675) (lf 138000118366250) (lf 2886000675) (lf 2886000675)) (lf 118760746287240) (lf 2023651) (lf 117659287601196)))) (node (node (node (node (lf 106663500726404) (lf 109963242962996) (lf 106663500726404) (lf 106663500726404)) (node (lf 15369347237) (lf 1130522266477199422) (lf 15369347237) (lf 15369347237)) (lf 13624713357) (lf 16712130775)) (node (node (lf 5435957257) (lf 131954818023496) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 7010483408616565243930) (lf 3288719399) (lf 3288719399)) (lf 1108007568553951382) (lf 3277079)) (node (node (lf 13745439023113) (lf 1130485978969063432) (lf 13745439023113) (lf 13745439023113)) (lf 30239992635415) (lf 12986944728738332016672) (lf 3342673)) (node (node (lf 4228112411) (lf 137999044624410) (lf 4228112411) (lf 4228112411)) (lf 5033746499) (lf 16175177901) (lf 125354526933016))) (node (node (node (lf 13221601413) (lf 119858981978166) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 1130517869235929162) (lf 15503581351) (lf 15503581351)) (lf 7449731143) (lf 2105581)) (node (node (lf 1812111379) (lf 136354072559706) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 7969849215037097885734) (lf 12819226791) (lf 12819226791)) (lf 136904298930377) (lf 3227943)) (node (node (lf 10268876937) (lf 1130485979237498892) (lf 10268876937) (lf 10268876937)) (lf 2040001) (lf 7181492323) (lf 3309935)) (node (node (lf 1318945) (lf 1130522264463933472) (lf 1318945) (lf 1318945)) (lf 15369543813) (lf 132507192058031) (lf 7379562406379015110684))) (node (node (node (lf 9887652997286160605188) (lf 128655075131446) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7181017131) (lf 84671522357256) (lf 7181017131) (lf 7181017131)) (lf 12396716473473078722576) (lf 3252619)) (node (node (lf 29139004465171) (lf 2031736) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 7969903271426765963326) (lf 132504104607919) (lf 132504104607919)) (lf 122610245001371) (lf 3522869)) (node (node (lf 120407060603027) (lf 1130491477332590612) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 1099008066820260036) (lf 3383707)) (node (node (lf 123705863938193) (lf 1130507971215212582) (lf 123705863938193) (lf 123705863938193)) (lf 48933703852103) (lf 1085498367919390896) (lf 126454307012636))) (node (node (node (lf 647199) (lf 8855401031261475225664) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 96766418878476) (lf 26941055082509) (lf 26941055082509)) (lf 14430134419) (lf 3178765)) (node (node (lf 10256632915856673923090) (lf 125359358771296) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12148170899) (lf 122060286967896) (lf 12148170899) (lf 12148170899)) (lf 123710025162911) (lf 3522881)) (node (node (lf 86322065875085) (lf 1130500273559961622) (lf 86322065875085) (lf 86322065875085)) (lf 175926223028272) (lf 1925227) (lf 109961363914776)) (node (node (lf 12013854883) (lf 1130525563669954602) (lf 12013854883) (lf 12013854883)) (lf 58829979639883) (lf 2056403) (lf 131952938975276))))) (node (node (node (node (node (lf 548869) (lf 123156845821996) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 138000521019440) (lf 1351717) (lf 1351717)) (lf 12175328519692063694914) (lf 9224480056518695862450)) (node (node (lf 1433759) (lf 8486529200181396406336) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 7231979442191768993812) (lf 95119232770189) (lf 95119232770189)) (lf 52232775721031) (lf 3326221)) (node (node (lf 100615582834835) (lf 131956697071716) (lf 100615582834835) (lf 100615582834835)) (lf 169328347856932) (lf 1008928926708908190) (lf 3211591)) (node (node (lf 103914386137229) (lf 1130522263792844822) (lf 103914386137229) (lf 103914386137229)) (lf 106115691323553) (lf 131407411765419) (lf 125354526933016))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 1130517868833275972) (lf 125905692565637) (lf 125905692565637)) (lf 129755929673868) (lf 2039929)) (node (node (lf 10805715085) (lf 136352864600136) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 7010555469509138186272) (lf 7449468971) (lf 7449468971)) (lf 66526426882121) (lf 3277083)) (node (node (lf 48930482233353) (lf 1130496974085505032) (lf 48930482233353) (lf 48930482233353)) (lf 12819292311) (lf 141302345441489) (lf 3539297)) (node (node (lf 10805829787) (lf 16845586458) (lf 10805829787) (lf 10805829787)) (lf 15235375299) (lf 62129856929895) (lf 136349643374616))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (node (lf 1368229) (lf 1130522267685158992) (lf 1368229) (lf 1368229)) (lf 14966972619) (lf 17249018081)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 96768432144426) (lf 35737416605713) (lf 35737416605713)) (lf 1117015867454570648) (lf 3244331)) (node (node (lf 14563942553) (lf 1130496974353940492) (lf 14563942553) (lf 14563942553)) (lf 172627486720042) (lf 15772475619) (lf 3391859)) (node (node (lf 53330676293657) (lf 1130496975964553252) (lf 53330676293657) (lf 53330676293657)) (lf 56630687883331) (lf 1080995317913600174) (lf 8043681221830785957916))) (node (node (node (lf 9731940485) (lf 119859653066816) (lf 9731940485) (lf 9731940485)) (node (lf 129204361732267) (lf 7969849198544423469064) (lf 129204361732267) (lf 129204361732267)) (lf 14027399313) (lf 3350935)) (node (node (lf 99516339626131) (lf 131955757547606) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833297) (lf 8781650082664010203198) (lf 132503030833297) (lf 132503030833297)) (lf 794715) (lf 3359035)) (node (node (lf 1286173) (lf 1130507970007253012) (lf 1286173) (lf 1286173)) (lf 35738356211743) (lf 65428391780391) (lf 85772107743256)) (node (node (lf 8264866511433774596240) (lf 1130522264866586662) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 48933166948361) (lf 974899) (lf 8043600165833586163756)))) (node (node (node (node (lf 1161964990027153412) (lf 128654404042796) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 10773348923200854310916) (lf 1130525564072607792) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15772246211) (lf 2023543)) (node (node (lf 1187857) (lf 8855491103254022799424) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 8781505944386189901844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122610110882003) (lf 3260687)) (node (node (lf 819742003801809042) (lf 131956831289446) (lf 819742003801809042) (lf 819742003801809042)) (lf 12148170917) (lf 6510338129) (lf 3162443)) (node (node (lf 846763051944411276) (lf 1130491477735243802) (lf 846763051944411276) (lf 846763051944411276)) (lf 17248559265) (lf 9224435015574619766954) (lf 136349643374616))) (node (node (node (lf 4630683653) (lf 128654940913716) (lf 4630683653) (lf 4630683653)) (node (lf 1324114368627269666) (lf 1130534361507938372) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 5436465223) (lf 25233924184)) (node (node (lf 14026940553) (lf 128657222615126) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 8781505950983259668512) (lf 11879702699) (lf 11879702699)) (lf 53332287234073) (lf 3277089)) (node (node (lf 119307280507029) (lf 1130514566271811592) (lf 119307280507029) (lf 119307280507029)) (lf 1581239) (lf 1013431976446263456) (lf 3457383)) (node (node (lf 10671579287) (lf 1130496975696117792) (lf 10671579287) (lf 10671579287)) (lf 1459205866317692932) (lf 61030076833871) (lf 8855211860285916020764))) (node (node (node (lf 1188989885655154697) (lf 117659958689846) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879620745) (lf 16443441240) (lf 11879620745) (lf 11879620745)) (lf 1712209) (lf 17248821441)) (node (node (lf 10403111059) (lf 1867876) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 118758665027626) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6376087627) (lf 3211569)) (node (node (lf 50029725442067) (lf 1130514566540247052) (lf 50029725442067) (lf 50029725442067)) (lf 12953559221) (lf 15772442787) (lf 3424633)) (node (node (lf 87046201075363972919787536) (lf 137999715713060) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 12027736550504451858498) (lf 62129856716849) (lf 125354795368476))) (node (node (node (lf 10537246853) (lf 128655746220096) (lf 10537246853) (lf 10537246853)) (node (lf 128654538801323) (lf 9127378952) (lf 128654538801323) (lf 128654538801323)) (lf 8855446076609906933904) (lf 3383707)) (node (node (lf 6641530511650192507012) (lf 8634112174264247173210) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497320592) (lf 118760409858116) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1826911) (lf 3244351)) (node (node (lf 15944730714125) (lf 1130525562193559572) (lf 15944730714125) (lf 15944730714125)) (lf 105565935550638) (lf 135805726941351) (lf 98966247473176)) (node (node (lf 1335331) (lf 1130500274902138922) (lf 1335331) (lf 1335331)) (lf 119311039013001) (lf 2007267) (lf 8486367059599694495788)))) (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 138001460543550) (lf 125905692565667) (lf 125905692565667)) (lf 1053962173398212802) (lf 7986798647)) (node (node (lf 5435957261) (lf 117661166649416) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 10066903062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 9076798002144061571222) (lf 3277077)) (node (node (lf 963870386419851410) (lf 136355548954736) (lf 963870386419851410) (lf 963870386419851410)) (lf 103915996881045) (lf 6510288977) (lf 3178833)) (node (node (lf 2214846487) (lf 1130500273828397082) (lf 2214846487) (lf 2214846487)) (lf 4765294659) (lf 15906726061) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 105565330604086) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 138003608223814) (lf 12282290339) (lf 12282290339)) (lf 6375989323) (lf 2105595)) (node (node (lf 7674638256168252833928) (lf 123159932829786) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 104464611000356) (lf 11745452199) (lf 11745452199)) (lf 136904298930391) (lf 3260709)) (node (node (lf 10268893321) (lf 16845438984) (lf 10268893321) (lf 10268893321)) (lf 1482905) (lf 6913040483) (lf 3457387)) (node (node (lf 14966579351) (lf 137999447277600) (lf 14966579351) (lf 14966579351)) (lf 15369576645) (lf 132507192090831) (lf 100066027552796))) (node (node (node (lf 13490135177) (lf 125356540198966) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 16846274670) (lf 1400875) (lf 1400875)) (lf 12396716465226540187664) (lf 3195139)) (node (node (lf 14161240211) (lf 1917034) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333661712) (lf 107764890763326) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 52232909840411) (lf 3375413)) (node (node (lf 10404368998033204142098) (lf 1130534357749841932) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685058205) (lf 195719848542244) (lf 3187075)) (node (node (lf 88521223381137) (lf 1130534359360454692) (lf 88521223381137) (lf 88521223381137)) (lf 44535120453701) (lf 132507191877809) (lf 119857237147676))) (node (node (node (lf 253969) (lf 8265105220901695832128) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 7010456379322219577356) (lf 26941055131685) (lf 26941055131685)) (lf 12470404365078690807826) (lf 3260681)) (node (node (lf 47832447000599) (lf 128657491050586) (lf 47832447000599) (lf 47832447000599)) (node (lf 450611) (lf 114362765934666) (lf 450611) (lf 450611)) (lf 123710025195735) (lf 3408193)) (node (node (lf 88521223397525) (lf 1130493676490096662) (lf 88521223397525) (lf 88521223397525)) (lf 105015575691422) (lf 135255434215590) (lf 105563317338136)) (node (node (lf 11208532131) (lf 1130514568553513002) (lf 11208532131) (lf 11208532131)) (lf 118761216090248) (lf 2023635) (lf 119858310889516)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 1130525565012131902) (lf 12148056197) (lf 12148056197)) (lf 14027366541) (lf 16577781975)) (node (node (lf 3288604689) (lf 136352864600136) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 96767358402586) (lf 4228259887) (lf 4228259887)) (lf 1777753) (lf 3293463)) (node (node (lf 18143619768329) (lf 1130488177992351752) (lf 18143619768329) (lf 18143619768329)) (lf 34638307581975) (lf 123710025179345) (lf 3277139)) (node (node (lf 6375596059) (lf 1130514567479771162) (lf 6375596059) (lf 6375596059)) (lf 13624713411) (lf 1941733) (lf 8634112137980363456536))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 1130522267282505802) (lf 15503646887) (lf 15503646887)) (lf 7449862223) (lf 2105533)) (node (node (lf 5570207763) (lf 1785946) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 104464745218086) (lf 16040452263) (lf 16040452263)) (lf 123709622395033) (lf 3260711)) (node (node (lf 119307280490633) (lf 1130488178260787212) (lf 119307280490633) (lf 119307280490633)) (lf 2039961) (lf 15504023779) (lf 3457393)) (node (node (lf 35736342732825) (lf 1130525562998865952) (lf 35736342732825) (lf 35736342732825)) (lf 1026930679425286276) (lf 131407411994831) (lf 105563585773596))) (node (node (node (lf 1206980094371930116) (lf 131953610063926) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7181033515) (lf 87970057289736) (lf 7181033515) (lf 7181033515)) (lf 14027448521) (lf 3260675)) (node (node (lf 29139004497941) (lf 119861129461846) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 7969930293024530235454) (lf 12953460909) (lf 12953460909)) (lf 1126021967331868874) (lf 3359031)) (node (node (lf 86871888846994) (lf 1130493676355878932) (lf 86871888846994) (lf 86871888846994)) (lf 4362592311) (lf 1099008066820260004) (lf 6346382606463792283672)) (node (node (lf 123708011454621) (lf 1130511269750145062) (lf 123708011454621) (lf 123708011454621)) (lf 44535120453641) (lf 9445818464107209818288) (lf 128653330300956))) (node (node (node (lf 1216014783430770704) (lf 117660629778496) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1351106279510458380) (lf 104463000387596) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14698569923) (lf 3195149)) (node (node (lf 10256777031044749778962) (lf 126458870415456) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12282388643) (lf 122610245099727) (lf 3547567)) (node (node (lf 103914386186381) (lf 1130507970141470742) (lf 103914386186381) (lf 103914386186381)) (lf 175926223028256) (lf 61030076604459) (lf 109961363914776)) (node (node (lf 15235080355) (lf 16845717546) (lf 15235080355) (lf 15235080355)) (lf 58829979607107) (lf 2056371) (lf 136350985551916))))) (node (node (node (node (node (lf 286739) (lf 8634103141776224976940) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 1130514568956166192) (lf 55528894275619) (lf 55528894275619)) (lf 14698537163) (lf 2040053)) (node (node (lf 1695903) (lf 125357211287616) (lf 1695903) (lf 1695903)) (node (lf 103915728511141) (lf 7674701299961603538964) (lf 103915728511141) (lf 103915728511141)) (lf 52232775720983) (lf 3162383)) (node (node (lf 118207768879251) (lf 136354743648356) (lf 118207768879251) (lf 118207768879251)) (lf 169328347856916) (lf 1008928926440472734) (lf 3227975)) (node (node (lf 720662262378037388) (lf 1130525562327777302) (lf 720662262378037388) (lf 720662262378037388)) (lf 12953559201) (lf 9224444023324234498250) (lf 126454038577176))) (node (node (node (lf 1409392645) (lf 131953475846196) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 1130522266879852612) (lf 125906229436549) (lf 125906229436549)) (lf 129756332327052) (lf 206716307161176)) (node (node (lf 11879456909) (lf 123159664394326) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 96767761055776) (lf 4228243495) (lf 4228243495)) (lf 48934106505241) (lf 3178785)) (node (node (lf 88520954929301) (lf 1130500272620437512) (lf 88520954929301) (lf 88520954929301)) (lf 105015642742935) (lf 123709622460577) (lf 3391845)) (node (node (lf 10805829783) (lf 1130534358689366042) (lf 10805829783) (lf 10805829783)) (lf 1017928978064244931) (lf 62129856929871) (lf 7379472334386467536924))) (node (node (node (lf 1188963496839159812) (lf 1490998) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1450151) (lf 1130525566220091472) (lf 1450151) (lf 1450151)) (lf 16040714443) (lf 17249018049)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 7969849217236121141290) (lf 62126769446957) (lf 62126769446957)) (lf 1117012018962432152) (lf 3260715)) (node (node (lf 14563877001) (lf 1130500272888872972) (lf 14563877001) (lf 14563877001)) (lf 172627486720026) (lf 15504007363) (lf 3252619)) (node (node (lf 87045020344130017658339344) (lf 1130500274499485732) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 56630687948871) (lf 1080995317645164718) (lf 117658213859356))) (node (node (node (lf 10537279629) (lf 123158187999296) (lf 10537279629) (lf 10537279629)) (node (lf 129204227498147) (lf 104462731952136) (lf 129204227498147) (lf 129204227498147)) (lf 16175079633) (lf 3449251)) (node (node (lf 86321931657349) (lf 136353804124246) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174817457) (lf 130854635290686) (lf 16174817457) (lf 16174817457)) (lf 745501) (lf 3391803)) (node (node (lf 18143888236565) (lf 137998641971220) (lf 18143888236565) (lf 18143888236565)) (lf 4228309039) (lf 61029808136231) (lf 94568200896536)) (node (node (lf 8265006124671624773784) (lf 1130525563401519142) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 48933703852041) (lf 811059) (lf 100067101294636)))) (node (node (node (node (lf 1204357) (lf 131952938975276) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 16845766704) (lf 11611185315) (lf 11611185315)) (lf 15772377291) (lf 8121147495)) (node (node (lf 1140957193) (lf 128655746220096) (lf 1140957193) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 118757188632596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 122610110881943) (lf 3293455)) (node (node (lf 963857191877664914) (lf 136354877866086) (lf 963857191877664914) (lf 963857191877664914)) (lf 12148170901) (lf 6510338081) (lf 3195211)) (node (node (lf 846764701413179532) (lf 1130493676758532122) (lf 846764701413179532) (lf 846764701413179532)) (lf 141300197630113) (lf 16175177963) (lf 1245208))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (node (lf 1324114369164140578) (lf 138002265882694) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 6376005711) (lf 1153058410315284696)) (node (node (lf 11879587985) (lf 131955757547606) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 10737991712) (lf 11879702695) (lf 11879702695)) (lf 66526963769369) (lf 3178789)) (node (node (lf 88520954929289) (lf 1130517864806744072) (lf 88520954929289) (lf 88520954929289)) (lf 1499289) (lf 1153045214564843680) (lf 3359083)) (node (node (lf 12819095707) (lf 1130500274231050272) (lf 12819095707) (lf 12819095707)) (lf 13490495683) (lf 110620845065368920025317422) (lf 94568469331996))) (node (node (node (lf 13490004101) (lf 8486484158687564480566) (lf 13490004101) (lf 13490004101)) (node (lf 1351817) (lf 1130534362850115672) (lf 1351817) (lf 1351817)) (lf 53331750412361) (lf 1157561459784024256)) (node (node (lf 12013723795) (lf 1884262) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 7969849220534656024624) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6376087579) (lf 3244337)) (node (node (lf 6107144219) (lf 1130517865075179532) (lf 6107144219) (lf 6107144219)) (lf 12953559213) (lf 8634112179769926238370) (lf 3449251)) (node (node (lf 88521357631641) (lf 1130514568150859812) (lf 88521357631641) (lf 88521357631641)) (lf 12027736550504854519879) (lf 202317723713616) (lf 136349911810076))) (node (node (node (lf 11610988677) (lf 131954281152576) (lf 11610988677) (lf 11610988677)) (node (lf 128654404575394) (lf 114358336749576) (lf 128654404575394) (lf 128654404575394)) (lf 1728595) (lf 3178761)) (node (node (lf 702645114753925252) (lf 8855473103149164445786) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3691421747) (lf 13959299142) (lf 3691421747) (lf 3691421747)) (lf 53332690034775) (lf 3277119)) (node (node (lf 1946378261) (lf 1130534358286712852) (lf 1946378261) (lf 1946378261)) (lf 105565935550622) (lf 135255904018658) (lf 8633886957998994522136)) (node (node (lf 2617548835) (lf 1130507971483648042) (lf 2617548835) (lf 2617548835)) (lf 118761216090308) (lf 2007219) (lf 105564659515436)))) (node (node (node (node (lf 1597587) (lf 105565196386356) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 1130514569895690302) (lf 12148121765) (lf 12148121765)) (lf 14027415749) (lf 7986667575)) (node (node (lf 2214731785) (lf 123158724870216) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 114359276273686) (lf 1433647) (lf 1433647)) (lf 1108004270019068054) (lf 3162391)) (node (node (lf 1253401) (lf 1130480481410842632) (lf 1253401) (lf 1253401)) (lf 9002857884217955877012) (lf 6510288929) (lf 3211601)) (node (node (lf 4228128799) (lf 1130507970409906202) (lf 4228128799) (lf 4228128799)) (lf 5033730115) (lf 16175177957) (lf 119856968712216))) (node (node (node (lf 10000375941) (lf 109963377180726) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 2056262) (lf 15503515811) (lf 15503515811)) (lf 7449731147) (lf 2056429)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 114360215797796) (lf 12819226795) (lf 12819226795)) (lf 123709622509721) (lf 3162407)) (node (node (lf 14563877015) (lf 1130534357481406472) (lf 14563877015) (lf 14563877015)) (lf 2039989) (lf 7181475939) (lf 3244399)) (node (node (lf 14966841503) (lf 1130514567882424352) (lf 14966841503) (lf 14966841503)) (lf 13490495621) (lf 132507192090799) (lf 8486322014807327686684))) (node (node (node (lf 900803498022609028) (lf 8634112154473037873206) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3154485291) (lf 7010429355525432049672) (lf 3154485291) (lf 3154485291)) (lf 12396716473473078771728) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 8781532989073698357310) (lf 11879702701) (lf 11879702701)) (lf 122610245066955) (lf 3391797)) (node (node (lf 87421711769747) (lf 1130485979774369812) (lf 87421711769747) (lf 87421711769747)) (lf 12684992669) (lf 195719848296484) (lf 3219847)) (node (node (lf 123705863938201) (lf 1130496976098770982) (lf 123705863938201) (lf 123705863938201)) (lf 48933166964805) (lf 1153054011731837136) (lf 123155772080156))) (node (node (node (lf 647185) (lf 8412679173491640680512) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 7010483400919983849484) (lf 26941055131661) (lf 26941055131661)) (lf 14698602707) (lf 3293449)) (node (node (lf 47832446984211) (lf 131956025983066) (lf 47832446984211) (lf 47832446984211)) (node (lf 417827) (lf 118760812511306) (lf 417827) (lf 417827)) (lf 123710025195679) (lf 3440961)) (node (node (lf 88521223397517) (lf 1130494776001740822) (lf 88521223397517) (lf 88521223397517)) (lf 1581121) (lf 135255904018598) (lf 9150449835259330035736)) (node (node (lf 11476967587) (lf 1130517867088445482) (lf 11476967587) (lf 11476967587)) (lf 972891882211803272) (lf 2023603) (lf 123156845821996)))) (node (node (node (node (lf 872488965) (lf 119858847760436) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 16845881406) (lf 15369412773) (lf 15369412773)) (lf 129756332376260) (lf 16577781943)) (node (node (lf 5436088337) (lf 1638472) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 114359544709146) (lf 7449485359) (lf 7449485359)) (lf 53332287348809) (lf 3162395)) (node (node (lf 48930482233367) (lf 1130491476527284232) (lf 48930482233367) (lf 48930482233367)) (lf 11437512784544503578662) (lf 141302345490649) (lf 3178845)) (node (node (lf 4228112407) (lf 1130517866014703642) (lf 4228112407) (lf 4228112407)) (lf 14161584323) (lf 15906676909) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 1130525565817438282) (lf 127005875298467) (lf 127005875298467)) (lf 14027448523) (lf 1941693)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 11140644902) (lf 16040583343) (lf 16040583343)) (lf 136904298930329) (lf 3309863)) (node (node (lf 14563877013) (lf 1130491476795719692) (lf 14563877013) (lf 14563877013)) (lf 1116998272919437464) (lf 15772459235) (lf 3482023)) (node (node (lf 53328528777241) (lf 16845635616) (lf 53328528777241) (lf 53328528777241)) (lf 47834058006599) (lf 131407411994799) (lf 7896071240443822080028))) (node (node (node (lf 1206988890464952324) (lf 136351656640566) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 7181000739) (lf 91268592222216) (lf 7181000739) (lf 7181000739)) (lf 16174948559) (lf 3293443)) (node (node (lf 83417800140907063963435012) (lf 123159664394326) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 114361960628286) (lf 11879686289) (lf 11879686289)) (lf 1126021967331868826) (lf 3408183)) (node (node (lf 119857371906203) (lf 1130494775867523092) (lf 119857371906203) (lf 119857371906203)) (lf 4362592303) (lf 9003074083391570215076) (lf 8412417942723020161048)) (node (node (lf 123705863905425) (lf 137999849930790) (lf 123705863905425) (lf 123705863905425)) (lf 48933166964745) (lf 1153054011731607728) (lf 136349911810076))) (node (node (node (lf 1302673) (lf 8265123235300205346880) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 118756651761676) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14698569875) (lf 3244301)) (node (node (lf 10256777044239291973655) (lf 128657893703776) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 12282388627) (lf 122610245099679) (lf 3227973)) (node (node (lf 88521223348365) (lf 137998776188950) (lf 88521223348365) (lf 88521223348365)) (lf 175926222913568) (lf 1630363545429098570) (lf 117657945423896)) (node (node (lf 12013887651) (lf 1130534359763107882) (lf 12013887651) (lf 12013887651)) (lf 1486237360290619458) (lf 1859795) (lf 1409068))))))
set_option maxRecDepth 524288 in
private def p24892 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c42fc857903662d8c52a8a0f053e275c4f98925087602645f2841913ea0e6c1e587030e12194c330866f0d7e012c001822c97d31aec0ce865b17cf1a2c03e4be58c6e18d42ee8be2945706cc5154be3973a0a7c319899313e627dc492843b0b9a23bc0a88be180fa1a1c34586530cb619bc3838ba39746012a03bc23503662d8c52a8a0f00ee0e545ee4bdf850a09b25eec1b313fa28ae15b8325864a0dd21cac3d3053e2d741f48a37145627a421d839516462f6e1e58bd58d7e1c8c3844b5d8be217e42bc829f0c6e18d42ee8a4516ba2c8c35b86bb0ca6196c365868b174e1734518899f148e10ec0ce807c974f18c4484825b059d2d7614f863113c626444f384310b9a0674484807d04b61a3c5d382ce948b0a7c3198631148a10c42e6890911de096c16786cb0ca61a1c35b807d164605444c84a458c66278c5188b2308762f6a03bc0a307a608d40d98a55141e0a7c3198077013a02845228b5d17aa278c5188b2317b71afc330870907960f3c1cd8483147611142844bd58c662c5c4df4b5d836618cc5ae8441162e022c15b89ac96bb06cc4fb89e314620adc1ba808b063211141188a3b0d7e0e6c330870907952916050809d00620a7c3188bd316ba29145ea89f713c60adc5ecc22d17af07b41384bd580aa06cc2fd85f107da1244192811297a702745e98b5d96ba26f25e9c09d053e29145918b5d13552c8e0f9822c948b028404e80770d7e19843848a4516ba26d2522c3d307960f3c1ca8485148a0fa41f68a26948b26e45128b2314892f461cd83ca979f110415d86330832281c5e6c509090628142b3839b07a12f2e2be84d508052f261cd848b07a12f1e2b383ca978b00541384bc38c6208ac5ac81ed13da0adc1384bc182ee26ba15dc43b140908d615d823503222efe1b8832d06e92ef62e68a48846b29545de823505762dd415282bb048a0c8c124836d06ea0ddc0db81b3177e2f0c5e0893f127625045a78916978726bc4e38927169e25ea5e0c27701262e825dfc43d087628d25dec235170a2eee5b089fc97731a6407d4bb78c6610c421e89f7162e27ea5dac047000203ea168c2d100f92ece33e8bb18eae1b3211ac24504692ebe5d5807c96632cc403e4bad8e8e1a625d5c69917531d1c3454b318d1a2cc407d42d18d1e0b445d3c6610da52e960cc819d130d2e8e00283ca97430a7c5aa4b9f8afa26025cec0a1013224ba5bec32306e92dce4c9819912f105fe0bf8b3c969f008c04b811d1397011c401c07d0dc72d3c3374235857608d42fc85f1064615bc1204235802a2d6c00c80110c7218dc15d8b9b051a29543198631046a0db4371837506ee01cc0438191036e06cc0d48165082a09244e58b7312f625d44b88981130e09d42be84d510052dce3188b9d0afa203421b8b7304ea274a5b9c9af132a249c506811d012e2dca4e5cb7d12f124864e5892107b227325cec2a5140e273c4db8a3f04ea027421e8b5496fb26b44f6899313f627d404e829f017e10f426a8b7c973718c40fc82709733158c1e84b9787022e56191836c972712440874b91853601f45aa868b06ee196c1b686bb063208aa5c7cb5906ee0c641b64b5f8c662d345aa8a4b0e7a2d7a5c6c19901f505de0bb8b7897170b3459a822a97131d5435b4b878eae1a825c2c6390c6e18c41488295056e2e025c1c295170307dc1384b7f8eaa1c0a5bec1550d42195c344807c870b06a4158838506e12dce5b9825700f92dee35381c896e702fc5b94b798c66057a5bbc6530cde011a5bac1a907060dc25b9c6870d121a2c32986570cb61a9c35086990392055427780fc96b706bc1b743c1813a2d6c0e386a70d56194c32d86870d6e19cc03e822d009a0f0451c4b7184562dbe34d87390d792db607d804716d71a5c3aa866e96c318c45b04b69949610644aa4b678d3a07cc11586610d7d1cc63ac873096cb1afc03e86610d1d2d8e3198b5696c30adc1364b5f962e294a5aec32507060db25adc1910c66064c0ca89a716ae262a5acc1f304552d5e066816296ab0b345a9c07d16a31b2c5a7c7550d0d2d3605082cd0d96194c343807d085a28e259ec03700e51cf621c8a388dc701fc04083748cd319a439e436f8c66058a1b6c36f010a0db2335c66b0dc507f659e86e483f707ec0fe86049697019c2134b498c1e189a59bcb370dc92d1e1838b458e961b5e3ac86d68ccf1d3433386f706f52d0e1aa86408de706dc1b880890a0d19b633686f2968319b4379837c967f0df419086f30dbb1d6c36e4b3d8eb61b5259dc2ef060d2ce607a8320966f1d6c3a446d98c0e18ba175c74f0db10b6e17582db01152c4603381db031517b62fc85ed16212cd635b87550d952cce1ed8a6c827302ac09c805696631ce434d4b2f888a1052596c61b0a01050e058814316570fb402b4b298bae17841598b278892022a592c0ab034e04bc0f24b238156050c1f5805683d7132c58b8b1883cf07ac03f81e6964302bc1764b1f88a62c763818b1b8eaa1c5224cc4990bea124a58cc92d09aa24ca281c60b043e1582280c503010e140258bc1ab0a4611042824b158c2612bc3154b1386ae1902588c3510c812c3e15c826c961b07e41354b0b8c521554584c74b0e4f1d643934b07819603540c44b05918a12844574b038c2618aa580c2c70ba52bfe17a835d06892bf60fc82b50481) (q (ReplayFast.packedGroup 6 0x7c010894912ca3016063817b02c1300e15f82b100ed3006052817e97ff047408d895b02ee24e2349c6930eae19c25fec9930afa267258ccb1912392fee2f085c497f317e42f8863117a52fde221808a97eb0a6414d89d697e711242824b9196c20b0431a86370c6201dc15f8b75064a2efc0438191036e17242e285cb0bc211345f88249047a0b241b6837705aa1b3c3a3867305922e444d689bd136a0a6421c8b52972327f414c8b5314a210e421a892b172228ba5f8c5f90be215d25f7c43913bd0c960d9832497db028c4774beb818e2d6a59ec07f16792fa64ae811912e92f762fc85f10c622efc0438bd38aea17225ddc6310b8617242e5842905a11e763ce8bd312892e465c9897f003e2e3e08e8046856f0adc318826d04e209cc0f68b90970b0ddc1694b7397262d7600f805c921302345ac48e192f22584492888d823603ea42bc0990126245a3cec27b04ee271239bc7470ce51b0e2be89e08cb710ec4ef465780fa2eac08045af8c66120c245850913cd01de03b8b5c858b028403e407780ee0b1452a8a0f046a18dc31a85f90be217642b88a41164a16bc4058b8508322ef448645af8b5e194e12d89fc8b5f18cc31882b704e2006420a8087177d0c6e1ce8426859709ec02f4077846a27a411a85f10bf2295450782c506360db418c8077059615e414f81f316b21ae432b86c304c218dc31a86310bb21b041638a370ace2422165ca550c621e7416589f513c20adc136827116ea0dc413981ed136e06440db809d0ca50b2e1b6831914aa0a7c31986310bf217c42bc885701120adc20a89d713e6005c21d856716b622241188b730d76196c345873700fa0b2c2d748578c6218cc2fd85f106e2021c0db84150936006413888e113ad1e763198631130225e415b827106e20064043841486370b1403b86330c620c6c3ce898110ae25e23cec31b058a01dc507823514aa18cc31885f90be222342bc879d13ae215e15b827100321054196808706e91e763188633053e15941968383171e022415b841513e626b41c9843b0ace02740ca88570f3a03d433283d0971f18c431985fb0be20dd404381b7082a126c00c827111c327cc4fd856709162382446c63113ea278415b826d04e22dd413981ed136e0cb404e819506ea06dc329cb91087a28fa18dc077141e08d452a838313d226244df8195013a0c6c21d8a368593027404c891e858b283c329809d058a0e0c4df42c58ca62d745dd81f314aa15f4507829f0c6e18d4318836d06322d6435c86570d86098416282c90bb22232329ca55177615f45ee8b5d086e283c14f831b032206540cc865304ee26fc4a9817713491b06318888e8ca707cc13086c10d86194c32b86cb0d722e3c166456586720cbc1b6431b83e60a7c3188b9100fa09d4345865b0d762c8c5ac856506320c6c1b6833b066620b4489830517cf2d143144bbb977627f41398bdd16ba295421b8a0f0c620adc1388b75002a07b45ad8be7172202744df4be7832a06644c64bdd80ee26225d8c6c317620b3a5e9c275128104e60198138976700840234b47968e18a25d4c9e10ace28ba03bc07716b92e9e5d9805e973b1d5c33e4b5396a60b3a5aec23513d101de5ae8076972728c420c894a96bb2954592c567146d23b64c887d98ace266a0f0c633013a02844d58b1713c504be2d288f4807300e4039412983e62c8c13086b90eae1b0a046cba90d7501de11a85f90be215e45ee80770c62096c485407780ee2f7411a85f10bf215e40d98b6314aa283c14f86370c6a02344c881f316461adc35c86530cae1b2c36182610afa267420c85dd133e02842e68ba6811b18dc0468077046a17c42fc857914aa283c31a81290bba2ef403887d882532f7403b82350be217e42bc8a550832290431986310afa134c476408d846a17c42fc8579101501de5ee82350be217e42bc81b316c62954507829f170a01dc0468b9d128624f449f8b23013a064c5b2408d88762e744a5407780ee06cc5078a550c6602340f08431087a10ec5188b17146902365b186330bf617c404680a10132024c4a78917162e04bc0948057164a003c2938b9283c32e145ee82350be217e42bc81b316c62954507829f0c662d74040808306e2202c0f082770a0a2f4a5aecb8517ba01dc11a85f10bf215e40d98b63141e295431b863517ce17745ae880b04ee252c49e894f0b9a0f743ec8129122d2f9e0d98b63053e18cc58b8b9d17a7250c49e895117d22c8a515c6870eaa19ea477c03100e51f6631988ef029e1f62094c6390cc2015c09781290311198631c81eb806200cc0c6407780ee2e145b081eb13f90e5600f8ba3009608b4337800b0ca61c0c1e541eb83662d8c03b8b8507a608d42f885f90af22954507829f03d619841ca8a2b173b09dc4054a2b9286252c48b8b2308762e8a330c633013a0264049893f122e2c5c0278bd283d72d740508093129d01de1e982350be217e42bc81b316c6283c52a8077145607ac5ce8b5c83d7106414f86330c622f44330809d0132247c48e892d03d615f44764bd1886e10ec51746618c6618c433089df133628bc591857d0d7623b432d815117cd19865f58b230d7e2e8c330892d0e122f425f5c6330c6226444f0857d073623b41e58be582a21996385807d0cca1a425d1c6b70d7e194c330866f0e122e8a515c2351456) (ReplayFast.packedGroup 6 0x1c8c35f822b000e000c5b64bb5985206940d88191010a18c433a82a7187a30e44de811d0cee1c8c35f8b5904562f5c4fd46778cee1a745da4c3d8cea0a9c61481a50322021404b808f127e3014141895b135a046c05c8b5916de03ea61cc675054e30a40c88087010a18c461c87390d1a1af4118856300fa172461dc43d0e7930e66148c39186a30ea046c08d046130ee0d289be987330a45b181af0bfa17c41148329186d19d66148b63035e17f42f88229065206940d88633180e26c450e8097023a011c33a8739186a214261bc63310a130d6356869b032218cc08e80fb01fe02dc277816102ca0722377c07d06d61a3439c86ee986326b414089a8985b0644319811d01f6071c05b8c2c985330a45b181b1130e30bc0d7897d054e06944b98097032218cc03e86870eaa19ec618893b003e30d43428957018e05840b2805c986b2d8c618893b003e06c44c38c2f035e25f415381a512e6025c619c19113952dde5bb868698632d8c0d88987185e06bc4be82a7034a25cc04b819100fa1a1c3aa866f180a255c0108123008d30be21c897e985306940d780850c6618c418e8c071362025c08e80470cde19c43aa87570d0e1a5c33e8c2905360a8450089ef12220a0c13882731292005402d8c2d82ca0582614c1af034a26c408e81b1143a06446148965017203f42458a14985710d403e4c29835e06944d88097036228740c88633018e05840b2807d086a10bc21c8b73142d309e500831d12f530960ca8b790c7218cc0b180c70376063c05380b702ca0a840f980fb0d2e1a6c3aa87390d4e1a3435e81c900fa08cc2858633085216b4045850505661cf45294b818c62271c5c089ec98470acc2e44c219842269a140c1f7050130861a189fe8dff1d1c37f4c1f855a275a141c631050609b2515ca2b00f930762298b1b0d0d1a4e15985d681bf008404b816700921a4c06f4c11812e023c4d58c111285306e05d80b913222d8c4bb4c1993da23fe1a18a00850318c4140826e8d0b046c3424121824223fa4aec08f183124e600f802112ba24e401c89629833016c0248c178e6e19fa60ac0bf01f5304e1588370981b0ab41384c0b8c6207e2604c68f0d0601f4217843508722dcc4db4c03883a291a373c7590dcd2f7604b8195038e03ec5d686aa97371ce4363415f8c7218cc0af836f018e063c02c8b6317fe255c342c12312e50a2637886848073029c1448038968b1d3437b41f983f20ad41384b4187b226624ddc7230cbd26161ee86e380fa1b8c02449318e721a32090c12112e6049448d41218242047c48f48ff930a26ec08e8930901b17542e2476f87020db2372cb410dc91d363a7874c8683265c5b1897c84af0bc4183423984ae1dbc1a089a50472287a366ca010c7218cc31a863106ee0e440d2816302be05dc00a80c702ca25244b28093004e016c33e87570d9a0b3414b82990f4309c44f7423996c618e431a86370c6208e440687a107220ccc0d28177052a20b442d82f111fd08e631c85fd0be218dc194823917360914146880c92170ddc3d0480d8c6220321a0c76f04ae0d044ca890b00ee300c5ee490b9722300c31c863717360914146476f84ae1dbc6018631101a0b741b881af13491dbe4d285fd0be218c45b182470652287c3b787a18c621e841ae888e8f4318c442d466d86f619b4372476f85ba2032389cb45060910062e585c28683300c0d78bbe84af095c601827316c218c45df856516ea0c940d7898d12e2264c605891d023a1e8212bc25706821c4c4cb42f785e20c1212bc34105ee1b943ad86d504e60c6417a84010ede24444f782571215274e1228247139209d4500490b86321dbc139891113de2d8c4be890b04ea09e4500894904a224a44e981910362069450e89b1169e10d421c842f162b2e4c50b49d3814e2d8c4be86330c62058c0bb8017136206545a78429011610541598a17086e2882488c6311221242e139863113920c14127824b12522804485894904ee27bc0fb826e921702646038b6312fa30144b280b902362ecc3498c088edf300c0d7837488030bd418c834105ee1b943ad86d504e618c44cb8b6118060db41ba8993036606a44b8898d0aca0ccc1c08c0b132a247413a811d060a1dba1a0c2730c620d04200831905ea0d74447890b132609bc136801503f202144c8831d067204344b8490b8c620d6c13988ff066620b4485891184de09b400a808506dd242e2f585f90c6e18c44e989c488030d041ad82730c62242c5b18993080207b413742f7981a0d6c1a0834b05ee0bd4200871396c6242a200c2730c6618d431b8631132609bc136801903ee07e40448297055a0ae420a898f132226544d3899d04f608ac21b893d0d7e1c8c3898401072e266420e899f0bba17344884341868226924e9c2090aba240a1a0c34106b617ac2fc86370c62304c1ae888f11fe0ccc416855d120608244e948ff840a18e431986350c62092c19d833306720e44489882d0f4206940af830503ba1b6c47f86fd0ea62c52609cb6306b6242a608c1a502ed242e2f585fd0bf217c431b863110b60ca4198832b048a08f4489882d0aba242c30789030412303e29a8b0a981b18c41a382f505e2216c195882c98170944127899504ea263a5b1c1ad16c530263198c0512ca037c0b2815f02c201fc0078072980b18cc6024c078c66))) (q (ReplayFast.packedGroup 6 0x1a144a44b4f81ee265c04b8191009219bc33987550e8e1944355800d03920e5c5a78a128f43021431881ed03e61e82244cb6d1432122450983d91429122607b8997017e06ec07981b9023a025c0c8848901fa1a5c3aa867b169e10745ae8948969f05a420e8948891318cc24184890a0119de07b831906da0c744cb80bf037603cc0dc811d012e06443198165169e072435587470ce61a6433b80fd090614045b68a190913147450d848914292db61ee8a14969f18e40dd80f703160c641b6831d132e02fc07981b9023a0644319850b0a02120c07e86970eaa19bc33b8a1507b20f74509841d14311a1620e8a128cef047404b804c86c7120c2858500845f0ddc0b0831906da0d744ed4161823a025c07b819102c207d44c88c150d2e1a6c3aa87390cde1a34117807d06c6270c32dc023008d0d8e04b807f008e007400f8943007201cc4ec828517e9096600f8684845f021c04285f90be218c432d8bd313d507d608e809701ee064446f81f5132a08bc4c7828104b2264a117c11d012e03dc0c88087010a18c40f780070cee0aa439189a70d7e08ba0fac19111be07d408e8097182a1a5c3aa866f06c6251c00f804691bf047404b829b000d0d8e08e8191182a1a6c39c86bd0d2e1d543378097010e02143188363000e011c1548003004619d4117c22f0d47158c2e4468582d2016a33ac9ff050227521b1c11d0322025c12cc2a1000d05860b08639037603dc0c581f5823a06440fa8c150d2e1d54337869b0e721af408e80970322021c0428631000e011c14d82a10552000c0118b81045e0a0c2b185c913fd07d608e809701ee0644042800705360a844ca82831325058631c81bb01ee062c0b2811d012e03cc0c88991017e305434b869b0d321d5439c87470cde1a34351815502c2278420c841b13be278c4ee83dd004a01220b0c1910bfa17c426a89e7036e0ca44ed890b06be0fec03e40f78322021431985fd0be218c45b181af0362069433a8bd701ee07d41948c1113b6279c4d58c2f188a275c488827104e600540b0816504b20de461b89d9186a0a0c39c89430d02016a12cc11d185e30440e38bdd0d5a306c39c895f0d02301402d894283eb07d45c781f5181603dc5eb81a5036206bc5b1819104b227bc4d68097023a1a1403e868b06c61d1c0008bb88d0b302c4d68087010a17c431a86310bf60aac14e89ff13da17142ea852f13ee126c4f985130916237a1b1cbd7034a302c4d6811d012e2dda12ccbd7034a06bc5b181910c660d8c12c8685023a26c41e6895b0546007c063807d02c21a1c0b287550cf6016c13b8c4284b30d8c07b8bd7035e064412c8001180e03ec1518bae84b30d8c07b8bd7032218cc12c8161016e2db21b1c1a5008a025c164808f06c626ba12cc1a5008a096460481af04b230cc12ec2a30532280212cc14b0472064412c836316ee097403e43cd927e30144ad4363829608e40d28087010a18c404b809b137224fc20c8c41136d09660b2814b04720644047836304b2272a1b1c08f03ea03dc5eb81af0322016c33f867d0e8e1d5c34c868901fe01f424582a3142907d660580f717ae06940d881af032228744de89fb012e0a8c0fa807d0d0e1a2c3aa87470d4e1a646168379048e28320facc0b036227ec5eb81a5137a047404380850c6618c41b18a3f082a28d400b839d085a10ec0b08a29148e294c0b2802507b210642e289510baa257413b8a0c81ef2f5c33a81a5036206bc0c88087010a18cc318831903ea279c50e89bd1816025c08e89fb054609144e8802303e22d3c023866f0eaa1c0c3288363147e105451a801907260e74120800d1452158c07b83d907990d8e2198a3483eb2f5c33a81a5035e064404286330c6207d460889db135604745f78c2f188a275c488827104e600540b0816506c61d5c33e805b12860a0c4ec8379053a2d521b1c6890d5201f41b181c6988b19d46178bef17ae06944d5811d035e276c60881910546272a617c01f0042250c602895e83eb07d45c7c439146d07d65eb81a5035e07d438187550cde30bc0118c45171e26c2622cc2f004607d438187550cde302c5eb81a5188a26b45c7c097171d311e15589fe988b07d438387470d1606940c88045054601f404b82c91887091c4d74c418afa20344e04c2f83ea1c1c3a3868b034a06bc0c88245138a27244d482a3012e01f2490c37905a507d65eb81f5185e091404380450c6618c44e78415139a0e4c1ce848b12420f224e2cc0b048a2712617cbd7035e0c640fa8b99181630bc4fe4b99810e02143198631142e105450a80190726122c5cc8240985f2f5c0d2819105462d3c4df41f598162f5c0a58239034a06bc0c881f50afa27bc4d682ab048a2d3c4e241f586322f5c61781f50ac62f2412289cc987f09144ea41f5810e021431882410b9207d44ea4c2f98162f5c0d281af0322021c0428631187e17246058563179228544da8c2f13e530fe51089c113fe30be1518b4e98530f641e54bd796c626225dac51308b119d60d281b1035e2d8c0c88c290cea25cc4be8987012e0a9c617807d0d161d1c35d80850c622d641158bd712f119d60d28045176a19d4604c097059226ba33acc29034a06c45b181910c6619d415380070d0a04744ad89bd018e05840b28c3d0d7e1c8c6044c3d810a18c45ac822b18732f5c4d640078cee) (q (ReplayFast.packedGroup 6 0x1d1c35d87070d121d5c38786a10d0e1d5433d8001034e06cc04386330c6203cc20a8393077e0e7422684190d3a1bb435e894b02d22dca376c9dd128600940b4805c8d7b159c591469d935626d44d986858ace30a21dfc0870c6618c400081b3034e10f40c8807d0d121d5c350870f01e610541c9868b0e8e1c1c1df89ab137226d41ee8bc6877f00040d9843d032201f434387550e2a0d0c50c8a150a260f7422940f3887a06441b58343142e13542be80f286d70d0c4d842e38002069c0d980f7010a025c04c808f131a26c44d7893f050607d61a189ac800300044c4412196ca08b2079c405001205ac0aa401d800206d44c440018bfa17c40798001003a07d4171835b0652048418e869d054e0d6c07980f703220efc0dc868503de08ac35d87470dda0daa1dfc1ab137d0d9e21d89b48243000400e81f505c60c7434e82a701320d9c1df81210d7a294a090c1210d391af615386bd0ddf0d0c4fd46bd8322021c04286330c6209c4136801904e610545aa8437147d0efe153831d01320d9c34e80f7032202141df86bd087a1bba35ec63116be3084139826c86cf021c04286310b9217142b185cb06ce08c234ec0f713491a16042834317020e2c41a42e385c6287a340c2a9013201f4343868b0eaa1d1c36586bb05a608b42d286c087830a6c04380850c6217242e285630b9608b41b3cb3505a50b8e04280010aca0d9c0fa801d01ee021c3188b75131a0f04340829b05420aa44d789ad13822d8417185c48d03021c0428631070226bc04c8489138217242e285630b960b4c36787470d7608b45918c388cef09c44d644898b4601da0fac00101ee02140fa85650912265c5ba898c8acb06ac0db89b08913021400081f506ce0ddc1e08a1e889f1d643a285e8878300740008087010a18c45ba836d06320efc14d82a1055226bc4d689c116c20b842e243bf817e064461e86bf0e461a74080848b13690d9e50e8b75137907d600e800101e603dc2fe85f106b60ca40fa822f14a2048618e82a701e6064402281ab06ce04841df8c1486cf06ac05f81910c6626d41b389b90a3a14042418101077f1a6c39c86bd18790d9e0d58191013610b403e868b0e8e1aec61e422f934606ac4c641f5863a03dc4d2835b01e603dc27681b9186e17c42fd814f0f72074c42984ef0936213200ec00101e603dc04380850c6617f42f88631132226ac5ba81ab0652276c4f3801d01da13544f08415003209c434040ed86ba30da00ec001135606ac4f38bef010a2dd44ed80f71322064404386330c6200744f585c50b9603b44eb827104da0064139841513c213540b082e313b2026414e82d082c318cc44040ed800226ac0428b7513b603dc1a18990803b00044d5808516ea276c07b89910d0200044d581ab13ce02145ba89db05562fbc07b89910322021c319863104e209b400c8273082a278426a88810716276404c8b54800308bc0b089e9036e047404b81f501da1aac35687470e7219cc34c86bb0d1a1b44023811d0322000407e811d003a28342458a04803b007c001801d012e064404380850c620a6c1df82d300fa08b40b285cb0b5617141e040ed83ea06dc08e8097032207340e3816501da1a5c34d87550e7219bc365868d0d7a011c00e8003003e00941df8a0d0a260d9a1dfc191010e01fc042863105360b34169807d045a09cc2e585ab00e617144aa4367928e280c20e8a0881db064404b811d038e05940e6848903ea06dc07b80ed017e05a41df80fd0d9e1b4c1b387470e4628344a886730d1e0a6c023804d00fa00942278c03145103b64c789a30a220d9c4d080fd016e02e44ac803d062604fc076448983ea047404b80f703220214318865b0cde19cc3aa87470d2e1aac36781cd038e0efc4ca829b059a09cc13a826d13250efe0b281b7032202fc0b3816901fa0d9c506895112da0a6c166827316790d9e31984ef0aca1e5a0fac1f506321dba117c161023a025c07b8191045e0d9c46f83bf132e280405f8c1517ba1a5c0b281690eaa12244a4866f009200e401189c8877f06441178367023a025c153800686cf08bc07b8161023a025c042899113b602fc1df8bdd0cee250a117c0f702c2047404b8085045e26444ed83bf12860d9c33bc16502ce257c59e86770d030d0c4eb467784e60a0c14289d913860a7401182cd008e1cdc3674367877e250c07b899102c2047404b8191010a18c40e386ad06ce0d0c39c89d70da209b41418273059a27621dfc0f71322058408e8097032202143188169038e1ab41a1873913ae1a041368273003e016a117c1bb01ee047404b8191010a18e431a831d132e02fc1178165031619dc0e383910d561ab414187470e7227bc33986990d1a0a8407e807d0d0a01241df8a148d0b008c12589c8845f0c743d0809701e6064403f84890d0a28645a7801d003e008c01289491392284c039803904e6106c6138a17053610ac5aa4161823a025c079819106ee058418c836d045e0c7433b84890f421a1450c8b4f003e008c01289491392284c01c841b184e285c14d842b100601325a7c0f7132e02fc08e8097010e18cc31880490cde1d54328800d0726105450b839b14291a1624480f7132e02fc0dd80f30372047404b8191010e18cc3188685009219bc3aa86510d2e003407e8393090610542808a170a162d3a342c01f004a) (ReplayFast.packedGroup 6 0x1242418117021d27162e582d2937b110c2fc85f10c620afc1ba85c9064e15d23ecc46901151bbe05482948ddb18c415c8271003218cc2238414820318c44fa8a3b18160ae404d81008353110c2fc85f10c62302c15c8bd2820309c41ee89e103ee0a9c4e780f780fa008c3ec40018c62021404380f702020264047809b0002265449e899f083220343774001800206a43b786ec9367294c245898a92db17ec2f8849b0c6625e44fd88dd891623724acc34314310dae04d8a488003040404c8097000226bc5cb8101012e0004605836b1359254651c89b50d3a10c40b48b929217261c26a898091bf1d1c32c4803887a27bc1528a2089e70d0c4bc89fb091613ca3ecc6870eaa19bc02547d5935a059c4b047a187ba046c024473d823603f2080c001048e0402377c001181603dc2b2c23917fa269a21ec2a3188d0b4601283d9009509663aa81f58e2a1152080ca0f0322021c04286330c6204042e4856303ea0a7412c81a703560b4403e868b0e8e1c1c21e8a5113122f242458a4107a20e4c20a443d81ee0004605899b06cf0d0c4f942d1946e10e4528425985a226fa0fac2d1137e06a450f410185a203dc0008c0b032208d43a282590202000460582350e8a0b4407b843d06ce15940fa898c8acb03dc0008c0b034e15944bc834312e115960008c0b046a1d140c8807d02021a1c3aa86cb0cde0b4421e86390c6e15944e2824500460a3416680470f3a046c60089608acb06441a1823904b62e8221ec001181606444e089ff0356294c39e807d0d0e1d543658c3f04ea0b32080c001181608d43a282d101ee159461080f700020b4411a8c0b0e8a15940c880870c6618c43d081010afa0d9c03e868b0e8e1c1c1a1898d045e26740d3841512e2266c1c9839d09162d041e4436786ce10f43774101832226b44c98bb7034e06ac03e897913f61a2c05f87470d3227cc245835d02011e860c8823912160c641a189ad176e069c0d5897913f602fc32b848b13e51bbe21d81ab14691596605819104b315944d88997144227bc50e81a704b225f403e80bf0d121d5c3878bcb0322096403e868b0e8e1c1c5cc8319142a194e245865685a3000404380850c620b442e282350ca60de450f465385a200040438631010a171411a86350c7206ec1c886ef0ca6302c3a280f70faa30840c887a08fab064451087a196aa1b0631885a7111d194e16386c10002302c32946ef8c6a18e40dd8001010e18c404282d10b8a08d41c886ef0f4222423d6c11d17b91e86605837913a627ba377c0011816021c318808505a2171411a87450c6a18e40dd839101ee18dc44883790dde265c02c816903160a443d646ef86f228843778431086e10ec58a46ef83222d4a34ecbd1147210cc52142e38d0e01f2168c2d10dda09dc31a8637000217842e58191146e1a744a9843308322902168c6350c6e00042f082e30b96302c0c886390dde0a4420c82d113f627cc4fa81b708661d145a942d18c6a18dc00085e10c72302c377829108320b8c2e580f703220a643d081b7143e1dbc1bc899b133a10cc16847a1832228d451f843316a51dbe1a18a1e8ddf06ec31c863517220e4450f83790fdd0b8e5c785cb0002302c0c882e30e8a0914377474584ba0a744f746ef80fa2d4c34387550d9624844f7827513910b8e0008191172a0ddc376829905c601f2376c0010d7b302c4fe469d981627f414c807d0d0e1d54365892105a6287c1bb8b948d03264c33bc1f30241143e042863103da07cc33b4001810e02143188001077f2fc42e442e396a20b4a12cc43914290076170826c800300040d9801d01e703cc15482ab13b503ce4f582a71441007652a82e3000206cc00e80f701e6279c50e89a30dde064404380850c6618c4138801903da105451f84370242159c51a40f385c600040d381b3032218e43198635087a09641c880f30a1e01f434587470e0e0efc34089ab13b6278434e89d88d031a0431a86390366069c1c880850c6618c40f681ef0f4209c45c089ad13ea1a761bc84d511011a0621e819100fa1a2c3a386bb0c6a18e40d981a70722048411585670632285434e8681136e1354076469d8d020de434e80ec8d0310f431988810d021a7626a8a068a1f18d431c80010366069c1c8843d01ee064404286311322265c4c6899513260de413881ed0d0103ce31a8639000206cc0d38259072210f407b819101e626444cb898d132a07cc1bc868084b310f417180f70322021c319863104b208e44c8850f17fa01f420a868b11da266c1c9839d0e8e26643838c288a1f03dc0c880850c6209c40f687d90241096621e82e30002069c0c880850c6201f4343868b0d1a1d543a387390cde1c1c35d872101e60efc12c89ab136e26b461884d504e2196c2798015187a045c24183190221096621e82e3032201f434587470e0e03cc1df868d0e721c8434387550cde19ec04286310a1e1a7426a89f504da0a0c139825912991a761718001034e064427889f301ee021431c863305060a040c587d5037e05a432d89408a1f10f4171819100fa1a2c3a3870701e60efc34687390e4217e42f885790d3a278426a850f09e11a7621e819100fa1a2c3a386bb010a18c42b38bd90d0b18cc4fa84d511e10efe04380850c6618c420a801907260e7413889f113ae1a144f940f3887a0b8c0c8807d0d16)))) (q (q (ReplayFast.packedGroup 6 0x8b42e585630b81054e1238152864f0c9c1ba4385885a18c42e285c90b96158c1c24153829a2e5452a843b0002054c52284cf17ca1eee21d86330002142424185050f760e4c1cd8b1d175227741e74b1d8c6618c420a4a45852e0e0407947bb887618cc0008509090614141e483d107be159c5ec4153829a133c31980010a0a142c0058b9514aa0f74119843b02a50e161e78b1d08b108ce21d8c1c82a7054403e829705522d7a0a6c00b099e11240a68a1500ee0004044800b16c2053600584cf089211040a68a1900ee0004044800b099e11040a683811431053600584cf089211140a9814d046a134c50b414d899e112422086350c6e054c2ee8a55029a0a941ee84450852052c2fc85f10af20e1411987ad82a201f21c2c001140e2ea452242338d161d1c38386870eaa1c541ee8633073628a41e485670906276428085cd0f75054e11984cf088a02240058001029e054c2698a1706ea0dc41c28319064e0ddc4db87ad130108ce00584cf089229540a682a5088a10a4044800102a201f434587470e0e1aec5af81f30ace28a41198b5d142d05362678449001605345e58c0b046a27ba5e5c4cf0892110431a8637029a17741ee8a55088a10a4044814b0bf217c43188579127e09b41398151175f2e5c5eb8a070b9a2d4a5cbc29f0552276249fc04513da275c2b38be2829b002c0a68c0b172e27ba0a6c00b099e10a4044800102a2053c49f8717029a0a0c1c089ee829b133c2248a55088a10a44a2814d128524fe267844914aa111421489f513c20536154814c8e2f007c1cd805d0cfe19f43a387570e0e1c5c1b1400b899e002c04b808f013602645d08343127d2e9e157808a974318cc4d78b17141124fe319894f162e26b4141893e929f253c14189f6973327fc141895480170d0c0054b938c6a18dc318844d086228e45c8c2bd17f5289e1ef83d9144d2d3e3198631082a0e7431b82af16822d3c0454b7394660f9c2294b6988ce178258ac19b172128b62248a3893bb0f7c1ee8a3d0a3a28ea4e6c5cd08a926d6002804a8f77142c22c4677975219da32dc4410892292a1b1c63307ba0f241b184528017066c26786330c62002c222841500320e7432d835b0dda09c413782ad04e61eec51c8a05144610c40128b93174e26d23ddc43b085a28b45b482d1004a305c02f435b8c6618c42228415073a0004282835b029618e431a89f313e210ec21683d913fe27dc20c8b15162e11844a2818b056626b41c8816913da0de43dd465b8c6600042228509090618c420a839d072600641ad89cd18161bb413880f3055a01f4343868b0eaa1d1c337870705a2277432d89de93bb0f241e883d90ace27724e6c63300021114282850b0c6210541ce839313e627c44e683d90e061c1c3aa87470e2a1a2c229807d13ee0a5c58a843c8017133c5cc869d0d7a002a4e6c0010c661424282848307920f7c1ee8ba080172ebc2678bcb0016134c517465b8d161d1c35d86870eaa1b2c33782ab000218c450289b504e609bc00a81ed03ee08ac4e68319063a196c4bf8117021926d61558633059a0b3c1bc85cd136a2c5c518400b8556066c03e868b0e8e1aec38386870eaa19bc0008bd713c22ea411682310016000c18c831d07a2011c4c0848316e52f5e03e868b0e8e1c1c0008633073625045eb80890a12141424183c907be0f745ecc9e50a3a278a5ebc6890eae195434387550d5e19bc318826d04e209cc008801503da07dc4e18023001a011c10580bb022e0c0c078895e92830e6c03e868b0e8e1c1c00086330c62159c1e884830a12022413881ed0241053603e8631055a0a04141826d04e209cc0f6814d0d0e1d5433d8b3d1295053603e86890eae195434387550cf625040118b7713c2250c1cd814c92831a243ab86550d0e1d5433d89cf12820e6c00f814d829a016a5e5c2ab033601f434587470e0e27d44eb89f3000218cc1cd856707a228a424189f7088214225d7c4cf1732290c34e89ff18160d6c079819b00fa1a1c34587550e8e19bc3838a39149f0004319839b175e0f7c1ee8a4f1496110428e8504975f000431986310792012c241801f004614244aa89d501122f7a33ac68b0e8e1aec34387550cde27fc60589eb06b603cc00086310cea0ab40f7865b04e208ac08b801506320c74086898a97331af45cc8bc717962eba5e8c31d000d2f2e5e48a2f13e610ac0d48a30979310cc21689f5035228ea5e3c29d054e27625d7c449033618c403e868b0e8e1c1c35d8baf13e62edc15c86a2977318d431b86310572171437785e0976f18c44ef89f305722f625d7c6330002112428484830a0a18c4080839b07a20f242b183df07ba172415c8ba193ee14744fc410193ea06a40804b9988922e562fc85f10c620acc5e94b91817e2e3e18e8656899f133c5284b778ace04825b9c11702250a0e1568282829b053400645b18b9a16c45b6c3dd16ca169422a4b6587ba0f3c277845296c30e0450a4b5f8002276c1c0c38106e12d7618c837496a30e745a7c0a7084d2d0621f80b301150b4651c82d114592cf600f805e966b159c5f04b15888e18c451bc7d90b8928a6215839b14430f741e54a1396b21adc5d189c58eaa158c36589c50b8527463188c0b04e2279c0fb82a701ee2742501c099011e251a377c6390c6e18c41368271011607dc37749d38792) (q (ReplayFast.packedGroup 6 0x236046807c824f18c4159880c8013287c004800b0002049c2148289172a0d8c1c5c63308520004282800b029618e434e8a310832105c58b851d08c2062c511895114660f943e243638002052c21d869d14962d041568c20851310a41448c3b14a610ec172428988522e52093c0090002049c14489e30166022c1a18c1e8513066c0938b9501e601f400580010c6617e42f8857905ca04bc1c54127824e03cc00e85f90be215e44f4800b0c6604bc0cd838b00f9049e0048443149100261b1812713b600240058289172a295450a86758c6617e42f8856709e715e44784289801611242228a1514aa285c2b3839b051228a2093c12706c710a42168431172a28e2093c009024e2e54079836287030ab404543638c6600042848483172a066c03e868b0e8e1c1c09886870eaa1c54282850b13be2c544bf848f16e504c61ee8380824f066c0048449088a03cc03e86870d161d543a387150e0e049c4ef89e107360d8a093c19b00fa1a243ab870f0d0e1d5433d84450112002c318813107ba28b4517840307fe15f400281268263066c03e86890eae1c3c34387550cde1124222800b026228bc4da83fe82630d0c0cd807d166a19d2004ca1f026200240058001172a0b9631985f90be218c451c857911e223d42d2834311ee27cc15682e4878b01f434387550cde012c001812085cb18c413682e5011504c60048a150012002c098801d8112002c31985f90be218c451c857911ea23c41a185a513e6007447b4131833610a40448631088e28bc4ef82a700fa1a1c34487550eae19ec38783ff000a0d0c093c9f3050609b44a5827300bd002600586330bf217c40938b950af200244ed8a55025f159c4784009824e2e5407983dd085a002c00086330c62066c03e868b0d1a1d1c39c87070e420e042418009015e04bc20a801701160ab42798131021d04be34587470e0e1a243ab870f0be217e42bc842d001604bc51083c507fe2ea21e7c9d70506250a1e2c42d001617c42fc8579025e1a243ab870f07fe290a097c633078a23c2004c42d07ba2e5434587470e0e0e0434487570e1e1a8434387550e2a19bc0cd85f10bf215e400586330c620e2c0048415072611540978a208013113431a852f07ba10b4005800914422ea42b3840513ce26ac2d28bb487170d0c33a4009801618cc002800907360f140248155136e06fc474438187920f3c1c9839b163a2ea45214127824e287a144c70503cb1d5c38783fe8267252414189ee824f0f7421682c10002066c09980f300fa1a1c344868b0eaa1d5c3a3866f0e2a1a8438381e509060a241c0838b022e049c0248005004228844b7856712bd0e2e1c5850b08a50e06005814b000218e41c0810f022e04ac0248189004624e2144c19b00fa1a3439c87210112002c31884f313662744138848b03da2ddc4bb41e58d161d1c38386890eae1a8434387550e2a19bc0cd808307ba10b4005800107920f3c00280090092055408b834302ca114c33a850b037e159c0f289aa8267066c044842d000218c43dd828909061c2c03e82a3054e279c4eb848b090a09c44bb89e5002a04cc087470b85121eec223808907ba10b4226800b0002011431986310d0e1a2c3aa87470e2a1c1c0928a210ac6170c2e58459099e142c1c581330f590e2e041838b03d10a26223819b01120f7421686310faa01f415182a70202275c1cd828304da0f244a182730e160a2459e47d58d161d1c383812507911eee223819b085a113431b87bb00fa0a8c15389d70506108a3ddc44707ba10b4226800b0002011431986890d161d5c3a386a10e0e04941e48483099e12243d6c3f51141133e528848b131112261c08137021d0e060cd80890c62005405b80c504e205541a187d4824b066c1cd83430201002e00084cf0016049404b809901360e1414f8ba0824b0e040928489024a1e9e000829e8703049452a82b1857e00045df429f85620e02092c125001628520a9c07d175603f20a8c6350c6e18c40a6c2bf17f5049626786330002053428484830a0a002c0a981510f4e1eb452a82350876280450d8385053e0f7c0c9812500fa1a1c34587550e8e19bc3838049000a0f223d6c633099e00042828509001617c431a86370c6217ec15e85c50bc2147424b89bd143d1e9e0a88153029a002c26787a714aa10ec3dd8b970e0e1d1c345807d032601dc1c2c63307091e9e0a88633099e00040a68505001618c414b87ad08661e9c1ef83d913ba286c20a82bf073a17143ec8a248f4f05340a98151052e1eb421984cf0c660004282800b029618e431b8bf9057e0ae450c8a01142e27bc20c8b1712920a440c589b108c205a413b87a6852f17e42f88631052e2f4a3d6c151099e18cc000814d0a0a002c2fc85f10c621eb41ef8a1b057e2f4a50dca190a3a286a3d6c151099e18cc000814d0a12120c3d6807d0d0e1a2c3aa87470cde1c1c4da83c88f5b002c267863303262fe415f838594322c5c4d8415182a618cc2678001029a141428585090906002c21683dd02a2302c1198a55046a27bc50082a50b9a116438d86f10d221eb2119c2bd070905461ee842d02a618cc2678001029a141428585090906002c5228a55172e0544119807c948b0f742168385052e0afc15c89ef13b607cc52283c907260e6c58e8a16948b18c438187090eaa1c8c38a86bf08b2) (ReplayFast.packedGroup 6 0x27cc21c8bc906b627ea0a6c4291771049650489ed05721bba03cc00900f201dc158807980f21dbc35e407982a201e41a18a1482031b0c4f5407982a228540808009001618d431b8079029a27aa03cc151000a049408080f300f2002400586330c6a18dc318819d02fe28e447a85a50bb223da0cec15113e505fe03e86870eaa1b2c318808d02420c640f680ed04de09cc166415193d20014080812501e617c42fc8579001618cc097800b000a054403e86890eae1c3c34387550cde0b4420b850d148505462f885f90af218cc4f1812f149504063b78005024a0404385800903ca27f2092c19b03260e141b1410182020494004825d00f2002c03e82d50d161d1c35d86870eaa1b2c221863116b22c8c18c85630b82172c16980ed143d04960028a48820301e40058151088606a414b89ef033601f40bf868907b21d5c4f8870f082e04941ff810082a301e4002863113c627dc50c82a7057209c4136819b03da09cc0a8414d8bb218cc31888f50bf217c447b85a509e501e60048a0e800b002431a8637089a0014214842d172617842168431147218c42148bf10b81001603c8005089a002431a86370bba002c0a6415180fa1a2c3a386bb00162d54115831901d900160048005140901e6002844d000201e415f837506460024502815100020afc1ba83190892277c51a829b033a0adc03e890913e501e6002807918160d9c50a4079800a285422680090c6a18dc2f0807883cb00045dc40798686001403c81e50c62171415c89fc83cb002c318808908920d8c4ef8a15054e01f4343868b0eaa1d1c36586bb03ca158c2e185cb16a60b4c13980ed04da0c645ac89f283cb277c5918bb680f300245024005889a002400586330bf217c431a8637000a177403c823514aa15e414f812f13b101e622680090c6a18dc00285dd001601e46058c19029b0a7c52a4079889a002431a8637000a177403c800b01e6053403e819b14aa0a7c500414d81e6113431a86370bba0f7400086330d0e1a2c3aa87470cde1c1c35d8131090614240a681e5053f173419241e5890600044f589b300960134001811704560c64089414d8be217e42bc863313b204bc508400580f2113400486350c6e18c40a68009089a01e407b80010c6600140cd83630a121414241850b148903de31a86370c622e42002c3dd0012000407b825d00fa1a1c34587550e8e19bc38386bb0686276c5ac804b009a0c6400281170792120c07a811312f903de00480f703ca2f1c14d89da83cb03dc03c83dd0c6201f40bf86ed05721a8c14f417f80fa1a2c3a386bb0d0e1d54365866f0c62275c4f783c50096158c00185c10456172c1ae82d281ef002450089ed0dda0ae44064079889a002400586330c6a18dc3188079181603dc11a85dd183205fc0cd836314aa27bc22285cd142e15f4479417f801201e460580f7046a306440183dd00fa1a1c3aa8715139a295207bc0790112000422480f706c60c9c5d240f780f202240008b7d01ed04b6506848b12f503de223808907ba00243188489088e01e46058009001627bc4f689f5053a0e6c0f2407987ba1134004800b0c6a18dc03c85dd025a03dc0cd8a55064a17340bf8a00864b18cc47b417f93b21a842b38ba281ef002403c8077001201e409680f707ba0024096817f05ab0d0c4ed417f878a159c52a412d972e295207bc6370c7200243188089029611341ee8079025a09b413881f7052a09cc03e86870d161d543a3866f0e2a1c1c07b817f08962ebc5278a4282ff0f7420d84550b9a0b42096c5f10bf215e431a86370bba24fc4ff40f793b22e0450881ef16ed01e604483dd00120004318844901ee01e40ce836313ce28341b8837506ee0c640968a1313f504b6044863104e209b40f68273171503de22480890012000407b8375063204b44f38a0d053601f448488a0825b0024096825502fe2fd415089d882ff04b4000808901ee0dd418c837106ee111c1ee800900fa1a2c3a387070d7605fc16a8b5913c10b5603e868b0e8e1c1c34487570e1e002c1cd8a29080a158c12d8bba82ff0224503839b0792122c192897a825b022400080f706e20ddc22383dd001218c40bf827104da00540f681f704e62284096829b13c2270c011804b0cde19cc3aa87470e061b3c51482d50ac61002096c089001200045038b810736008c025866f0eaa1c0c32883c9001a120c2458485017625ec5058963025a043a450c63101120f74000837106ee05fc136827300fa1a2c3a386bb16aa1a86000808906ea0c645e189d882ff18c44f689d7053601f41e289c50d0d03de2248a51088e02241ee80090c621a840bf827103ee20344ed8a0113920a6c07b480d889a002431a86370c622f1c03e829f0fb3158c3eac5e10b851a86223808907ba0024318848984ba01f4343829f0eaa158c38a85c30b9611520bfc44701060224004800b000218c44f689ef13ae0a7403e83c50d0e1a243ea85630eaa1d5c241848b090a170c33786cb0d4225e44fc85cb00960b3c244801f004209cc4a2817f12c11eee214842d08562d3c51747ad94721c2e2218a308e0b11242218a4683cb01f40f2868884670f7400086330a121414241850b046514361cd83fe87cb143427843638336067450e4009848e002214fc68b0e8e1c1c5148a21024a285a004c001053e0022144c51311d5))) (q (ReplayFast.packedGroup 6 0x262c4d989eb063a195c172c097011e0c9a098c0050002267c1ca80b3070100260a8869d000a049407981010472000431985fd0be2026c0048b6302c6096419480b7018e0ab411982e500fa1a2c3a387070d3204c41b3848b173d002604d869d000a269c4c8899d0ace002212cc6390c6609621cac0050ac90406123810086eb001411c8001133e269c5a08bfc82030014080838b011208e400086330c620dd43d6899b02c6005413889f30afa28bc5a08a30871702240028239000218cc31884410cb611144cf8a3b02c615f400a827113ed0dd62f881510bf215e40808089000a00042fd83751682292c4cf89e3148e159c5b1898309360e1624588e286eb0014092815101e6022411c80010c6617f42f8863106ea2d8c0b18329002a02dc0638271008a025c0478233064e15f44db8177129908ce2f885f90af20aac11943758852022400282390c62269c4c88bfd050609c449e81ed011e2dda080c2470201068e2be8a408203001408081a3024a05440798374834702240028239145a11140d1857d145d0dd604d8429000218cc1b18b6302c602dc06389df12fe259c18e811b1661011621480050472011403e868b0e8e1a641b3857d13c22604191896886cf262c4b7832313d50116214804513ae25e418e807d175623821b1c005133505861ee809b085200244c089690042046c371410182a205841238061811218c4319800102c6005413880c7016e2d8c00282390bfa17c41948061088a04041adc19f13162604168c57d12f1040621e809b0852001411c82d1055601f434587470d3204042b3898b12de0c8e18e888c85a317c42fc8579013610a400489e103eb07d44c0406196c617f42f883290bf215e404486310c6600040b1801504e210f405b8b7902ca0f7404d8429000a08e409282e505a225b403e86870eaa19ec38a845508a6144c12d806106461694193c9c102ee2552191c63311e10b962f885f90af2294c4f389870ace07d2168c43d07ba026c002823900fa1a1c34587550e8e1c54383845316da13bc4c58b8f13d50aae4ff856713ad08ce4eb897903eb0c7442c4161813610a40028239134e0aac0b08c0b17fa111409289a300fa1a1c345868d0eaa1d1c39c87150e0e1c845b683e482c300144d382ab07ba026c21482390c6617e42f885791322159c0fa8bfd088a058447841f5800a0a0c1ca893c82c300144d389910ace0aac04d8429024a268c03e86870d161d543a387150e0e2d920a8c005000218e431982b3024e0dac0a8899714322de40b180c7046600141a089970c6600040b180c712ca046c6038429088e112450b8a1d142a0e6c0fa415182a218c415985c5172a00041748ba682a3054409380050c6617c42fd844905a205844cf870516c60b944c142d1800a11240928429024e0dac15981a3054601f434387550cde0b42172c49b11b905861238160846b122c39e4161800a112409284470852049c1b580010c6608d44f0899d147e0a9c0b04235800a1124092842905660004319863103ca2d8c0b1801504e208d41518297854e275a11ac39b07ba049c1b5807d0d161d1c38384cf0791079600289a482a3049c1b582b3000a000431c863302a2265c50c8b7902c6031c11980050682265c319800102c6031c4b2811b180e08e421484470892285c50e823514290546093836b0566001400086390c6607940a8899f04b32de40b180c704670a5c0454151824e0dac0f28005000218e431981510466266c5bc8163174e031c14b4233824e0dac0f28b9482a318c4159812706d607942e285cb02a20a8c002842d07ba2e54119812500fa096434341e5800a1124092844708520544151812705660004319807d0d0e1a2c3aa87470cde1a6416881e5133e1c145b18163130602dc06382d589161cf44b542d1800a0004319899b16c6058c4bf80c712ce0aee01082b78236011a0f2c005000218cc00e899d147e2d8c0b18981016e031c245873d12d105865b18163130202dc18e865282a3049c1598005000218e431981e502c2302c4fb89930f762de40b180c702a22e9c14bc0a7015e063a0a8c00513262d8c4bc86330002058c06389610236008411c8447089205444fd81a3046b0ff40fac3dd091601240d4c3c916fe19ba093c443024d04ce00280010c6618c44cb813313dd05865ca81e505660014223844902c2068c0a88125054e06a20f2c08f0136253a0d4c4290566007452441a3800a00043198631133604cc4f94161800a00043198631132204cc4eb4151800a00043198631133a27d4099cbc502c504960cf81a3130e2d8c4d1401d87ba18c4004807d0ac61a1c2e187550b9607d2004c6651451001600280970132002400e89af00ee01e615f8b74803b1e9c004c76f0011002e3a086fd0df60dfa004c0050132283c002808f02661af4002808f079e00245cc80010016007433a82e4803b002c00486330bf217c42bc812f003900260048443024e001404c8001013623fc092400986d60016004800500ee0ac4002c00502c22852002c1a902a201e421480050016052c00086390c6610cc21c8343143a285c2828385162e106420b851d08c2062c4a48a2702d21f120d4c151000a25620b0c34302a103b6076816082a301e400281511876295421d838b146906761bc816082ff0aec508415180f20024000814d13de) (q (ReplayFast.packedGroup 6 0x1054030843f088a260c4f18a4709360c74245884c808b2f1c00e8005134e26544c888ed087602643408045163a0e744cc83d90789011600289a7087623b40548990803b00140008447163a005c1b789a48007001411c801d0006302c1ca8b6306b60114517801d0006302c1ca86330002058c063800902c22d8c21e80490d3a01f2024c0050472302c0a886870eaa19bc024857d05762582024c6870eaa19bc15d896e8007011400280010c6618dc1b18b630006067c0cb812512e62c5c0bb84228007002400e804501e60d8c319800102c6031c0b08b63054a00740798009008a0d8c0248003086e2952001c9110c6600040b180c7016e05845b1807d0d0e1a2c3aa87470cde1a641b38101000630bc4bb82b712bd000e03e868b0e8e1aec34387550d9619ec139800504720b3c2d281210462000c0f7831d00be25d4142893a820325ec4b1832313b10126319800102c6031c05b8b6305ca0e12022c01d0012001411c804518160e545b1816102020d6c1ca86330002058c0638b63087a1a740988133130225a4010811b00fa1a1c3aa866f00920f744ee838b0a0904ce319800102c602dc5b1843d000a08e42f885fb02a201f434587470d3204cc28485050906125c290815f01f904ce21e807d0d0e1d54353866f000a08e45b181510c6600040b180c716f20594220838b02661c5c2be8bff064e0de40e34131872a18cc0008163018e02dc5b1869d000a08e4098807d0d161d1c34c815102a615f44d9873d12dd054e4b0823513f50546168898a826326044b48a3f0236122c0a94101940e27b42be8a10808b007400281e516c60114092825d00c20e2a022c009003a03cc0f286330002058c06380b7002a17c45b181610d3a17ec02281010a12141424b85210966147425b815f0efa0f744ee8a4b13c625041724101803a03cc00481e516c60584319800102c6005405b80c7008a1a7403e868b0e8e1a6412c801d001203cc0f28b630c6600040b180b70bfa17c419481610d3a0404098891104e60f945aa856706ba0232098cc2712f604b432b410183ca2d8c0b086330002058c00a80b7018e011434e8151046619dc09840458c620224138804481530014318808904e207b4090822d024a2e8c1ee838a803b002400280010c660074157810101ee0af44cd8b7902c6022c06380a882030abc00e836316c60974004801d055e0d8c5b1800102c218cc0b180c7016e2f1c1ba850909060dac4bb895f13c2046c07e86970d361d5439c866f0d1a01f42fe85f10652002400282390c7218cc31a842b07f604040768b1707210dd600482af06c62d8c00081610c66058c0638bc706d630bc4bb895f13ce046c5f789ca86d70024157836316c600040b0863302c6031c5e3800792fe001c4b340a98c7202a2157c01d0012000431c863303ca2de40b180c7055e03dc15e808b015302c4054818e855f00740f28b6304ba00240b086330002058c0638bc717f20ae40a882a593c226044b48007863a046c003425d800a000431985f10bf6067c0cb812512e614242828521092d0586000809701322f045014151873610cc5e386330002058c06380b716c601f434386890d161d543ab87470cde195434c86bb02a2058412cc97712be16bc39e41618c6600040b180c7016e2d8c0f9800d0042255c18e8b5882a318cc0008163018e2d8c4b082bb12f100760048005000218cc31880890852110c224836b024a00745b18163002a031c13881a302a225fc4b380210236272a0a8c009011218c43198001003a058c00a82710346031c5b180050892049422181510ac605820d1c25d0e8a27b20b0c1611491054631a86370c621f52099c36b12c225e44fb80210f4104061b58983057625aa00ec00508920494221836b085202244ca899d133e266c14e801c8013001411c80010c6618c40a88009132e0d0452a8163180e005c063896502360404152857d142e105450a8429087e11141b58a19143a0f740d086e28203002409982ad13dd00260a880010c6618dc31881010012302c157825906ea0e54226841516a22e9a004c101000a000431986310012068c20a899b002e058a0d1c00902a203cc080800504720004319836316c6058c12c80b7018e0ab41c281a316c627d44bc819f05c90e164c589ff13d6067c18e8b6706cd0b96319800102c6031c05b8b63000a08e421b857d13ae25844bc811b063a03ec34d87390d1a01f404b808f135a05dc4a24131800a0494319800102c6031c05b8b6314a60d9c61d869b0e721a34172807c801305440798101000a00043198631001214242418131082a006400b839306de269c4c888ed08760f4438487230d7e30340028b23132504c608086330002002428484830a0a05440798005047217c42fd813116c6096424b82ad0a3a12dc259852106d6057c1c2877d07ba27742be89f6870b00040af8b63000a08e44c589ff13d6270418e8c2482631a7400289a7132226741ca856707360a041e8898f0e1207bc39186bf045900260a880f30202001400086330c6204940048415002e0e4c1ce836f1332269c47683d908760f2c38387470d1601f4047836b083224f2004c5f102a217e42bc80f30202001411c80010bfa17ec34e800902622d8c12c832909360ab411983e50afa2ea451f838513010f96319800102c602dc5b18005024a) (ReplayFast.packedGroup 6 0x3cc51f81250062028c08d85050a1201d429880950d5a1ce434686d100fa1b04490411b8852046a092c9b70c7225340c581690f8103ce000892d136e066c31c8633187601f44408687029e1d543e086a70cc2062c0e581c70146144c288811714762cac51e40778006001403b80f701e5048626980ec823718c4044826d04e62d5204ac50b014600c40e681170129040631880890cb609b41398b4c81ef000c4df86350c720e44319837909a62202079c6350c720e445e3819b000218cc49389d9135e05fc5088049141a03cc01880a301ee141428480750a6204045028567179e2f5411641018c6207b40f7826f050a271a07bc9af0c6202242208271141228140f6809f16ed03ce0cd8633128e024403e868b0e8e1c1c03080891799018631c86370c622e0c1364049978e066c31985fd0be213540768881065204d43cb81c5038613c403e89310e41001600186390c6e18c403b82b904da09c40fb8295000a0294030863100ee0ae402440618116110c2fc85f10c6a18dc31885e100c1001603b82b90c6209c40f6826d04e6000c5e3819b000a278450389b706f202745aa83c102990016001863100ee0ae40028049810e0efa002c6370c7218c415c826d04e207dc14a81ed04e62f1c0cd8001029a0014224808b014603dc49340058c6a18e41c88bc7033618cc07980f70146022c221852f0092278c4d5800513cd01260cd8bc700921a2c3a386bb0c6a18dc31887d9045903de000891f05920de45aa40f3800218cc31a8927135e283405184d50116110c2978289141102a61a189f4812b118402b407b88560b1203bc34313f901d625b84b300ad01260248a091372291c04e8c2a809310ac03e80a1013e26ba002c37909aa144c43f4003800217f42f886310bf6001404281910006265c4ce891d13220a9c0248565134e0a04141826d04e210dc4c7893d04e60044014805f012a02444cf822f131a13b40d38143065225c44d08495063a121c4264049810e2e5200ec4bd0a61000e00185f1000a021c5ca85f90af217f400e89e114862ea40548087172a290c5d485f10bf215e431c8633034e23c41a1814f13ea1f6c141818a803b00140438b9501e617c42fc85790d3a064404286390bfa18c407b8329003a06ac52a804904aa0a04141826d04e2062c13981ed00ea01ec4ef897713560f3c4e1839b017e05a40148091001a01dc02d407b863a25fc4b9893b0ace0244090407593d22c94319884f029e1eda024c04900f627a200ec5fd0be203dc1948005010e2e5404286310686007403a826c81ef00140438b95036a03da054c32903e901ee18e834312f101261a18048803b00744fd4075815201d403d40a98be217e42bc89e90bf617c424d863309a6213c4248b25136628e2002c005055a0a0c31b80a9084602cc220808a815302a407bc2510be217e42bc80010c66248c49b892b163204ba054c005050618dc093842280f70b74076407791be19fa02fca2b00bd01d626a890b063a279a024c6330bf217c44f985790556134c427404585b2022a002c001000a0114128804880c315d42e1404980020d0c494404580020944492401d8bf217c44f9857905561a12004c00905460a844ed4009852e27ba002c2511239000e0008251125100060018001000a01da003c7390d290016158800080071e9c000c005000218cc31880090006265c500834116c6058c0b08015002e02dc0638007142e105450a80890852111c21f844504e2200c52a8a1d034204b2003c00500060d044cb86330002058c0638965023600240b08c070472001c4ed8c0b13de068c2be8a55003a272c0d08195143a26c42248b1701ed00762198a14800f00140018341132e18cc0008163018e259408d8b7902ca00240b08c07176619c43ab867d000e06544d8817700ba2522003c009000628040028341132e18cc0008163018e259408d8161176619bc3aa86970d0e0a6c05b807d01fa10a421a84830a122872001c009000a00043198003000e302c0d1801d008a01d403d8197024a11142848505163a09742418393073a2d8c24789951336269c4c68a270a460f244cf870316360402022c6310c66001400085f10c6a18dc2fd8045147228144cd809916c6058c00b8415085210fc222807d1462177451a849b0d0e173414f875511ca1c542778456808b18c431980010be217ec024804516f2058c0b08017016e031c20a8429087e111424d8061015204b603e86870d161d543a387150d3204044c182d5148d04061ee89cc8153262c4b78a4b0042046c4c2406182ca001411c897b025a258c4f68a090042046c1ee825b12ba20040388946808b00140008633132a25c44d38099087601f4343868b0d1e1d543a387230e2a1c1c39d8045163a0e4c1ce899907b20f24241848b0a12268a024c00500022d8c4ca89a7013210ec03e86870d161a3c3aa87470e4619bc38a87070e76011458e801707260e744cc802507b2274a022c005134e10ec4ca80990c6a18dc21f8445133e17744d185b1053d00763188447057a28dc07b40078c66000c0028001000e01d403d8125088a142458e825d09060e4c1ce8b63091e26644cd8a27004a06a4025400780122f1c319800500020074502899b13be02645b18163018e001a00ec009000600743188633000217f42f885fb008a2d8c0b18329002e))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc07d415d818e05721bbc6430c810dd62cb85e086e31b642f9812086df05fc182436b881e0aaa1b3c62109350d8e32582e70bb10d6e3248640869b0d343204341881e03b2193c53f00f50c9620780b68647150c00d431b8c7e18f42eb43178c1201da172c64b0c810b8e169852e85ab2d141be42d383b6074c045427d858e09f2168c13f03110b3e178834a859b1d3439942c98a6e160a14bc63f083d071e0e3829700b50b1618d8414857b151403d42bb89fa11dc05b42b7835a03340ae42b18b421092157c0d302b90aae23b84f5016d0a2e2c8828a846309d40f88230854b01c40c540758a9a01d2151c38f0712190214fc1b502190a762c980f6851f06dc14741e183e209840f0820c853716d40454297973a1aa20f6c1ed07790a3e15f8b26851714fc07b42898a8a15d2142c58f01ed0a0e040807f06e10a060d18b7a84f3038412ec007025d096639b804a80c7118403142398b2a0a3211ac28f0c7e0a2a119c4630bc108c614c8bb104c108be2c9864083eb06741be41ed87420e7c3024125808e2dac09241e5857e0dca0f0c1a90d8900f601e80f083bb0a9c58a40df8176037a094c2a1025107361f38b3283971d3c37041c38eb21b22096c747025906a63a386b283471d5417141278eaa049a0d0c7550e19067637e86fa82ff1bf436d41778e7e1cd20bac73f0e59058639f872882831d6c0a0415f8eb61cba0a9c6f10e350546378870082631ce4098414d8e721ab20a1c7570d6105063a185e882671c7c27541318e3a11d2006c663001904be32e800c825b196400641278ca20032092c0bf17190486304855c8237182c18b41018c62162207dc63309bd03de318858c81e718cc27040ed8c66138a05bc63309b902ae304855a815318242b040958c12157a03ec6310b1501ee31885868003000449440778b3a190203ac54b0035018e32485e080c30d4c2d0828c80bf168420f404997361a92004c7550d3d000e03a800316c60004004892d142e281c4c08249049e2f1c4f089cf063a07bc11586bf0e461a0c02481a502ee2de44a68165012609ec014805a8093000c03a8009000224b412489e1049e273c0f78a17178e2d8c4c0831d04561adc3aa86cb140e052c11c89b7013a0de4166825b04e624444fa4009829608e45b186390bd618cc2fe85f10c6e01ec124824f065201240d28177015605045bc8163052a05940ba800f12220c5c02b80091312017c3ce806106ee07743668633033e018c5aa8429086a0fec28289e7063a1f92031c09312a501862f585f10c6a07a419f84bb0c5d017e00489d912c6251c4e389ed184e00ac13c81ef04561afc391868300c5012650f86350c720e445b185fd0be20ca403d814b04722f1c07683fb07fa02a40cf80b7010a01fc02489af135626a418e850f187a1afc391868f0cbe01f404983cd017201da024c19f178e2d8c0248c05012a02741bc807d16aa1a1c1398755122223bc353816501e50126024806100be0de43ce8b5480bf251c4e389ed04f2017a05bcbc7015218cc0b180b7018e03dc4d589a912b60c740f7802b045600344dd86be81ef18cc0b180c716f205940cf8bc716c6025404e837900fa2d5434382730eaa244435380f3838e04645f4827512c102564ec8963138e309c0f78b71012902a65b1897312f625d40cb809d06f22d541398275122225e203dc14b04722d8c00086390c6a24a4493891b00f60a740cf83910592247c0548379122209cc5aa83fb033901ee0d28b7902ea05940bb8b63000218cc493891b10ae245c48c829d033e009c079805b0cfa1d5c344807b00fa24bc21a8b17126503ce000827304ee244449240a996c6000449382c91236247c0cf83790152246405c811901e606c4499843500fa1a1c34587550e8e1a9c34c81cd01f603f418c84ef01d903ce0008b63123618cc5bc8165038e1aac35687470e721a6434680fd00fa120c21484350a1224ca054c001124a249c31c86330c6e3014063891705220dbc13b87eb0362133449940958172046407d40778056003203ac2510009017e014805e8093027404889468007000c1248005800224d2001c9a5143e000c000863303362f1c002804900ee06ac58b8075125a281c5218a3b086202842e6807d0d0e1d543658715012a050405581e303d2198428580a8812b2e145034075800600140248077035618cc58b807514aa283c21b8bc70336000404a892303c2278c05581410b9a078c0f486610a16015c1e984590e361bc4348807a812b000c00280490c6601dc58b86350c6e177452a8a0f0bf217c42b88bbd012902a602b83d308b101d631a86370c662c5c2ee8bc7033617e42f8837700ea283c2b88bbd012a07844f182d30da61c8c347807a812b2c94486407586ee18cc58b81ab000224dc5088a4b0156093c21580a113aa01d45aa895504e609d447789ff03ba040428240779482000c0028a550bf217c431a86370bb215c452886330c62135419288f50b4a23c203ac9d5012609ec5aa4049800a000c5e386390bfa17c431a839100ea01244f08a07136e0de404e80f3147e06d41948981063a20d2024c075000601240da85fd0be20ca431a863907220482024c6350c72000c1c88005000203dc49389af02fe012450640758c6a18e40018391000a2f1c0cd80010c6601dc4968a07148626dc1bc809d0152) (q (ReplayFast.packedGroup 6 0x723e4c46107e91f1625088a88f77106c0c6436f86de15523dbc61d0c0a023e2a3808e8e77152439d47ad89421fca3d3c211043a006a3d0c599084d1e7610e811a8efb1df4316458d8c2616323cbc6270efb2c2422b476f87f20b223adc06d031d1d660a581888eaf13943fa45d38a6e1602005c00b0ba51be61638b010df20dea3aac2ed04a51a2e22e868a8e9f20fc3c280f5115109362f0824d07e11d360c4818b006e03c23a3c0830a0d12b6256889c8df319a437c474588f20e9a3a1c4790c09089e075822702351d0601d818c896b12d4055473f89ca22f239ec2c70ba10b460a282d08e7708dc2ba47398b2e162a39bc59701511cd601a82528e670884054472f876602521e6c3cd0c511cb646484ab113d1ca64648723895e1e3a390c2ef0c260c7a38ec71d10cd1c7e41488210956206a38ec4ab10c11c6e2208407083d1c6622285068e272084335c4e5103d127e389866b093d1c5e27288b88a272be4559851315f51c4e45388c7094a225a24fc8b1093e2272388c6130c1e21622b7c53b0b4a160211dc5750ade08ec2e2470f8c26184441940a58312063405281e88e1b0b1c1bd470b8b2e0dda33bc59d0ced1c2646184e5116d1596585874b0bce15921b7c5e506dd1c1e0e1874a8e0b043424d47038b4617622bcc61f0a92181211fc5ff0bea08fc2bc47019612189a37fc5430426048237ec2370a92080a356c5970d591bee41d84e510791bc637884e509ce1f2a378c8b509d21f22333c6670c511bbe1e884d286ff0b041bf468f8d1e2192376c8bb09ca231a371c04107791636177858c8dc31a4c35046db84961782369c5350c1e2c2a368c2ef0c2a0502367c2e90bc10c8e054812107760c8a366c4e910411b2e27488c88d271a4c2f046c99846178234fc69f16051b0e174808a8d83119c297437f83760dfa35fc4670a551af623385d6808b0ba402246bb8c3a124235bc60f0c511ace10486b185de0c12356c6430bad1aae2b982430a1d1aa612385d88d4f0b0414646a5847a15d21d2c3a50a9d10fe21f84470bb91a8e30e856e8d43111c2e4469f85de1c4a34ec43f08d9197e1a7865e8d370d741e24699802a005c138808908291a5e0a582ce8d2b005c00980f08d2300540b1468f89ca219a346c3b50afd1a2e232808a8d1311e400d46878c9214aa342c2e105291a0e0e7808a8cfb111c15c867c8d0308040fb81208cfb09c400c84148bb7183c2ed84ba8cef0ed42664675816211b2339c7130c5919c622385c48cd7128425588948c5f18bc1bf466588f61812277c8f9121e229447383c309de2bc21b3c47b02160d9a1bbc60706ed198e324852e870b181c1c241fd859e07f417b46618b4a233a32fc2dd052919761da80948cb711941db84268cb30eec11280948caf086c0544655843604820a4c0550291194e19e84c28ca312843bf450585be0a521ffc6131029028e04d80a2878312bc28242cb872e0ffa119c44d078100a601482ca81bf1664119405d8246037a013c02700b90c9e2c8832681ab06c406a42b5856a2c32322c2510a1d18de22482b9011518d600780170779176e166862a8a5b18042ba44d98a7e164409043e78ba60f2c31643e3816602bc29643c187ba0f8a0e6c3c114de073453843c18bb60f9a023c01f008d035606a84d881ff2dbc07f415d83620572047c5490035011e04783c1008d170e2c9854b081a01ea2e0c5c10112170a0a1c1430d71149601d80728947128c25488c689bb183c29a84dd0c5109662b38258838f149432040918122071a317cb450c59185e163837e87c72ba41f18aee80bb05c4048805c8be3166409045eb87aa29aa2f4c5970999177e12d8afe8bb70f7c1ee8af88b630a8459145778aee2afa2d7c61317ce2cea1f3c3e715dd163631381410e91162e29e81208b1317fc2f984968aef0a9c5e843098dae0c222b9c5770be615ca1f3c3e715e5161e207807a8aff168403884268acb1b5c18245618a6a154a23ac4750c59157e2cb80aa88a70dbc1c4438b86ae0e2a0cdc19903362cfa154c0d30192062212cc2a90459028e22982590e3100c601880a300ad0ffe21583ff075a1bfc388455d8b7a15142b7455b810602042e444d989b2058a288c39d007e006a287c5db0c76177a286c407057514160e284f385aa18b2278c3570316063c063816289d7019c211415f82be1b52271c3f90afd138641187cd01ba1e1226fc64908ce14c226ec74b0e4e154a26ac6210c09134e29b8552899f103c21244cd8a7a02aa25dc5a50a7615fa148c3570b4201c414844b587620ee400d448b8a6e15541b7c36f0e55122610b8234890f165c3204485843e048223ac74b0dae095a22cc2ef01ba0c1a22bc5370aa910f630b8b388697096c1a58581087305dc3754429864210e4314416d82da10a2202c613087905b62028a8302da29da214c429153510f6190862b087319ac3a9434d8c160d3221bc47701d910d63058b4288532a040b88a74880b059c0b48a72880307fc100860487fb0de420a43fb815e06ac04543e583ee09aa1e8cb090c510f3e02081ec879b0b342c043cb8cd21d421e2c2d516050e4630d84b507210f0660b805a877f1674055439f805a03821cac59302010e4e06981628723191436c438f810602042e24115835a033408a438b80e2063a1c4c5350aa90e16323864086f3) (ReplayFast.packedGroup 6 0x90e2ce8242922f2c0c59b8afe9223087c39c490b8b422c4a484c59d0b15192e12485748a5b17dc296434d8c960d32191c59d064523fe00c801706010dde2cd837691e3219c27487bc91831c0426948b589d21f32179c353042e0a3206dc2f301b60c1a2f3c61317ce1ac2182c5e7060910be21780a2914b0fcc20e83f491131f4427388bc890b184c24243f7809e0edc1fb46a7918212bc3c3436786ce175a1e6c53b0b4a0f3226bc35d15fe0dec12a86a6882b0b040b043a38746135c20a487f8192006a0aec0ed02ba02da41dc20906dd048610d859f0241041e083801a86cf11241b347ed8b2e175a3ebc449088a0af23ddc7ed04b62222399c6330c8119662a2865880531ae45ce802881531674054471b88ce107a1d3c40b074d1bce30e873b0866006a36dc2b904e119b657f835d0cd91b265c381548d4b100413546a385ea0d1a350c29904ea2d52087c0a5034e0622066c0cd021d19f6089811100fe003c02b41bf8cfa220c3bc81bf0f8119f633e87d7037a1e6233ec1c503821d9204cc5910131159e098812e825b18fc2f040fd975a04b423880fc825704ac2b2c0c5022106ce0d9811286df15942f1836e8acb159431444338a8e15d2209c767095e1fda1e4c413016d058629b816102ee19f42aa439b8082238a136c43307360f22100c26d04d6080403d40998a7e0402025c09900950d7e1af837a887710ec0f785668d0b0f6457543cb8ba20f2c314414185e2050218fc2f506ba0c7a33ec5d3040a09541464663880209c232cc58f11e117b603882b0844f0d5411345e98b4219622ddc5850cf900a60498028899f164c26745438b3e150a0cdc1930335159e2b38bdb04b113e6019805689df0d4c32044d581622fda242c2d50c510d9e15983fa86371b242eb42438a7a1212081c085010e171203cc59700f202d61aa821f02421804113889c80f3165c03c835700e2086c3424079816a01e42cb864908ce1a4c2eb85e90156107c29f86a080f3165c05a84670c92178417484d50d2601e41dd86ff0766006c08184c7063613e41b3833e8207165c32485e105d21a4c2eb81d701c6198c594844902ae20ec081841b0bda22942e4858b0a7a090c2ba44d58c9214ac29881d316510c6e169887f011502d605a80790776165c37f831b015202ac30085f30a821cfc26a801b0fea1c6c28381b5067e1bcc23d44d58992162400d810b067d0c6e05a84c900f20eec2cb86ff0766006c26a85ff0a7e14f42ac833f0e7e1fd40ad80ed0836101c2778507010a06ac2e4831a89df042c2c444d5816a1cfc2cb86ff077601e41d9801b08fe056c0768407081e105c3fa84d50d4a0cfa26ac5970242182419f84d50a0e02142e4824b0a1d11ee1228328820f219445a40b58776165c37f80b5015617fc3008541020d02d61dd85970dfe0ecc05a85ff0c02041e39f801b01c61fd40ad80d701da041c08184070a0d0c9e12881cc83fb16e4351418785b216ec28740b58776165c37f83b30036048419386090e6618f40c3847f02b603b420d8417080e1a4c05a41878c7a061c102832f049617842ec841d08be11a441d808b0b76127c26088ff09dd061e31e820503fa061c20e86da830f038c08385ed08f6061c0a2849683fb18e40a580d3116a20cc0fe47338776165c37f83b30036038c39f847f02b61eec07645ed8bea17dc06b41fd91fe07f21ddc59707761cca193c5970dfe14fc055812107760c9c20d841708120d8c05ac8e31076022c34182e901690d8e16c85b70a1d01e62cb860906a2192c17383630bda19042f080ab083a105c470807900051a9630f86a483fb22dc0fe456d8ada181215dc0b701da0aec0d8808a816b014405a48ff90561a7c42345438a8608540904163834a058a01ec18f0316031c01e48f7807e03c2450c8a111251d0e310874291eb156c2ee415f82be1602479c27506f523c62d981008ccb187433248ef856a15ca476c0e700851a46348826a89ab18cc43284d491d710dc07988e98882141a18dc59701520c8c20b815b0636062a473c35d10291fd60ad87f489ab11dc26a42ad855a0acc080410f835a043a472c1ad019a0432470c18b031e23840638beb007e000c471c39d003503f605c80fc91c3006400a863302c62d6c04388df963a000a3e5c07f0f951c6638c80ec857f0afc2e448dd82ae06240d380d6916f22dc40848a186ba217a193c53f0b2e0c9c07b81f71141231e205841e9187056407d44ef8a0213ba45cc61f10ca1812447c25b111d1cfe39f88c8916f096c48948b58c421992452c5970a7e03dc34088a181ee16dc135489d824218042a085430236225e072801a911b0be417d801a90cb0bf4432487f89f6198a432c2ff0035215e3bd84af112d0d0e5668ae306862a82400c801014912b63c684ad118d213e0ad80ec909305640e781889077055c07181cf030d20ce39688da89df13bc480482f85ee20aa0fec1fd105d207e03884228e3b1c74438480d908e2bfc43940c98192032c30248038356141a341c1d50d0520060d581888cab14fc2ca86548feb11fc07d47d58faa108a3f8c76d0962206a3bfc4b10efd129e3f984a50fe11246458878d094e227214fc497053e12422c1c25507f2160a1b9c08100fe0dca3f5c4b307e51f9625983ee8fb3118402a84bd07ed1f5622282c48f97020c284401d88c2))) (q (ReplayFast.packedGroup 6 0xe7449c413386ba04ca4a2c25b0ba505a616381689287069c08949418106021c0f1416382c6063249fc8e1083d24ce3588b3b11cb081406c837e8efb1d4c10280d9033a0dfe1c5837f125d10e63be882c883f0d5c49f410f91ca043a202c6cf0235055610289328267096c21c400985ea229c1ae840503360df405f816b02aa00240994013883e01cc0098b2e927f16840388292882b19a420a85d0927b01c40c6493b855a029c17643c992460f2400d49398b26108a0b1c163031d225e0758896869b16641a6466f8b4a1cf2025cb890cde012a49bc21f09b1159e268856691e70d744798afe8797183c1e549358c92119c1ba493385c224ba1e5c5a5079524c6160892f86ae01c42d08294925b04fc1c5492b86ba0df2494c649124f166c27747ad8b0e17fc192474184aa0772342c03f0e8108ce1198a6f0d0a2bba2bbc7cb15cd08ce119857714d917ee3d687f6851b07e41464589893e293224bcaed15e60f5457c4169954e29ec0b48a9c820f188424b85890bf6180c083484d8c2221323a1c59b00c5146e36e831e820f1d0c08344a38946146a492c6330c0a248e23f847d003514ae29881ab0a550af629f82bd01ed1606314874b0e620f2c13a8580879b183c1e6446b88d61772150cb0511ad07ce0f982a104c1248653185cd14dd067e23f80d681ff067c18e80ff045515be03f808708d90b365a482cd0add21fe019887e892b11dc24a491f875e231a2b8c64908ce178421180a7083d14962fb86010ae1107e2118525083d247613382028747103c1d1491986ba1b944534915859e2cdc313477f84360b8439b85d90a8613641ba841d0efd04b631e812c856f0d5c15b8888857b16fc15e485190a2139c3dc48e1841e086400d48bb913a1f02366c4e711750b560de82d4856f238415b84b706ae0d4c36680dd8fa21e3c06e882a8d9b0d4c15b849d0d9a11d441546cd8d9a236a15bc8e106ae0ada470c3570969237e55e8129159122c659b8b02914f0d74351489d86ba1ee2366c357072212d2365c6cd0f6112d636587d089170bc424542ff8c020bfc25a42b789ea0ada249c4f50d7d0de616b82df01150ade23b8379056e124a0f0c29903c117f630085f70bfa180c20081f90db615c2218c43101452136309884c8caf1874328422b854e08aa246c5a10cad02ce059848c8e37166438d44338c3a10ca09ec3ed027906b60d68b568ef70d5444e42bb88ee0aea32dc63911c112463bd849080cb019432d40ad827602b226dc4db165d1afe32486be912b0d7421e44878c12121a1bbc35706ed10f617a843c9103118420f45c5889217123acc0d90eb11f5e1ea87d68caf0ed432b48578c3214f42c582450ae9207e1ae86a302ce0f12360c6490d811f5e29a856888a7082422947cb921e24542d289128f1b0aec208808b09ff13fc461477f8db608d22afc53f00f205761da855e806f103c0ae847f01de00fc01b84ce81ef03dc03d82b90b8d1dee3bd84a50efd1dee3bd84a911290d9e1b385e08f0700fc1de41e9815e07a2392c497018a0a7a2aac2f5089d0c1610487270dae0c142aa41c9898617fc1a04195832a072236cc3b501511b3e008801501dd006600a801906460ef2361c0eb01ca023a35ac03f03d91aa60c5803703111a2612d856e8197032c34444398b0210e41a246538c16223446f86048ca312e424b45eb81ee106c14945878b26161a2ebc01904d609bc15c85c2827b04f405645d58b320d6a2dac35d037a121214dc5b7053515e61a9888d023515b61ab81888a3b168427744a38946147425788a68ad71184213451d894622c228dc78d0ca21e0a277c60b09dd13e62d285ce809301240aa44ed8b2618742fa8341064a05643eb85068987103c14e44ad8b42207a247c59f0436162a172c35105c9123615985d505d910b625088628827165414a422b863a08aa1d1c59305790c9e2b5856c847f0bf411f857885d315142c28570851f11141d14241895a215c25884ab0f0507ee44084e70f8107d625788be83bb166c17082f28323222c1ae8858824b21541ae8886823b1fbc1ae87e681631dcc1ae8778811b104c3fe4007800e1ad2011c6070c8618c42c78641004611342768643011a1b6424e851d01620474198833b067a130c247884710e61e3c46481c50a362a445518725063a07d208ec643011a163c35480230c861b6428e86310b6e16cc08e848d0ca5047630381fb06620902058c51d016205141c381ab03d102b605684f8812f211c1ae8872811b008c233861b0bea1104596850703620d02011c89f0c86163c2f08251011a025c0c8802307ba296204bc6430b1e17842eb83270b6a1a4c0da848f0bd6022a046c58f0c86175c2f0819100460f740468a6705d20a3a046c6430b1e064401183dd0bc2023418e824714bd02362c786430bae16d434985e103220fec01183dd14ba065404f842d05d2091c5948a5f0362296c15381dd07860232011c58f0c86175c2da86930bc20fec5378ab1012e1b0c594828f036a06c456f8a97153e0474367824b156e008c09246cf8bc20c741238ac08d87190c2c786ce8bd71f2c48c85068aef0f742f541918b1e190c2eb85b50d2617843618aef123a29b404d858f0c8617840c881b5036e06ac54a8ad9155e04741238576923b163c321891b84a2178248cc58f0c86178427b82e91651) (q (ReplayFast.packedGroup 6 0x101638786270e961c9c20283a909a621a2202c625098a118c1f7428d851a189a1fec8f3100d0f663df84e910e90f1e29d85ad078e15a21d5c71b0f761dba191c5a50fae13e218ec64908d50b8e2f785fc854f0ecc19140fd88ce1e82060c0c101f90a4e23b878c8033004400c428d8e961cc4393853709a6115c119c3a9040a08b620f85830bd908ae1d585390aa5066600281438c4a0cfa093c77509622182002c335000901a62d080690a09032e0e3842681732b6453383d915a9028e14a829305ae09c2002c33301460cac10b83530c16158c0028233017210cc296861d02361cec2ba88970bf2032c0cc40b98146085c1a982330a5a046c1958565091e09cc1818563017221341b684a902860ea417140b98146085c1a98005046614b408d8625098a1d0c23080b9024e098c1d3412784e21b3c11584ac8173028c195884d093a189c3a886690c4a13143a1821700c2236416085d10b4615ca002c0a3091e085c11980b90866049c1958625113e09cc181856306da0014210814395862b8c55c8aed03de0a9c017820b028608b2002c353042e0a34119848f0866049c2d0831d080a13241d3829300de00121d3c6db0ae50c7610b892f0bda0b5c115c6710ae500161a985a10c1600142b941278b420d4c30583bd00de00fc14985fd023502e6195848f0c4a227c10b835304e60c0c24884c715722b0c0f7812715da02e4017811b041615943578a99171208ac1b68ae2824f189424884c7042e0cac247889f0752213418e82e3001e005c0958578817300bc305830305f617f41878111159a2a3c54c81f10172082c357812707561d3a119c21703f2091c0304005871e015c00281c704650c76088884d05c612c425287910dde1e4a171c36d15322b0c571831d024a230442d428d8b360b8414680310529061e0df8aaa8147090c19583350145043e27488ba81470ccc051810f030e1af42d1884d0952189c3a587310eae0e9c42d89450fcd061e324861d08ce166435e894b030e16e402284fb0d820b8c0d381a50ae20ff423c849a821f028c2b186250332043c25184c50ca70db42c0464b876e15f60368042821f18941b6857d021e13242c0c09715c507f630586b50f3a07b2087c36d0c3a118c08786030c0207f4325819f875e0edc329410f88c6187439d810f112e1b0c1d7864a821f18741aa811b021e087435582450aea1bcc2ff819f11ba2fcc24d457d8c3a182c24e86c903ea184c14f873b12b6081410e8b0b0a6614dc49287088147028c46c44fd8a821fea051c32b066a028c44f84210666211c11dc61304751086258878e84ff09fc383862681470cac051405d95422a3c559805d14e1028e19983350146211c1d3c84d095208ee31380a58e961b9c41e40a3908e028c05288d508c21f941d486130dde2332052c73f06aa187439d84ff0e0a13f411d83a70c021b0c052811b02b61e9a14bc7e90fe622543b340a386661c9419a850b07a6158c23087ab109a18a43a587530dce067441f80a30ee220c43f18617058e06f444e837a814721343148753033a1d2436e874b0ff21a6c43683a90c521d44334874b0e621c9c1b684570a6e0814017887f07f2108414b8bed080a09bc3ae842b01462984533857d0b02047243fc88f05911a6e373869a8ff318a43a9819d0e921b743a586e70dde21b434dc4a90d351eae23087e50752211c30987ab110e1bbc43647ab8c2618a43a9819d0e921b743a587270c3a1eac2a985330aea08a418f47ab824a1aee35d837a8ebb173c57a857d15951a6e309869b122e0d7418f894906f5192e32583f08e4b158c0ccc9030de223c430984cb06ba0bd431484850e961d2437386dd15fe229c0cc831e8d371504453835d0d3605ac3d5843d0eb9032e259861d01950e9e2a383af08fa0e9a35dc2c70ff1032e39285ff08f2032c43f86ba89eb12cc27a483d91aa21cc2ef87fe8fd7087c36c46bb807e1faa27ac47709ea1aea364c83d095e1dc235cc83d094220e20ccc5b1064206640b580bf0d921ae20f2c1af03c90a361468252907f20fc46587f90bbe21a2308c60f0c2121f602a83f08eaf1d5c42a41f583ea1e12172c5970c120b923bcc83510fa10f43bc488f911e1fba382c4ff08ee1fd4382495b86aa0cd414f811b01d6032c392429f8c060bec14f440585f21012425c3530b36077410b82e115fa0a54129833500611846308861310951dfe2cd877e92b3086c49749578dce0674479469f8d3e08144844903907a1ed627487b4901312944544757910e240c404854184b6245a1d9c54107650efe3ab87f687670ecc1df4955819203ba432c683031d1f661da87d8820b219400d810501c6067a110c8c5095e1e2a109c2210426006a4a9c58b0dfe088400d44ab895623121adc35506b514be151852e89ef13dc297442d885a219a45fc597084d138e35e859909c615c2370c6490d7a166423386e10ae1138e2d184e289ff11dc27f4201840201f23a3c07f0e8d1f163e288be814b225c05246bd8c92166435e474d8c92252a39ac0410e691d0e1708742895322cc254878e82171fd43a641078216041a4a8c63d0a5d067e0ad819e811f023c49248b5916a22fa3dbc4790f6d253e06380ee929b2cec4164931840a24c24a5c59916d1125627a84948d471b9c0b586a292930b1c09449478b7a16fc0454939877a) (ReplayFast.packedGroup 6 0x1d2c36b893302260cd441140918446168408d80910c021cba048c223023615e430085e8802712dc26f846709261afc0ef80130fa9007e00f809080c3184c0528628803b081426b4007800a0cd4003882a8013206c252881c800f001c004861310e618a43a586e70dae001459d801d00c21f6409587c7094a1f0a030c5e7040a036a00ec61310e618a43a586d7167603642f38205000e00243a9819d000a045c0b280bf1266036c285801d00c1036e31286d9093d018606d8061094d036e45784a51135001e415800910e6001408b85510c2618a43a586d716761b9c40f800680c3184c3148753033a1d4433486170e7a0b1c580809f0b52169c0308666817f0024002800d8c4a036c03c40078bce184c314874b0dae2cec01582ef0e921b74373854106ba229c48b8321017e07c4106800701c10026439800500120034415402f903a1284410400d8c2618a43a586d7022e003459d87c501b200bc00e86130c521d2c36b8b3b0dce1f34095c16f114d00be4048898801321cc0028131025600bc28586130c521d4c0ce874b0dce00243d8402f822e142c46686130c521d2c3a9819d0dce0024017413182561b2c0958873000a045c45a86130c521d2c3a9819d0dce00bc274800989ce0022095c12b104621cc09586130c521d4c0ce874b0dce1b5c499883e825705944398005022e00bc30986290e961cc409585410fc100be3098797118200bc314874b0a6e1b9c36b8b3b040e16340d3847108e609e207cc36501f20c82097c35d114e059c2424045808a177208ac6490efd036e23183b510f900760eb84bd029204540c4863d003902f619a8005800a211a006c6130c521d2c36b8b3b0bce00ac17785370dde081c05e844f01b6139c1cc812f001a04c40a884a5075900163c788730286001205ec02b0c521d2c29b86ef040e113c05e839904ba0e7a089c6290e961cc408941438c2618a43a486dd05ea0d74190811f0909044e29b86ef04662c2a088c6331251037e03c84630d1901861b2828080bb15fc47184ac800b211c46a86130286001403086270ea219a402e88730226236202ec0610286001402e859f11b2233c16680df0795018602e8143043e001403085f10a66030c581874b0e62138c31281e70fd613240df8ab281871234425406180ba184c31387510cd204440a1800500c2044c02e80c30222050c03084fc82271ffc33788ce8223030c02e8143000a0184448888b111e0b32061c05d0b2e050c10f85f10c02034202ec23b0226184c02e8483022205d4581874b0e4e066429b879711820584017889f0456030a0ccc7850b6a1f320b0cb030ea20d4c00286130f2e23040b088d90b42198420a41758222044c002861310d221ac3de86270e961d4439381750cd2134c0cc886110960c8c43741998e961c9c22b84d3005e1d44334886b07a6058443785db09f2139c1654111822223320b0c3d30e961cc43a8821706a60b840ee859b04aa2bf40b082c904a6168c1cb864507da2b0c21d8af281872c0c3a586e70c26229c48b825f0aaa030c2b341138c260174313874b0dae1b9c0898199107e184c313874b0dce1b5c393848309a6115c0d385df0fc1066643487e90d66205a089c6130c4e1d4c0ce874b0dae017408981990c26189c3a586e70dae1c9c24184d308ae20ac0d3c02f0a6e2cec103858d073202f4097813109a2229a0ccc8230d622cec10280d906fe1382089c6130c4e1d2c39886d70e4e21a440b87750a6e134c22b84590752081411687bc8223184c146405d8222017442d411180ba050c002886d0c22189c3a486dd0f122254456405d8c4a0444263805d02860014579883710720f0c42040df8582095417940b590761f8a030c59f0169017602e8b030ea219a43128111098e050c002819900c2037c08941998332017458187490dba1d2c37385df052d06660a1805d16061d4c0ce874b0dce0d4c10b859b09ad0446088884682571e5c29b82331181044608887950222017458187510cd204ac002819900c322bc455866f079a0f2c03087f2833304ac02e81110a82245c3a087f282570444581874b0e621b5c40e86b108b208143e3812b0db222a2095c2050c2614dc460883b075208b43f9411182221e3a089c7870f1619bc1e683cb0ece018612a82c100c1044602e8b030e921b7444a405d9062218c3ba805d0c4a131c06fc0f51532044c095867d034e2a3c53881231565017602e883081a3089c3bd405d83320f4c38786270ea219a40ba874b0e620174068850b01be21e443d853b0b4a12ec1e584f90ad210ac13680a1163d037e0a1805d0e1e1fac435877510de21a4313875102ea19a427c83cb01420f341e387490dba1e5c350836908790346068886280c3085c03040d180ba1894262886b10de1dd41e680f504aa2a6408a81b3068501760a187eb00b9033e305835a80bb01743a181430c921c3c313874b0e62034429d80cf10ee23041d480df0b321c6c27186bd05b2091c21a844717f1033e387814301a2033c3ba40d18c4e1d2c398888511820ea41d540cf81ea14ec38786270e961cc4271860b06aa0ee408881130256033c06888dc877326242ea405d8c4a131419f8405043e165c28183b900ba2a64219877b07b110ce07a877480bb087c2f886010b2e140c18183d30226045409581a700ba046c1f482510259)))) (q (q (ReplayFast.packedGroup 6 0x251c0ba4031866a00dc2c9860b0c621514048861d0c1a17d4367833706220c3c1898333014a0404204825302920b04098823b0c9e14241f1849d012e018431587490ea61b740ce837b0ef100a61f88016803311840894017866e0ccc019820d024a005c1aa833506660064018824f0052063c0c6811b03a6076c1c98057006a133a014c03101d602b444f805712720dcc04b81508033049400b833700660ccc19a801902c6227c1aa836d075202c40cd8143083a149c0c74019802e00cc199831301d6039444f80290f0600641d0840d0b26170c14e80f701062bf4221825300ba0702014c3330171005e19b8033066a0ccc1818017113e04340188251049e09241b6805b075200d4058805715b22ad453e8ad1157a020c0f7802904b22b9a02dc36d012e2ad45458a7d15a22af456a802d04f6024c0f7820b035219fc0b9805a821b0ccc19b8033002e058c09283350752227c1b680b114ce2a2c0cd8143083a149c53e8aab02e2048c3b0876309ba1d7a081c59505e5005e19a8333113e005c09e4033824a0cd419b81f1049e09240818355006608bc05fc52d023500ce1aa80310066063c08d81d303b6251c2924033806200cc09c80ad01ca015c05f85310c762d2c00c8260820707c4124824f04a20cd401883370666058413b810306a609ac244410386660cdc19a81f104a2093c1248161000a09dc450836d006207f408d82fb0a4a040c1c782af03c6043413c816883fb0ccc19b833503e20944127824902c207f401a822c83fb07c41278333066e0cd4128824902c20014450863f000a00c4213844d03f909e65458a9302322aaa13bc333066e0cd40f88251049e09240b0822f806608b602b838f0ae505860188161034f0d4c20941618c62182c0d3822d0c0617dc29285bf0d4a00c42b1836d0af6025c0b0422d8c6200c4305811b0c7e08bc01a822c845f09dc1b680bf012e08ba13bc36d0af6158c30e8097084a0ba40b041a78c62182c019830f015a08b444f80bf034d00ee17d82f90c020294207803a84db151411b891c84d70b8c08d41018a8a18c415a8327020107c60f8833711b507f63fe88d70df221c20b4c7630f461ddc0b4876883e30cdc199889f066a0db404b842103e20ccc19a889f06da025c210800502c6164c09286310c1607f41858ae3038e066a0fec61d0a8a18c430581fd03da0d4c00880a5082e066a0b1c3330172227a059c253016615ca05fc0bf098d032e2c980ca80770d5407d803b02c5049619b8333066a09042648652808b0a6c02240b18322228405881250ac21c44258870084c31444211425f8a56078c298425d800a204400289131126177c42f423b855a0bb205cc09706da02e2106c5c1000a0db4106423381c2006a09ec36d012e2b5456c815101720f5c09e8ae282c3058446f422f89222b8a116c1ed077a17cc070422b899e1bc2113c69d0849088e264824115c508364508576840f0ebc2c9840d110107c62638ae283cf1304571415195b2054456f41e18a9603862eb80e083bf220c1ae88528107020404185c683830acc17641b391b2198446a41a7892e069c57583db15d1069e1f083d715dd066e5338adf07ba2b62052c593053a029403d41998a5213ba0c3c4610b26109a0bac409089505be327814882cf079c0c3416195922b4413b8a7c82a30f5456a41498c6208ba0a1ca6715b20f7c57140fb911a175c07d41418cb216cc4774131810a01fc176412b954a2ab42e68aa88227193c11740fb8c02038444640e9928e15ca070c40d0539037e38c80fa81b724341c48904818307d460786a6817b18c42a280bc817f187414440bd8cca1edc00d40a5857209aa048c03f12a9018636687ce802f00fc3c1801701dd00ae31084b70212125200ec4ab1135004e205815b0035003649782910afe12b40fb839b0fea1a62003c775095e219a002c847017a001c41680050aa221b430986290e961b5c3588753033a1b9c479801c800b02f40028117000e0034009882d0bce184c3148753033a1d2c37383fd0c2618a43a586e70e921b741778b470bce00ac41d820706ba229c57f831f0cce0c840cd829904c204a4362853501820502006c00d0c26004c314874b0ea61b9c0ce80a5000e1f7200ec6130c521d4c0ce874b0dce179c1778b4700560d7457f81e106f500360038613000a0d5c00986290e961b5c373801d00e200340c6401d81b203a44a64013800e21b2006c14b114d001e0308005066a02440038013001a21cc00e86130c521d2c39887d111b2139c45e82ab07f212ec24788ce803b168415b86130c521d4c0ce874b0dce007436540918026001c15b8005017e03a404840bf90e6184c3148753033a1d2c36b89331055004e00988730c2618a43a9819d0e961b9c3e880a5914e05ac06d401390e60294002400d8c2621cc3148753033a001c00280df001a004c05f87a90fee070449540bf8c2618a43a586e70bbd0036002800d017d037e0028873017e001c19a8625056e037c2cc86130c521d4c0ce87d101b606ec0e080e1096e137a070c6130c521d4c0ce874b0dce208400ec01d0bcd036e04b837c817f02fc03040138b32004a05fc61310e618a43a9819d000e001405f84b709be06ec49540bf800a001c43980a5056e166430986290ea606743a586e70e4e22d400e8456814b184c3148753033a) (q (ReplayFast.packedGroup 6 0x15e03588ec80a709bc587823e809f1924399404b8842227a023c2670bd5010e2cb8062807729c40238a7e806f184c17a8428806b01d41194033889203da018c8a700762bfa000c32b0001005e38b88c4800300c400080171222030a018c0170002087c26c85f10c02165c48880330dc200c2019c21f01a100c619983370002087c26c800511420db419a87eb04450006199809700620ccc1b68017066e00d4019859b022200040304033806a00cc00b803106660db419b8907006e0cdc19a87a506661f7c0de80430dca0972021c335066e1e943ef885f002e050448786150a6a06f41be89190dea052c0a7855511f211bc1a040378b32000632480cf0002119c48d4035802e00c43248333000a18c4493801700620ccc002858f0c62033c0198335028200d43b988590f720b5435b4035806a23342da87af0fb61adc01b86d2806b1d943cf86b70e961a8c2424033866621ca018c333066e00c400288a1002e0cd40198901006a09540ee88b680670ccc19b8031000a21c2018c333002e00c410b82e1034e00cc0ef8071021d00ce19b8033120200cc00b803103ba0954199833511061e644298613122e2bfc17a86e90dce072c37a8321023e0df2019c3370066005c01881dd04aa0ccc19a8893006b1e9442f81c50dca2bfa019c031002e07741708217034e0ccc19a825500e21c8c01981bf078a1ed2019c033106a22c41a240318062005c2c78337066a00d402182410946118c1b1803f0dd9010e1998337066a00d400b836d0062228409286ed08c60d8c1e9857b0b96132c207804315ba2b6c215840303421c5422a809b014229941288ace8087118c2c7840f084613140338292807f103c2758292806b0ccc04b83370666005c19a81410e2200d4353808d01821b2400386b7006f1d2c4ab8752806b00dc00b833302820cd401a8124807709540a581c8806b118c388862b0ea606743a586e706da2b7c43984f30076146447e803510a500ee3b583c1100900de199833510aa07d43cd8887078a071447d403591e61b4a018c333066a025c1b681668053156c18e401786660db419b8031000a22840148243002d00c649b8016805b143420780f680531f2c0164017802e0ccc0148005066e1f2c1b688a1005b17045734029866e236c014859506a6085c00b83330e2218a43a587530dce067443984d7108d00a619b88db002e0ccc38886290e961d4c39386e7033a00a40188097005900c606d880f112223cc42e402d8dce00b401886d280670bd441a40318ffe211c4798872805b1aec44340299116202c48681910e19009612a880c804307e41d3401786660cdc00b800511b500660b687de802f005c199801900420d54012821702360db430185f70aba085c2a2892f083e01c40cf824705d20ac2012c021066e0cd4305803104220c3400c8355043a02f401984c50a161274125824f040a1514318801707a60ccc07080a508c205243d385290a3e063c0c48b0700b2019c20d814b02ae18144a3860d072a0954012811d04fe2282012c36d004a00b401a802911ad00d6315874b0dce0d22019c60b006200841aa824f0666005c19b81490f92193a018c017004200642a2835502360bec17c80e10076006c027857c804300842ca8017042e00641a9811b0bee1574301833306da15143188337066a182c0198035098a071c0188249033e0fc201ac0330042005c1a98333066e182c259816e8067008410b80170062091c12488a5034d00c6010821700320d4c05f4021806a16fc2a2802107ca130c4444021802e00842c98337066a006401884c5006e151424e80350b7a16fc199803304a608a415a84c300c2213431581fb10a2146c3a4403797da0fac2b5403388c2164c09881c1164224ec032842301f6103c08d850912a100c62a2861d0e7615d40528245049200c41db83f10832010a018c60b01f602f2010c0350b7e0ccc1b680190a8a18c42b1801707a60cd419b80e1006e00fc018824f04960f9404b84c300662aec5448acf14ca2b1c010804b0b6100fe2a28237049202941f9841707e900c600b8019066600c423080b317da0fa411540318c621514070803706660db419b833507ee223408d863d0062014c12f84a30b0100c62c982531276108c2078030806f0cd4305861d053e199439d85750f4e006c12483b7114a010a01ac54511de0e52018c59304a60ab459085310e7d00a601487a4805b2b5c5348ae515c200b421740298256048c490402594ae2a1c5468a85004a10c200cc01901ca03ac188830f062615143188017066a0cdc199860b0292193c2308207112e08dc101826904da0db401880290de6159401a83eb019614a428f80e902f606e201ac6530952236a018c59300fe019c5888423081e1a4200cc0170032013c19a860b0c6215144aa85f5129e0d0401884610de100c630583350c62151400b8019009e25542fa894f06821874199833700620fac1b6809700662b8a018c60b066a18c42a280170032013c4aa85f5129e0d0430e824904a2014c19b8031020615cc2dd805e806712a4030403180e6061c26283ee8053151411b820304d21d5200cc33700520ccc18880170c1618c400c402986660db418883130a8a18c400b8337066a182c014803f012203bc4a7861d0b26031401880690bd609941fa84c50332147428f81b90116) (ReplayFast.packedGroup 6 0x86403740b38602034c15480c90d062002037c357001e01ac18082950c0a0fec06a818a8077011c2a284b5016600ec16f8082808f12d4023806f007602ce10c820f016500ee2ca8357052a08e4035803a80df12d416f806f0bfe103c3d68083088612b2037c0b7118610441bc40478b2a12d41ab8071081e133c2568033088217fc023806f0cea152c01a40b98c0e190c05c80bb096a0ddc319873e81770efc2cc8732817312d41ab87fe81630ecc10982a6815b18242cf8641014717e409040a1880e0de204dc65500e20d5c2cf821b0a86028a048c5ff0c02035a045c2f101161d641a5408b84b6057c12b4089844a085400d408786de10e203ec3b500f1017e145805f07c901ee2ce865c80eb193418b406d840a179a032c2dd12b1018620b88ea80b3165c37f83bb0766006a02ac5970dfe0eec1d9810480a3168c02881b2809b102c02640518a7e161a026c47d118e23a405b40498752133a009c29100e224bc2f681f7031a08640094047809201ec023404980f600b2023c3250b0e130c1a08747036218da022c6250e3e195c412403f88ee194201dc2670165009623283bc803f021404385c880130124012807106ae09cc00480b5000a189400082e1125e0a44102825504ca0db401d846708c6117c058874b067e1b9c0b2868310ca062c06c814b06121c7c00f88e7069100ee0128009009202d400282e1052212b42c2850e804b0024012846308ce1cb405a800500120094231814108ce189423480490076103c01f85b705760db404b81e6807f103c2c98587040201f42ff82d915fa03b40ad807500da1cd4267403b800200240128467017100de0e981db0075009631280b5004a000419f4025804a002402481d709be127405a8001000a0224313874b0a1615ec0b2882b060a019401b87e6804b02d43128001004a0cfa01ac3bd0f061d6a012c0b5000a009400080090b26012405883630e961b5c05f803f0171009602480b5000a002401281cf03aa164c1b180348077164c31e81830846102402240358d06102401d4025809a045c0048049016a0094241804704a204d4127813b0c8a09240968a991572062456181e503de03fc5714025816a00140048025009a045c2e580490c6215ec312836300c22be4559809f006a0144128824f027619140968ad3157206242d9829b0462188c4248157159a078424086a4806b073401a404d828e011e05a802506da227c04b819a804b045c00485cb07a601540128a7115f22acc04d804d0cf2054c28c845a806b29c457c809b009a19e40a9845b08aa144c2158501081e2bda012c04700aa12e41f8884d0c561d2c3738001026e009405a80050b26108c20780b8804b02d40248009000a00d420d80250509011e05a8009000a0d8c0248055000204fc168818f0092019c05a80050b2600241f8841b0076056405c403b85360802004c04900fe09cc000803b00b2142c05a80050af60594004804708c2227c09387f1096200dc3b84047800215fc2568409008e074c050404780e20d5c1c5808b0315002602c80b5000a012403f807106ae000401d849d03ae02441c5818b01b2038c03a804708c2227c252800906d613c40d681b10931002600485af107100ee00080b50c4a0cfc024807f00b2075c1c5813b0075011e1ab85930afe011c02e40a185a60de41328290806b153430085ff00da05f40c280d7006901fe000807e80f701d40ad8340806700cc03d4059800202d4312833f0176016402480b50c4a00140568629018202f4207850d09fe10dc1bc815b125e20cc05088e0818318a402480b50df61c4c3a9819d0e961b5c499868e817b1d4c0ce874b0dae10b401789330d71016605d80b5000a012439680550172103c02c854509da1cec0524059809202d404480b901621d2c36b80bf000a103c21b815b07a21cb402c802d040a02f403a40bf805e1ae435985fa817702d4002863100921894327807f121602ec52640bd81ce192a01dc07104e6045c0b2803b0177051449640b9877e20ec38940b5800200f2059c7f50791028620683af0a961d12016c5930059022e06388f6807b1544024807f007a022c1a885a100e20b7432f8291040a0954058874b0e4e115c416830901b206340a580a0816318a4056c613108d028639386e708ae0b3c416408b83b207442d0807105ba197c1488265011610242f684ad08ba13542e186e2807b012403f80710b4200f204ec0110145007e08b813b027e2acc5718a7f14e2065c00f4093836e06bc085409181ce1d6a046c76d095e2082041c593081e161c041894701ed020e207815901e500f61a88339007a197a023c20f008d01260008048806f184c31487490dba1d2c37385af06ba0c7c57f8037090a199c0f98119013a1b1c0a681948093020c03f808d108e184c2d786290e961b9c024812f10e5012604186130c521d4c0ce87490dba1d2c37385e7040a16bc1778273000a164c2bd88bb0e421f040188aff114e135c09482b70a6a1b442688048811b020c1ff86290e961d4c373819d102a2064453835d06fa05ac3d940498fa62bfc453831f01f207cc05d80488113184c05a83fe810700044158847067203742d7407f905620ec3ff406f80de0edc2674065903220ec3f7405f8b22017a031c64d0a5d0186303858880bf022415e405b85fa0bfa02cc389119d))) (q (q (ReplayFast.packedGroup 6 0x149c2f0824b0005006e2cb86490d7e148c1b34003802e165c30486490e72000c1b885f1097e149c29085f90bc2018c00d89410635006e00185f10bf219242cb83710e160e4400d84bf128606040bc809100b1006e19880038036119c00181450d0d006e23385970c920d9a001c4670c921fb40018737003602bc39c8017003e01f40f1401b85ce000e00d80170b2e18243248383070e013c23384870bf2000c04a841b087e0b1200dc5970c92176439c8043002e165c03c8029003e078a00bc64908ce0dd417080170b2e18c430482a30c92119c0a48001006e0d6200bc53f02ba182432481490d8224d400082e105ce008c2af8358802b029c47a40118b2e0932005c35700e2002c20f400d802a041a003c01d0042005c008801b06ba001c01285df0dce1bd41be81bb0042096c336800d005a167416082f5096a190c2ec85e10b4604cc29980ab083a196c21a882a805b008400e800d005a005e0008826801b004418c800d002e001401a402d8002190c2cc8011000e009412d866d0582177c37581770042208c38185d2804b008400e80110632003400b8005096a1c24468882d11a618cc2cc8643086900860068873002e23540108011000e177c37482eb0d662332010c01d11b20034439800d096a001c139801700220c641b6859d0dfe09bc46a835d0b3a177c12d86e90cda0bac16082f7040a09ec36c80a914f201e420e86430bc1007600380170022006c163866d04b6235200dc00d10e5005e2c9800704e6005c39f840f119a14fc14586810149005e39f8011001a001c43980310dd20bac3598013800220aa008c8470036236439f84b5000e09cc00e859303c2103c0098017047a15144a984c3014a00440ff802100ce108c01284ce80430e8c2de85450c3e251c04181b5036e0ca200bc73f003a001c13980011056233c1788453002e233200ec007001a21cc46a82c704b6007446783cd0662236a00ec331000e09cc39f88d504b618cc000801d0c1216742c5805304962b1200bc01709b1006e39f8331000200740008599001a001c13984b500f20ecc37f83bb00aa157c010807d00b2118c36c815d00b6006c0ad87f5117e17cc203831b0c7a20040628c0108f6024c15f8c130a1d007600388db119a20ec415400d865a003200bc40f00bd003600680b5119a005c33b8333001a189441588330d3e211a00bc4b50e7e0074319834d05ca0cb400b401d805a0cb400e402d801a00b4309873f00a2001c000882b005e18a42f38751040a19a436c803304ea174446c40338c2618a43a8866911b223541e685cf11fa1144451402f8e7e12d400980b0805b00b41968001102500b6196873f00a216743048633096a0d4403b800d108a00bc01680071086096c1e68858805f12d41a880070a6614fc421838d011500b62078711005a130c01980f30d7209540a58914803b003405a88cc802f003401e88cc801b0004415800d11b612d439f86330c120d443238076801b233400684b506a21cfc319838511b5003600382090676164c24588d2800f00341968006801b001c25a87ff00ca003446680b511b5003619d80068017063412a8696800f003446d88c9001a1ffc02b84b500e200240008007002e05541b7800b0cd5005e27284af002e0cbc3c04017896a05541b786d30039001e02b8009096a01c400b8007040a0dbc369800b003b0234022802e801718b45848048800f015c0048017096a24bc160800b10de001c31683e70e961134393857f095a0ea420784d310d9001e38e8007007e10b2005c4b5125e0b0401d800b104e011c150801d044200fe3108109007d011e02684b4802f12d43478713002e0dbc49880468093155c0248086808b11dc084804480af12d404d88cc809b0bc431684750efa19ca023c00b0077146428a862e80170f9c28b800a806b0004414401b9246213c00d40218cee01e2006c00d0ffd004e0ad847f0681003639f80b9004200ec00084b506ae18cc303809b0b4201c401a8013123e15fc2568407008e0de4497820f11c200342a7815b0a0e063430d80c8808f12d4038835702b213fc152818d1006073c3fa88f6802712d4038800106ae1174009808502b213fc152818d1006073c34a87f511c203c420f801104e1004e22e868b06f20a444978263002601841d7815b11c1004e49782191246026c1ab86330c0e17b4009840b074a23840ad80c90c36037a01ac4b500e2168401d83570c0e011c01a856f11d21fd402b8227009a2384034405780e2168404d83570c66105c05b85f50c060f3c04e81ec806b026c1ab857f095a18d41ce840711c20ef401a841f125e01a434281a50701011e25a809b007618cc30384ff08ee143430d8379052224bc200866304320204236857f0c6a0172010c6190076011c0fc85750a920082023c03b0662000425a80470fea015c47f893e80af12d4198803b008e1fd430c860700d6015c10c808e80af107c25a4047808e015c035c20f0df9015e30c860700ae151c037815b00362384035823505ae1714123857280df17fc1ab82a501da0a440d580a080af0d5c3198605124a035403582190d0a07ac354823500ae06ac0f440478c3200041ab86330c0e1804023830102b6032449e40478c321cea01dc331096a181c32a80470c3215142ae803b0986165400083570c66099413380b3124a) (ReplayFast.packedGroup 4 0x211a004c8cd00160cbc004400b80260024006874b0dce1b5c03f800b00320024006874b0dae095c009401980260c0c06e401786c20df40c9834680230b0c1af400f8436001600c84d911aa004400c890911b2005c3a58731000a001c00788cf0d121ffa008c01100330024466400b85ee095c102800a802b23cc358400d8c5a003419784a8801b18a430788cf0c5a0034197804a801b006c316849d003218242cf853d00f6003400a808880330cb4439801d0032006c31485e50bc6233444485a100e215ac1d485530e5606740bf800110560c1c472836e803b18b41978728803718b400b87ff065e012c33b88cd1076004a00cc62d005613d402540178c52183c467400f869e028c03a400b81b2002a006c00f001900561d884cc8023001c001c0030d82119c00b85970c92004435686930892215c2e4401188ce192400a807900fa004436c401580321ce423380170b2e192400d8015022a0eec039401b8032000c32484670d82005c2cb87390846111418d401980061b0423380170b2e1824324801f0c72007421180fd0faa0e7414784db088a156402084f70e9a2ca418d801b05b60a0c45c8359000a228418a8018803b119c2cb86490039007e00186c108ce005c2cb86090c92013c3ea801d8072178200dc2870159000e32485970036)) (q (ReplayFast.packedGroup 3 0x2c1be8a93002206ec066856d0ffd00364238013116622540074007800220ac0038009108d001e0078b3b0daa1b74003800d112a22ca009c00d000d004636f81cb0dae1b9c37b8014800b001404b400f800a21ca001c33d000500361c88002801700141b640098662000a002c33b0007236c0048003091a227c00584b1002611d400180090136001400c400b8f1e00160018009065e003a001c0070012000c00980010ffe23641788005001a1d2c3a8875303861b5c37387310cd206744178257040a2424467868911aa0cb443980170c2e004439e8b010b4616ac04f80990346095433d802704f90016009800500da) (ReplayFast.packedGroup 1 0x61e3c00080091056001c08b80dd002600340038847116603d406c811703961bdc423800f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24892 : (runProg 6 (evenMask 217) (s24892,get4 s24892 0) p24892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R (R (R (R Z4585 u42 42) u63 63) u106 106) u127 127)
  have u67 := (R (R (R (R Z4586 u42 42) u63 63) u106 106) u127 127)
  have u5 := (R (R (R (R Z4587 u42 42) u63 63) u106 106) u127 127)
  have u69 := (R (R (R (R Z4588 u42 42) u63 63) u106 106) u127 127)
  have u29 := (R (R (R (R (R Z5550 u42 42) u63 63) u93 93) u106 106) u127 127)
  have good : Claims4 f s24892 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5284 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z6500,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1894 u5 5) u38 38),(R u121 Z2962 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z5631 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z7059,Z1103,Z1103⟩,(R Z2131 u106 106),Z3376⟩,⟨⟨(R Z519 u3 3),(R (R Z5852 u63 63) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1282 u93 93),(R Z2448 u127 127),Z3641⟩,⟨⟨Z690,Z6212,Z690,Z690⟩,(R u92 Z1637 92),(R (R Z2741 u54 54) u61 61),(R (R Z4860 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5375 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z6600,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R u102 Z1972 102) u110 110),(R u121 Z3060 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z5686 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R Z7393 u52 52) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2248,Z3443⟩,⟨⟨Z555,Z5976,Z555,Z555⟩,(R Z1364 u28 28),Z2487,Z3754⟩,⟨⟨(R u7 Z723 7),Z6280,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1695 65),(R u126 (R u102 Z2818 102) 126),(R (R Z4900 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5468 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z969 u67 67),(R (R Z6668 u52 52) u116 116),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u71 Z2012 71),(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u1 Z402 1),(R (R Z5769 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,(R (R Z7625 u52 52) u116 116),Z1182,Z1182⟩,(R Z2289 u106 106),Z3517⟩,⟨⟨(R u92 Z589 92),Z6048,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u29 Z1458 29),(R u121 Z2541 121),Z3832⟩,⟨⟨Z774,Z6348,Z774,Z774⟩,Z1771,(R Z2872 u127 127),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R (R Z5588 u42 42) u106 106),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R Z1046 u5 5),(R (R Z6827 u52 52) u116 116),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u102 Z2067 102),Z3326⟩,⟨⟨(R Z462 u42 42),Z5807,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1221 84),Z7790,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2345 u110 110),Z3575⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6124,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R u29 Z1556 29),(R Z2612 u116 116),Z4746⟩,⟨⟨Z804,Z6428,Z804,Z804⟩,Z1829,(R Z2930 u116 116),(R (R Z5198 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5302 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z6516,Z882,Z882⟩,(R u102 Z1900 102),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z332 71),Z5643,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z7141,Z1114,Z1114⟩,Z2198,Z3384⟩,⟨⟨Z529,Z5863,Z529,Z529⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2453 u127 127),Z3649⟩,⟨⟨(R Z701 u110 110),(R (R Z6228 u52 52) u116 116),(R Z701 u110 110),(R Z701 u110 110)⟩,Z1646,Z2767,(R (R Z4864 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5380 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z6620,Z917,Z917⟩,Z1977,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z5755 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z7456,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2252,Z3470⟩,⟨⟨Z574,Z5996,Z574,Z574⟩,Z1393,Z2499,Z3780⟩,⟨⟨(R u71 Z739 71),Z6296,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1712,Z2829,(R (R Z4927 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5473,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z6684 u52 52) u116 116),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R u71 Z2023 71),(R u126 Z3304 126)⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5773 u42 42) u63 63) u106 106) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R (R Z7658 u52 52) u116 116),Z1198,Z1198⟩,(R Z2294 u106 106),Z3528⟩,⟨⟨Z594,Z6068,Z594,Z594⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),(R u121 Z2548 121),Z3858⟩,⟨⟨Z780,Z6368,Z780,Z780⟩,(R Z1787 u3 3),(R Z2877 u127 127),(R (R Z5013 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5611 u42 42) u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1062,Z6855,Z1062,Z1062⟩,(R u102 Z2072 102),Z3335⟩,⟨⟨Z478,Z5818,Z478,Z478⟩,⟨(R u84 Z1227 84),(R (R (R Z7801 u52 52) u99 99) u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u62 (R u46 Z2364 46) 62),Z3593⟩,⟨⟨Z654,Z6148,Z654,Z654⟩,(R u29 Z1565 29),(R Z2634 u52 52),Z4782⟩,⟨⟨Z809,(R (R Z6444 u52 52) u116 116),Z809,Z809⟩,Z1857,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5237 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5312 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),Z6532,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1911,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z5651 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1126,(R (R Z7200 u52 52) u116 116),Z1126,Z1126⟩,(R Z2236 u99 99),Z3390⟩,⟨⟨(R Z543 u67 67),(R (R Z5870 u63 63) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,(R u92 Z1326 92),Z2461,Z3665⟩,⟨⟨Z705,Z6244,Z705,Z705⟩,Z1656,(R u126 Z2803 126),Z4870⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5433 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z6636 u99 99),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u7 Z1987 7),(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z5759 u42 42) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R (R Z7481 u52 52) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2262,Z3489⟩,⟨⟨(R u92 Z578 92),Z6016,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u92 (R u84 Z1429 84) 92),(R Z2506 u110 110),Z3803⟩,⟨⟨(R u71 Z746 71),Z6316,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1741,(R Z2849 u63 63),(R (R Z4942 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5487 u63 63) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z6704 u52 52) u116 116),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z2047,Z3317⟩,⟨⟨(R u65 Z428 65),(R (R Z5783 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1206,(R (R Z7703 u52 52) u116 116),Z1206,Z1206⟩,(R u46 Z2302 46),Z3548⟩,⟨⟨(R u29 Z615 29),Z6092,(R u29 Z615 29),(R u29 Z615 29)⟩,(R u126 Z1542 126),Z2560,Z3862⟩,⟨⟨Z787,Z6392,Z787,Z787⟩,(R Z1791 u3 3),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R (R Z5020 u42 42) u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5615 u42 42) u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1075 u69 69) u93 93),(R (R Z6879 u52 52) u116 116),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,(R u57 Z2097 57),Z3352⟩,⟨⟨(R Z490 u106 106),(R (R Z5831 u63 63) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z7827 u99 99),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,(R Z2425 u63 63),Z3613⟩,⟨⟨Z663,Z6172,Z663,Z663⟩,(R (R Z1603 u93 93) u127 127),(R Z2661 u116 116),(R (R Z4803 u42 42) u106 106)⟩,⟨⟨(R u1 Z817 1),Z6464,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1867 u99 99) u116 116),(R u121 Z2954 121),(R (R Z5248 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5351 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z6584,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u102 Z1954 102),(R u121 Z3046 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z5666 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z7288 u52 52) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2240 u99 99),Z3425⟩,⟨⟨Z547,Z5960,Z547,Z547⟩,Z1341,(R u46 Z2469 46),Z3691⟩,⟨⟨(R u7 Z716 7),Z6264,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u1 Z1668 1),(R u126 (R u102 Z2812 102) 126),(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5464 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z6652 u99 99),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1995 7),(R u126 Z3199 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5765 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R (R Z7562 u52 52) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2277,Z3500⟩,⟨⟨Z583,Z6032,Z583,Z583⟩,(R u92 (R u84 Z1437 84) 92),(R u57 Z2515 57),Z3823⟩,⟨⟨Z754,Z6332,Z754,Z754⟩,Z1754,Z2857,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5502 u63 63) u127 127),Z247,Z247⟩,⟨Z1027,(R (R Z6762 u52 52) u116 116),Z1027,Z1027⟩,Z2055,Z3321⟩,⟨⟨Z440,(R (R (R (R Z5787 u42 42) u63 63) u106 106) u127 127),Z440,Z440⟩,⟨(R u84 Z1215 84),(R (R (R Z7780 u52 52) u99 99) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2334,Z3566⟩,⟨⟨Z629,Z6108,Z629,Z629⟩,(R Z1547 u93 93),Z2596,Z3875⟩,⟨⟨Z798,Z6408,Z798,Z798⟩,Z1822,(R Z2926 u116 116),Z5048⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5620,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,Z6973,Z1082,Z1082⟩,(R u121 Z2123 121),Z3359⟩,⟨⟨Z512,(R (R Z5837 u63 63) u127 127),Z512,Z512⟩,⟨(R u121 Z1270 121),(R (R Z7844 u52 52) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2432,Z3617⟩,⟨⟨Z681,Z6188,Z681,Z681⟩,Z1614,(R Z2665 u99 99),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6480,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1871,(R u121 Z2958 121),(R (R Z5271 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5288,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z6504,Z859,Z859⟩,(R (R Z1895 u5 5) u38 38),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z5637 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z7073,Z1105,Z1105⟩,Z2189,Z3378⟩,⟨⟨Z520,(R (R Z5859 u63 63) u127 127),Z520,Z520⟩,Z1288,(R Z2450 u127 127),Z3642⟩,⟨⟨Z692,Z6216,Z692,Z692⟩,(R u92 Z1638 92),(R (R Z2744 u54 54) u61 61),(R (R Z4861 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5376 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,(R Z6604 u99 99),Z908,Z908⟩,(R (R u102 Z1974 102) u110 110),(R Z3069 u127 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z5701 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R (R Z7421 u52 52) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2249,Z3445⟩,⟨⟨Z557,Z5980,Z557,Z557⟩,(R u92 Z1372 92),Z2489,Z3756⟩,⟨⟨(R u7 Z725 7),Z6284,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1703 65),Z2825,Z4901⟩⟩,⟨⟨⟨Z87,(R (R Z5469 u42 42) u106 106),Z87,Z87⟩,⟨(R u84 Z997 84),Z6672,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2013 71),(R u126 Z3301 126)⟩,⟨⟨(R u1 Z405 1),(R (R Z5770 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1191,(R (R Z7628 u52 52) u116 116),Z1191,Z1191⟩,(R Z2290 u106 106),Z3519⟩,⟨⟨Z590,Z6052,Z590,Z590⟩,(R u29 Z1461 29),(R u121 Z2542 121),Z3833⟩,⟨⟨Z775,Z6352,Z775,Z775⟩,Z1773,(R Z2873 u127 127),(R (R Z4992 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z5608 u42 42) u106 106),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1050,(R (R Z6837 u52 52) u116 116),Z1050,Z1050⟩,(R u102 Z2068 102),Z3327⟩,⟨⟨Z467,(R (R Z5810 u63 63) u127 127),Z467,Z467⟩,⟨Z1223,(R (R Z7792 u52 52) u116 116),Z1223,Z1223⟩,(R Z2346 u110 110),Z3579⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6128,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1558,Z2613,Z4749⟩,⟨⟨Z805,Z6432,Z805,Z805⟩,Z1831,(R u57 Z2939 57),(R (R Z5212 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5306 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),Z6520,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u102 Z1902 102),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5646 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1123,(R (R Z7143 u52 52) u116 116),Z1123,Z1123⟩,Z2207,Z3385⟩,⟨⟨Z535,(R (R Z5865 u63 63) u127 127),Z535,Z535⟩,(R u92 Z1315 92),Z2454,Z3651⟩,⟨⟨(R Z702 u110 110),Z6232,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u92 Z1649 92),Z2769,(R (R Z4865 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5381 u42 42) u63 63) u106 106) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z6624 u52 52) u116 116),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u7 Z1981 7),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z5756 u42 42) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R Z7459 u52 52) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2259,Z3471⟩,⟨⟨(R u92 Z575 92),(R Z6004 u99 99),(R u92 Z575 92),(R u92 Z575 92)⟩,(R u92 (R u84 Z1422 84) 92),(R Z2501 u110 110),Z3783⟩,⟨⟨(R u71 Z740 71),Z6300,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1715,Z2831,Z4928⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5476,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z6688,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R Z2024 u99 99),(R u126 Z3305 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5775 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1202,(R (R Z7680 u52 52) u116 116),Z1202,Z1202⟩,Z2295,Z3545⟩,⟨⟨Z599,(R Z6076 u99 99),Z599,Z599⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),(R u121 Z2550 121),Z3859⟩,⟨⟨Z782,Z6372,Z782,Z782⟩,(R Z1788 u3 3),Z2878,(R (R Z5014 u42 42) u106 106)⟩⟩,⟨⟨⟨Z290,(R (R Z5612 u42 42) u106 106),Z290,Z290⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z6861 u52 52) u116 116),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2076,Z3339⟩,⟨⟨Z483,(R (R Z5822 u63 63) u127 127),Z483,Z483⟩,⟨Z1228,(R (R Z7810 u52 52) u116 116),Z1228,Z1228⟩,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3594⟩,⟨⟨(R u46 Z656 46),Z6152,(R u46 Z656 46),(R u46 Z656 46)⟩,(R Z1578 u63 63),Z2652,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z810,Z6448,Z810,Z810⟩,Z1859,(R u121 Z2950 121),Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5317 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),Z6572,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1914,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z5652 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1127,(R (R Z7263 u52 52) u116 116),Z1127,Z1127⟩,(R Z2237 u99 99),Z3413⟩,⟨⟨(R Z544 u67 67),(R (R Z5871 u63 63) u127 127),(R Z544 u67 67),(R Z544 u67 67)⟩,(R u92 Z1328 92),Z2463,Z3668⟩,⟨⟨(R u7 Z707 7),Z6248,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1659,(R u126 (R u102 Z2806 102) 126),Z4872⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z943 u3 3),(R Z6640 u99 99),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u7 Z1990 7),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5760 u42 42) u63 63) u106 106) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R (R Z7484 u52 52) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2273,Z3491⟩,⟨⟨Z579,Z6020,Z579,Z579⟩,(R u92 (R u84 Z1431 84) 92),Z2507,Z3805⟩,⟨⟨(R u71 Z748 71),Z6320,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u102 Z1744 102),Z2852,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5493 u63 63) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6708,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z2052 u38 38),Z3318⟩,⟨⟨(R u65 Z430 65),(R (R Z5784 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R (R Z7728 u52 52) u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u46 Z2304 46),Z3550⟩,⟨⟨(R u29 Z618 29),(R (R Z6096 u52 52) u116 116),(R u29 Z618 29),(R u29 Z618 29)⟩,(R u126 Z1544 126),(R (R (R Z2581 u52 52) u54 54) u58 58),Z3864⟩,⟨⟨Z788,(R (R Z6396 u52 52) u116 116),Z788,Z788⟩,Z1818,(R (R (R Z2904 u52 52) u54 54) u64 64),Z5021⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R (R Z5616 u42 42) u63 63) u106 106) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1076,Z6892,Z1076,Z1076⟩,(R u57 Z2099 57),Z3353⟩,⟨⟨Z493,Z5832,Z493,Z493⟩,⟨(R u57 Z1245 57),(R (R (R Z7828 u52 52) u99 99) u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2427 u63 63),Z3614⟩,⟨⟨(R u46 Z670 46),Z6176,(R u46 Z670 46),(R u46 Z670 46)⟩,(R Z1604 u127 127),(R (R Z2662 u99 99) u116 116),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6468 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1868 u99 99) u116 116),(R u121 Z2955 121),(R (R Z5268 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5353 u42 42) u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z903 84),Z6588,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u102 Z1957 102),(R u121 Z3047 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z5669 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z7298,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2241 u99 99),Z3427⟩,⟨⟨Z548,Z5964,Z548,Z548⟩,Z1355,(R Z2479 u64 64),Z3696⟩,⟨⟨(R u7 Z719 7),(R Z6268 u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u1 Z1672 1),(R u126 Z2813 126),(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5465 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),Z6656,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1996 7),(R u126 Z3201 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5766 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z7601,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2285,Z3501⟩,⟨⟨(R u92 Z586 92),Z6036,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u92 (R u84 Z1438 84) 92),(R u57 Z2518 57),Z3824⟩,⟨⟨Z758,Z6336,Z758,Z758⟩,(R u102 Z1757 102),Z2858,Z4979⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5505 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u29 Z1032 29),(R (R Z6777 u52 52) u116 116),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R Z2056 u38 38),Z3322⟩,⟨⟨Z446,(R (R (R (R Z5788 u42 42) u63 63) u106 106) u127 127),Z446,Z446⟩,⟨Z1217,Z7783,Z1217,Z1217⟩,Z2336,Z3570⟩,⟨⟨Z632,Z6112,Z632,Z632⟩,Z1553,(R Z2607 u116 116),Z3881⟩,⟨⟨Z799,Z6416,Z799,Z799⟩,Z1823,(R Z2927 u116 116),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5622,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R (R Z6990 u52 52) u116 116),Z1088,Z1088⟩,(R u121 Z2125 121),Z3372⟩,⟨⟨(R Z514 u3 3),(R (R Z5842 u63 63) u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u121 Z1271 121),(R (R Z7849 u52 52) u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2434,Z3619⟩,⟨⟨Z683,Z6192,Z683,Z683⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2719,(R (R Z4839 u42 42) u106 106)⟩,⟨⟨(R u65 Z851 65),Z6484,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1885,(R u121 Z2959 121),(R (R Z5274 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5297 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z6508 u99 99),Z864,Z864⟩,(R Z1897 u5 5),(R u121 Z2964 121)⟩,⟨⟨(R u71 Z330 71),Z5638,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z7137,Z1108,Z1108⟩,Z2194,Z3380⟩,⟨⟨Z522,(R (R Z5861 u63 63) u127 127),Z522,Z522⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2451 u127 127),Z3644⟩,⟨⟨Z695,Z6220,Z695,Z695⟩,Z1640,Z2761,(R (R Z4862 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5377 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z6612,Z909,Z909⟩,(R (R u102 Z1975 102) u110 110),Z3071⟩,⟨⟨(R u71 Z362 71),(R (R Z5707 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z7435,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2250,Z3446⟩,⟨⟨Z564,Z5984,Z564,Z564⟩,(R u92 Z1373 92),Z2497,Z3764⟩,⟨⟨(R u71 Z733 71),(R (R Z6288 u52 52) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u65 Z1704 65),Z2826,(R (R Z4903 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5470 u42 42) u106 106),Z141,Z141⟩,⟨(R u92 (R u84 Z998 84) 92),Z6676,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R u71 Z2018 71),(R u126 Z3302 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5771 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1196,(R (R Z7641 u52 52) u116 116),Z1196,Z1196⟩,(R Z2291 u106 106),Z3521⟩,⟨⟨(R u92 Z591 92),Z6056,(R u92 Z591 92),(R u92 Z591 92)⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),(R u121 Z2544 121),Z3835⟩,⟨⟨Z777,Z6356,Z777,Z777⟩,Z1779,(R Z2875 u127 127),Z4994⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z5609 u42 42) u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1053,Z6852,Z1053,Z1053⟩,(R u102 Z2069 102),Z3328⟩,⟨⟨Z472,(R (R Z5815 u63 63) u127 127),Z472,Z472⟩,⟨Z1224,Z7795,Z1224,Z1224⟩,(R u62 (R u46 Z2351 46) 62),Z3589⟩,⟨⟨Z652,Z6136,Z652,Z652⟩,Z1559,Z2631,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z806,Z6436,Z806,Z806⟩,Z1833,(R u57 Z2941 57),Z5214⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5309 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z887 u20 20),Z6524,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u102 Z1903 102),Z3018⟩,⟨⟨Z334,Z5647,Z334,Z334⟩,⟨Z1124,Z7144,Z1124,Z1124⟩,Z2216,Z3386⟩,⟨⟨(R Z540 u67 67),(R (R Z5867 u63 63) u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,(R u92 Z1316 92),(R u46 Z2456 46),Z3661⟩,⟨⟨(R Z703 u110 110),Z6236,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u92 Z1651 92),Z2770,(R (R Z4866 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5414 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z940 u3 3) u20 20),Z6628,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u7 Z1984 7),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z5757 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z7460,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2260,Z3472⟩,⟨⟨Z576,Z6008,Z576,Z576⟩,(R u92 (R u84 Z1425 84) 92),(R Z2502 u110 110),Z3789⟩,⟨⟨(R u71 Z742 71),Z6304,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1734 u38 38) u42 42),Z2837,Z4934⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5480 u63 63) u127 127),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u84 Z1008 84),(R (R Z6694 u52 52) u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2030,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5778 u42 42) u63 63) u106 106) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),(R (R Z7683 u52 52) u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u46 Z2297 46),Z3546⟩,⟨⟨Z606,Z6080,Z606,Z606⟩,(R u126 Z1539 126),(R u121 Z2551 121),Z3860⟩,⟨⟨Z783,(R Z6376 u99 99),Z783,Z783⟩,(R Z1789 u3 3),Z2888,(R (R Z5015 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5613 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1073 u69 69) u93 93),(R (R (R Z6867 u52 52) u99 99) u116 116),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,Z2081,Z3341⟩,⟨⟨Z487,Z5828,Z487,Z487⟩,⟨Z1232,(R (R Z7813 u52 52) u116 116),Z1232,Z1232⟩,Z2401,Z3609⟩,⟨⟨Z657,Z6160,Z657,Z657⟩,(R (R Z1601 u93 93) u127 127),Z2657,(R (R Z4789 u42 42) u106 106)⟩,⟨⟨Z811,Z6452,Z811,Z811⟩,Z1862,(R u121 Z2951 121),Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5326 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z6576 u99 99),Z897,Z897⟩,(R Z1923 u69 69),(R u57 Z3033 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z5663 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1128,(R (R (R Z7276 u52 52) u99 99) u116 116),Z1128,Z1128⟩,Z2238,Z3417⟩,⟨⟨(R Z545 u67 67),(R (R Z5872 u63 63) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,Z1331,(R u46 Z2465 46),Z3689⟩,⟨⟨(R u7 Z710 7),Z6252,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u1 Z1663 1),(R u126 Z2807 126),(R (R Z4875 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5442 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R Z6644 u99 99),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u7 Z1992 7),(R u126 Z3195 126)⟩,⟨⟨Z386,(R (R Z5761 u42 42) u106 106),Z386,Z386⟩,⟨(R u71 Z1167 71),(R (R Z7537 u52 52) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2274,Z3493⟩,⟨⟨(R u92 Z580 92),(R (R Z6024 u52 52) u116 116),(R u92 Z580 92),(R u92 Z580 92)⟩,(R u92 (R u84 Z1434 84) 92),(R u57 Z2509 57),Z3806⟩,⟨⟨(R u71 Z749 71),(R Z6324 u99 99),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u102 Z1750 102),Z2854,(R (R Z4956 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5498 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1023,(R (R Z6712 u52 52) u116 116),Z1023,Z1023⟩,(R Z2053 u38 38),Z3319⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z5785 u42 42) u63 63) u106 106) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u20 20),(R (R Z7774 u52 52) u116 116),(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2310,Z3563⟩,⟨⟨(R Z621 u5 5),Z6100,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u126 Z1545 126),(R (R (R Z2582 u52 52) u54 54) u58 58),Z3866⟩,⟨⟨Z795,Z6400,Z795,Z795⟩,Z1819,Z2914,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5618,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,Z6923,Z1077,Z1077⟩,(R Z2105 u42 42),Z3355⟩,⟨⟨Z503,(R (R Z5834 u63 63) u127 127),Z503,Z503⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z7835 u52 52) u116 116),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2428,Z3615⟩,⟨⟨Z679,Z6180,Z679,Z679⟩,(R (R Z1605 u93 93) u127 127),(R (R Z2663 u99 99) u116 116),(R (R Z4828 u42 42) u106 106)⟩,⟨⟨(R u65 Z840 65),Z6472,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1869 u99 99) u116 116),(R u121 Z2956 121),(R (R Z5269 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5373 u42 42) u106 106),Z35,Z35⟩,⟨(R u84 Z904 84),Z6592,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u102 Z1963 102),(R u121 Z3058 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5670 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R Z7351 u52 52) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2242,Z3428⟩,⟨⟨Z551,Z5968,Z551,Z551⟩,Z1358,Z2485,Z3703⟩,⟨⟨(R u7 Z720 7),Z6272,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1692 65),(R u126 (R u102 Z2815 102) 126),Z4894⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5466 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z6660,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1997 7),(R u126 Z3203 126)⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z5767 u42 42) u63 63) u106 106) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),(R (R Z7603 u52 52) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2286,Z3503⟩,⟨⟨Z587,Z6040,Z587,Z587⟩,(R u92 (R u84 Z1440 84) 92),(R u121 Z2535 121),Z3829⟩,⟨⟨Z770,Z6340,Z770,Z770⟩,(R Z1762 u106 106),Z2863,(R (R Z4981 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5507 u63 63) u127 127),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u29 Z1038 29),(R (R Z6791 u52 52) u116 116),(R u29 Z1038 29),(R u29 Z1038 29)⟩,(R u102 Z2057 102),Z3323⟩,⟨⟨Z452,(R (R Z5795 u63 63) u127 127),Z452,Z452⟩,⟨(R u84 Z1219 84),Z7787,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2342 u110 110),Z3572⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6116,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u29 Z1554 29),(R Z2608 u116 116),Z4734⟩,⟨⟨Z800,Z6420,Z800,Z800⟩,Z1825,Z2928,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5624 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z7007 u52 52) u116 116),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2126 121),Z3373⟩,⟨⟨(R Z515 u3 3),(R (R Z5846 u63 63) u127 127),(R Z515 u3 3),(R Z515 u3 3)⟩,(R u121 Z1276 121),Z2438,Z3620⟩,⟨⟨Z686,Z6200,Z686,Z686⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2735,(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z6488 u52 52) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1888,(R u121 Z2960 121),(R (R Z5275 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5299,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z6512,Z873,Z873⟩,(R u102 Z1899 102),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5642 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1113,Z7140,Z1113,Z1113⟩,Z2196,Z3382⟩,⟨⟨Z523,(R (R Z5862 u63 63) u127 127),Z523,Z523⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2452 u127 127),Z3645⟩,⟨⟨(R Z700 u110 110),Z6224,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u92 Z1644 92),Z2766,(R (R Z4863 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5379 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z910,Z6616,Z910,Z910⟩,(R (R u102 Z1976 102) u110 110),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z5754 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R Z7442 u52 52) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2251,Z3469⟩,⟨⟨Z573,Z5988,Z573,Z573⟩,Z1384,Z2498,Z3776⟩,⟨⟨(R u71 Z736 71),Z6292,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1706 u99 99),Z2828,Z4925⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R (R (R Z5472 u42 42) u63 63) u106 106) u127 127),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z6680,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R u71 Z2019 71),(R u126 Z3303 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z5772 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,Z7656,Z1197,Z1197⟩,(R Z2292 u106 106),Z3522⟩,⟨⟨(R u92 Z592 92),Z6060,(R u92 Z592 92),(R u92 Z592 92)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),(R u121 Z2547 121),Z3854⟩,⟨⟨Z779,Z6360,Z779,Z779⟩,Z1782,(R Z2876 u127 127),(R (R Z5012 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z5610 u42 42) u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1056,(R (R Z6854 u52 52) u116 116),Z1056,Z1056⟩,(R u102 Z2070 102),Z3333⟩,⟨⟨Z477,(R (R Z5816 u63 63) u127 127),Z477,Z477⟩,⟨(R u84 Z1226 84),(R (R Z7796 u52 52) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u62 (R u46 Z2358 46) 62),Z3591⟩,⟨⟨Z653,(R Z6144 u99 99),Z653,Z653⟩,(R u29 Z1564 29),Z2632,(R (R Z4774 u42 42) u106 106)⟩,⟨⟨Z807,Z6440,Z807,Z807⟩,Z1836,(R u57 Z2946 57),(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5311 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),(R (R Z6528 u52 52) u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u102 Z1905 102),(R u57 Z3020 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z5649 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1125,(R (R Z7168 u52 52) u116 116),Z1125,Z1125⟩,Z2222,Z3388⟩,⟨⟨(R Z541 u67 67),(R (R Z5868 u63 63) u127 127),(R Z541 u67 67),(R Z541 u67 67)⟩,(R u92 Z1317 92),(R u46 Z2458 46),Z3663⟩,⟨⟨(R Z704 u110 110),Z6240,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1652,(R u126 Z2800 126),(R (R (R (R Z4867 u42 42) u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5417 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z941 u3 3) u20 20),(R Z6632 u99 99),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u7 Z1986 7),(R Z3118 u116 116)⟩,⟨⟨(R u71 Z368 71),(R (R Z5758 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z7472 u52 52) u99 99) u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2261,Z3488⟩,⟨⟨Z577,Z6012,Z577,Z577⟩,(R u92 (R u84 Z1428 84) 92),(R Z2504 u110 110),Z3801⟩,⟨⟨(R u71 Z745 71),Z6308,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u102 Z1739 102),Z2848,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5483,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z6700,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z2035,(R Z3315 u127 127)⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5782 u42 42) u63 63) u106 106) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z7701,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u46 Z2299 46),Z3547⟩,⟨⟨(R u29 Z609 29),Z6084,(R u29 Z609 29),(R u29 Z609 29)⟩,(R u126 Z1541 126),Z2556,Z3861⟩,⟨⟨Z785,Z6380,Z785,Z785⟩,(R Z1790 u3 3),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5019 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5614 u42 42) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1074 u69 69) u93 93),(R (R Z6876 u52 52) u116 116),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,Z2083,Z3351⟩,⟨⟨(R Z488 u106 106),Z5829,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u57 Z1239 57),(R (R (R Z7825 u52 52) u99 99) u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2402,Z3610⟩,⟨⟨(R u46 Z659 46),Z6168,(R u46 Z659 46),(R u46 Z659 46)⟩,(R (R Z1602 u93 93) u127 127),(R (R Z2660 u99 99) u116 116),Z4795⟩,⟨⟨(R u1 Z814 1),Z6460,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1865 u99 99) u116 116),(R u121 Z2953 121),(R (R Z5246 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5342 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),Z6580,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u102 Z1951 102),(R u57 Z3034 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z5665 u42 42) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R (R Z7285 u52 52) u116 116),Z1129,Z1129⟩,(R Z2239 u99 99),Z3422⟩,⟨⟨Z546,Z5956,Z546,Z546⟩,Z1339,(R u46 Z2467 46),Z3690⟩,⟨⟨(R u7 Z713 7),Z6260,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u1 Z1666 1),(R u126 Z2809 126),(R (R Z4882 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5444 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R (R (R Z6648 u52 52) u99 99) u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1993 7),(R u126 Z3197 126)⟩,⟨⟨Z387,(R (R Z5764 u42 42) u106 106),Z387,Z387⟩,⟨(R u71 Z1169 71),(R (R Z7559 u52 52) u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2275,Z3498⟩,⟨⟨(R u92 Z582 92),Z6028,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u92 (R u84 Z1435 84) 92),(R u57 Z2512 57),Z3821⟩,⟨⟨(R u71 Z751 71),Z6328,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u102 Z1751 102),Z2855,Z4961⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5499,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u29 Z1025 29),Z6739,(R u29 Z1025 29),(R u29 Z1025 29)⟩,(R Z2054 u38 38),Z3320⟩,⟨⟨Z436,(R (R Z5786 u42 42) u106 106),Z436,Z436⟩,⟨(R u84 Z1209 84),Z7775,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2332,Z3564⟩,⟨⟨Z626,Z6104,Z626,Z626⟩,(R u126 Z1546 126),(R (R (R Z2586 u52 52) u54 54) u58 58),Z3868⟩,⟨⟨Z797,Z6404,Z797,Z797⟩,Z1820,(R Z2925 u116 116),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5619,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z6937,Z1079,Z1079⟩,(R u121 Z2121 121),Z3357⟩,⟨⟨Z509,(R (R Z5836 u63 63) u127 127),Z509,Z509⟩,⟨(R u57 (R u29 Z1253 29) 57),(R (R Z7838 u52 52) u116 116),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,Z2431,Z3616⟩,⟨⟨Z680,Z6184,Z680,Z680⟩,Z1606,(R (R Z2664 u99 99) u116 116),Z4836⟩,⟨⟨(R u65 Z843 65),Z6476,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1870 u116 116),(R u121 Z2957 121),(R (R Z5270 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5374 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R (R Z6596 u52 52) u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R u102 Z1971 102) u110 110),(R u121 Z3059 121)⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z5671 u42 42) u63 63) u106 106) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R (R Z7390 u52 52) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2247,Z3441⟩,⟨⟨Z553,Z5972,Z553,Z553⟩,(R Z1363 u28 28),Z2486,Z3742⟩,⟨⟨(R u7 Z722 7),Z6276,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1694 65),(R u126 Z2816 126),(R (R Z4897 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5467 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z6664,Z958,Z958⟩,(R u71 Z2007 71),(R u126 Z3208 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5768 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z7616 u52 52) u99 99) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2287,Z3505⟩,⟨⟨(R u92 Z588 92),Z6044,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 Z1443 92),(R u121 Z2538 121),Z3830⟩,⟨⟨Z771,(R (R Z6344 u52 52) u116 116),Z771,Z771⟩,Z1770,Z2864,Z4982⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5508 u63 63) u127 127),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u29 Z1041 29),(R (R Z6816 u52 52) u116 116),(R u29 Z1041 29),(R u29 Z1041 29)⟩,(R u102 Z2059 102),Z3325⟩,⟨⟨Z461,(R (R Z5801 u63 63) u127 127),Z461,Z461⟩,⟨(R u84 Z1220 84),(R (R Z7789 u52 52) u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2344 u110 110),Z3574⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6120,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R u29 Z1555 29),Z2611,Z4745⟩,⟨⟨Z802,(R Z6424 u99 99),Z802,Z802⟩,Z1827,(R Z2929 u116 116),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5625,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z7032 u52 52) u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2128 121),Z3375⟩,⟨⟨(R Z518 u3 3),(R (R Z5849 u63 63) u127 127),(R Z518 u3 3),(R Z518 u3 3)⟩,(R u121 Z1277 121),Z2440,Z3635⟩,⟨⟨Z689,(R Z6208 u99 99),Z689,Z689⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2740 u54 54) u61 61),(R (R Z4859 u42 42) u106 106)⟩,⟨⟨(R u65 Z854 65),Z6492,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1893 u5 5) u38 38),(R u121 Z2961 121),(R (R (R (R Z5276 u42 42) u63 63) u106 106) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24892 ok24892)
