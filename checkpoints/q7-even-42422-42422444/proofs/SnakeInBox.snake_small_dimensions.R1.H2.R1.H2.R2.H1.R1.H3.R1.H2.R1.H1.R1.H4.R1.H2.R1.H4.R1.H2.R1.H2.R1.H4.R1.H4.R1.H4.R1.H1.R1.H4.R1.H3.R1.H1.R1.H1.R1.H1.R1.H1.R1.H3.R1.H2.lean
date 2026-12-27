import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s21651 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112162400469046) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 7674584199774221926408) (lf 26941055131685) (lf 26941055131685)) (lf 14832803989) (lf 3277119)) (node (node (lf 1400971) (lf 128656283091016) (lf 1400971) (lf 1400971)) (node (lf 65424767508503) (lf 6272568606372032331796) (lf 65424767508503) (lf 65424767508503)) (lf 15772475619) (lf 1026906486276390940)) (node (node (lf 46732801187861) (lf 1130525561656688652) (lf 46732801187861) (lf 46732801187861)) (node (lf 125907840344261) (lf 738675005042491418) (lf 125907840344261) (lf 125907840344261)) (lf 131407411994831) (lf 136355146457194)) (node (node (lf 2885984291) (lf 1130507971483648042) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323595) (lf 8560226106682844512324) (lf 130306155323595) (lf 130306155323595)) (lf 3227907) (lf 15033663516))) (node (node (node (lf 1204363) (lf 16644489270) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 7453367386077380771848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16711868617) (lf 3391829)) (node (node (lf 7527046286980775231620) (lf 16644735060) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772813337) (lf 7231862348601457147924) (lf 31339772813337) (lf 31339772813337)) (lf 9003074083391570215076) (lf 918834388870463542)) (node (node (lf 10256777031044749778962) (lf 1130500273559961622) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1468229558850879554) (lf 15972810808) (lf 1468229558850879554) (lf 1468229558850879554)) (lf 7047094321) (lf 1035926877187244056)) (node (node (lf 15369281699) (lf 1130511271360757822) (lf 15369281699) (lf 15369281699)) (lf 663631) (lf 3244303) (lf 112161729380396))) (node (node (node (lf 4630814725) (lf 14362001466) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 7231799293808627335180) (lf 1450033) (lf 1450033)) (lf 9224371956382669815962) (lf 3441003)) (node (node (lf 1187857) (lf 1035953273654001764) (lf 1187857) (lf 1187857)) (node (lf 106115691372719) (lf 8560199058696801173524) (lf 106115691372719) (lf 106115691372719)) (lf 57731273498697) (lf 128652189450298)) (node (node (lf 50029859659795) (lf 1130517866014703642) (lf 50029859659795) (lf 50029859659795)) (node (lf 128106595131529) (lf 7453340379872779288612) (lf 128106595131529) (lf 128106595131529)) (lf 1859795) (lf 136352864206872)) (node (node (lf 12282290339) (lf 1130534363252768862) (lf 12282290339) (lf 12282290339)) (lf 114912858317001) (lf 3227941) (lf 954862082686664756))) (node (node (node (lf 40133852274697) (lf 15705047146) (lf 40133852274697) (lf 40133852274697)) (node (lf 819754100241744018) (lf 7674593209172499939340) (lf 819754100241744018) (lf 819754100241744018)) (lf 123710025162959) (lf 109960223064088)) (node (node (lf 1812111379) (lf 1130494775062216712) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 909809593067438102) (lf 13624713411) (lf 13624713411)) (lf 131407546245323) (lf 1035945571099918422)) (node (node (lf 103914386137229) (lf 1130494776941264932) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410416439491) (lf 909831583300042808) (lf 120410416439491) (lf 120410416439491)) (lf 16577650871) (lf 1008900885000323100)) (node (node (lf 127555161342116) (lf 7231799291609604079624) (lf 127555161342116) (lf 127555161342116)) (lf 14430150867) (lf 3244337) (lf 128654940913716)))) (node (node (node (node (lf 286739) (lf 8486466144289054965814) (lf 286739) (lf 286739)) (node (lf 1351106279510458404) (lf 8781397851398063046664) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1761367) (lf 3162439)) (node (node (lf 80999653353768227677749252) (lf 1117010369022967884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93696104703966975552176150) (lf 8559964871516177481748) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15772442787) (lf 819749699509993516)) (node (node (lf 117110136283283) (lf 1130494775867523092) (lf 117110136283283) (lf 117110136283283)) (node (lf 125907840311429) (lf 11006312484) (lf 125907840311429) (lf 125907840311429)) (lf 1076488969238724782) (lf 819740897712504856)) (node (node (lf 15235063971) (lf 1130525563669954602) (lf 15235063971) (lf 15235063971)) (lf 114912724033677) (lf 3350935) (lf 16644276252))) (node (node (node (lf 1597587) (lf 1053952271081603130) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 7674755336560062316552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16711950537) (lf 3539285)) (node (node (lf 647199) (lf 136354475982934) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 7231889370199221420052) (lf 34638576050203) (lf 34638576050203)) (lf 7047274535) (lf 123157517262902)) (node (node (lf 117657878806662) (lf 1130517865746268182) (lf 117657878806662) (lf 117657878806662)) (node (lf 5436416069) (lf 122058944790596) (lf 5436416069) (lf 5436416069)) (lf 679987) (lf 963870381587218456)) (node (node (lf 11611185285) (lf 1130531062570352702) (lf 11611185285) (lf 11611185285)) (lf 778319) (lf 3162391) (lf 1117010366875484204))) (node (node (node (lf 13221568645) (lf 15435874362) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 693631312187310092) (lf 12953460909) (lf 12953460909)) (lf 14832853149) (lf 3359091)) (node (node (lf 3288473609) (lf 2031840) (lf 3288473609) (lf 3288473609)) (node (lf 105565935550638) (lf 10066788374) (lf 105565935550638) (lf 105565935550638)) (lf 136904835915977) (lf 918844284475113544)) (node (node (lf 85232590957988797898440714) (lf 16845684774) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15638012041) (lf 999890383050047526) (lf 15638012041) (lf 15638012041)) (lf 2040053) (lf 1026932871938015256)) (node (node (lf 8486322024707295297670) (lf 7674476113383164837896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912724066449) (lf 3260711) (lf 1053947878001426484))) (node (node (node (lf 1188989885655097348) (lf 1117009269242888264) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1387139475112869908) (lf 909804095509299212) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 122610177982670) (lf 119855827861528)) (node (node (lf 12013707411) (lf 1130517864806744072) (lf 12013707411) (lf 12013707411)) (node (lf 1017928978064244931) (lf 7453367393773962166294) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 9224444023324234498218) (lf 14630871130)) (node (node (lf 990895282651873428) (lf 1130496976098770982) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8634058124478226456770) (lf 1071964470836232248) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2056411) (lf 98966515908636)) (node (node (lf 127555161325704) (lf 8559964864919107715080) (lf 127555161325704) (lf 127555161325704)) (lf 14698602707) (lf 3506485) (lf 981884780365168694)))) (node (node (node (node (lf 1106053) (lf 119858981978166) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 882780298319167496) (lf 97318390292621) (lf 97318390292621)) (lf 14430134423) (lf 3342663)) (node (node (lf 112709673787525) (lf 126457528238156) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802505322663) (lf 90169885884436) (lf 135802505322663) (lf 135802505322663)) (lf 1603338648727339044) (lf 136350985707564)) (node (node (lf 117110136283269) (lf 1130507970007253012) (lf 117110136283269) (lf 117110136283269)) (node (lf 8412634141899923931268) (lf 111062083518506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909417) (lf 136349911056408)) (node (node (lf 12013887651) (lf 1130511270421233712) (lf 12013887651) (lf 12013887651)) (lf 8707854109071898132676) (lf 3260681) (lf 8486322023603420708908))) (node (node (node (lf 872488965) (lf 981896874993221690) (lf 872488965) (lf 872488965)) (node (lf 16040468655) (lf 8560226073697495678984) (lf 16040468655) (lf 16040468655)) (lf 136354475983048) (lf 3514795)) (node (node (lf 1433745) (lf 8634112172065223917654) (lf 1433745) (lf 1433745)) (node (lf 12953559221) (lf 882786895388934164) (lf 12953559221) (lf 12953559221)) (lf 1108016365787996386) (lf 136351656763446)) (node (node (lf 31337759301653) (lf 1130493676758532122) (lf 31337759301653) (lf 31337759301653)) (node (lf 5436416009) (lf 127556905664586) (lf 5436416009) (lf 5436416009)) (lf 2007219) (lf 109964048269336)) (node (node (lf 15369281669) (lf 1130517869235929162) (lf 15369281669) (lf 15369281669)) (lf 16040730831) (lf 3408153) (lf 126455380754476))) (node (node (node (lf 11074183301) (lf 14228652116) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 9395699724) (lf 3691421747) (lf 3691421747)) (lf 14832804045) (lf 3219847)) (node (node (lf 11879456909) (lf 16644866148) (lf 11879456909) (lf 11879456909)) (node (lf 12953567420) (lf 127553416003606) (lf 12953567420) (lf 12953567420)) (lf 15638241481) (lf 136352864723016)) (node (node (lf 119857237680266) (lf 2056248) (lf 119857237680266) (lf 119857237680266)) (node (lf 58829979639883) (lf 8560289140584953397286) (lf 58829979639883) (lf 58829979639883)) (lf 2023543) (lf 14227767320)) (node (node (lf 11879637129) (lf 666607515399782408) (lf 11879637129) (lf 11879637129)) (lf 941365585509941392) (lf 3244331) (lf 8486457135990288580660))) (node (node (node (lf 13490069641) (lf 1026943873765376072) (lf 13490069641) (lf 13490069641)) (node (lf 1098981675319574692) (lf 7674728317161321299980) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1859683) (lf 1105944)) (node (node (lf 14161207443) (lf 1130488178260787212) (lf 14161207443) (lf 14161207443)) (node (lf 55531042054213) (lf 8560289131788860375062) (lf 55531042054213) (lf 55531042054213)) (lf 15906726117) (lf 1835143)) (node (node (lf 2080595991) (lf 1130511269750145062) (lf 2080595991) (lf 2080595991)) (node (lf 8634058123378647646346) (lf 999913472794427448) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2007229) (lf 1053928081825677340)) (node (node (lf 10994736873683535806474) (lf 8559982879317617229832) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 14698569875) (lf 3424567) (lf 918839889314283574)))) (node (node (node (node (lf 1597573) (lf 125356540198966) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 1044909887320424456) (lf 130304007577765) (lf 130304007577765)) (lf 14430150857) (lf 3342667)) (node (node (lf 6346382602072256233604) (lf 15034122324) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974220161174) (lf 107762072190996) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 128108474179749) (lf 136351522545716)) (node (node (lf 954862087049461892) (lf 1130488178931875862) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6912811075) (lf 13556596792) (lf 6912811075) (lf 6912811075)) (lf 909361) (lf 1026915279751708696)) (node (node (lf 55528894341157) (lf 1130534360165761072) (lf 55528894341157) (lf 55528894341157)) (lf 8707854107422429315212) (lf 3244301) (lf 12886310956))) (node (node (node (lf 1409392645) (lf 963886874261880890) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 7453151215494289850380) (lf 12819226791) (lf 12819226791)) (lf 9224371956933029675210) (lf 3457381)) (node (node (lf 1433735) (lf 125358956118106) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 1071938082557067284) (lf 1564735) (lf 1564735)) (lf 1108016365787996326) (lf 117657073008698)) (node (node (lf 10330428896601853558792) (lf 137999044509722) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12101532530700077006856) (lf 7674611236765148987428) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2023603) (lf 981894675969933336)) (node (node (lf 161631833481250) (lf 1130534361910591562) (lf 161631833481250) (lf 161631833481250)) (lf 1071978771065200842) (lf 3277083) (lf 7822239241346715402292))) (node (node (node (lf 1122439) (lf 1835200) (lf 1122439) (lf 1122439)) (node (lf 12148170915) (lf 738667308461096972) (lf 12148170915) (lf 12148170915)) (lf 1576312102422429726) (lf 94567328481304)) (node (node (lf 14027202705) (lf 1130480481410842632) (lf 14027202705) (lf 14027202705)) (node (lf 1597507) (lf 8191102048734865047574) (lf 1597507) (lf 1597507)) (lf 61030076604459) (lf 123159530496084)) (node (node (lf 15944730714125) (lf 16846028880) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 1071950177184972842) (lf 120410416455883) (lf 120410416455883)) (lf 16712130775) (lf 15301640216)) (node (node (lf 15637815461) (lf 8781316786604770230280) (lf 15637815461) (lf 15637815461)) (lf 1728595) (lf 3457325) (lf 117659824472116))) (node (node (node (lf 352267) (lf 8634112164368642523208) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 8781559983183671934988) (lf 1499191) (lf 1499191)) (lf 15504023779) (lf 85771235573788)) (node (node (lf 1220629) (lf 1130500272888872972) (lf 1220629) (lf 1220629)) (node (lf 117111747289283) (lf 10335223834) (lf 117111747289283) (lf 117111747289283)) (lf 15906676909) (lf 15301959780)) (node (node (lf 6375596055) (lf 1130531060959739942) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921869) (lf 7674728344649111994430) (lf 44535388921869) (lf 44535388921869)) (lf 1126034063100707004) (lf 8486457122796149047324)) (node (node (lf 1053937981860438154) (lf 111059801817096) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1531270608053633044) (lf 3391803) (lf 109963377180726))))) (node (node (node (node (node (lf 286725) (lf 8486457137089800208438) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 7231871349203642138632) (lf 26941055131661) (lf 26941055131661)) (lf 14295802005) (lf 3309887)) (node (node (lf 1663115) (lf 16644636744) (lf 1663115) (lf 1663115)) (node (lf 34638307581975) (lf 675621311724306452) (lf 34638307581975) (lf 34638307581975)) (lf 15504007363) (lf 1053928084040663068)) (node (node (lf 46732801122309) (lf 1130534357749841932) (lf 46732801122309) (lf 46732801122309)) (node (lf 125908377215173) (lf 765696602806763546) (lf 125908377215173) (lf 125908377215173)) (lf 131407411994799) (lf 15704612970)) (node (node (lf 2886000675) (lf 1130511270018580522) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 8560289163674697580624) (lf 114912724082829) (lf 114912724082829)) (lf 3252619) (lf 8486529180390187106332))) (node (node (node (lf 1335435) (lf 918844280247222330) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 7674728314962298044424) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101239497) (lf 3424597)) (node (node (lf 139275) (lf 1117012568717344854) (lf 139275) (lf 139275)) (node (lf 1405154423445291032) (lf 747678905762365460) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 9003074085041038983332) (lf 954863185889493046)) (node (node (lf 10256777044239291965458) (lf 1130507970141470742) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1468229559387799624) (lf 111063425695806) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 663601) (lf 136351521865752)) (node (node (lf 125905692565667) (lf 1130514569895690302) (lf 125905692565667) (lf 125905692565667)) (lf 6376005711) (lf 3260687) (lf 1008922876306948140))) (node (node (node (lf 9463472261) (lf 1035947767908483130) (lf 9463472261) (lf 9463472261)) (node (lf 167129056116752) (lf 7453160222693544607756) (lf 167129056116752) (lf 167129056116752)) (lf 15101305051) (lf 3457387)) (node (node (lf 1140957193) (lf 15302656100) (lf 1140957193) (lf 1140957193)) (node (lf 105565935550638) (lf 8781695095570539806740) (lf 105565935550638) (lf 105565935550638)) (lf 7047274569) (lf 16644137018)) (node (node (lf 50031738740763) (lf 1130525562596212762) (lf 50031738740763) (lf 50031738740763)) (node (lf 15638077641) (lf 7674728330355460833316) (lf 15638077641) (lf 15638077641)) (lf 1859763) (lf 13422362648)) (node (node (lf 12282355879) (lf 1130534363923857512) (lf 12282355879) (lf 12282355879)) (lf 123709085573325) (lf 3162407) (lf 900825490670551092))) (node (node (node (lf 1188963496839159812) (lf 2031808) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1482805) (lf 765688906225369100) (lf 1482805) (lf 1482805)) (lf 122610245099727) (lf 109960491499544)) (node (node (lf 1812127763) (lf 1130496974085505032) (lf 1812127763) (lf 1812127763)) (node (lf 14161584323) (lf 936831191234314262) (lf 14161584323) (lf 14161584323)) (lf 131407411962027) (lf 1035945568885194763)) (node (node (lf 121506572181645) (lf 1130507971080994852) (lf 121506572181645) (lf 121506572181645)) (node (lf 129206509461699) (lf 1044939574134423608) (lf 129206509461699) (lf 129206509461699)) (lf 16712130793) (lf 94568469331996)) (node (node (lf 1044931881714614408) (lf 7453160220494521352200) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14698586323) (lf 3375413) (lf 16644472884)))) (node (node (node (node (lf 548883) (lf 1117010367546572854) (lf 548883) (lf 548883)) (node (lf 1351104630041640972) (lf 7674611221371986198536) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 6376054807) (lf 3211591)) (node (node (lf 81000833945388945089052676) (lf 119860458373196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015642841255) (lf 8781325800401094754324) (lf 105015642841255) (lf 105015642841255)) (lf 8634112179769926238370) (lf 954857688331354156)) (node (node (lf 99516339626117) (lf 1130496974890811412) (lf 99516339626117) (lf 99516339626117)) (node (lf 125908377182341) (lf 111061680865316) (lf 125908377182341) (lf 125908377182341)) (lf 131407344681134) (lf 85765799510040)) (node (node (lf 11476983971) (lf 1130531061228175402) (lf 11476983971) (lf 11476983971)) (lf 121510062301325) (lf 3514795) (lf 7527082324569524437036))) (node (node (node (lf 1597603) (lf 136352864206906) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 8560199052099731406856) (lf 11879702699) (lf 11879702699)) (lf 123159665344712) (lf 3359063)) (node (node (lf 1216014782356914186) (lf 15034138710) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 1414164371814629418) (lf 792714902036152340) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6913024039) (lf 1026920779927552054)) (node (node (lf 963870385950048390) (lf 1130525562327777302) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7047028805) (lf 127556503011396) (lf 7047028805) (lf 7047028805)) (lf 1666396739890462770) (lf 1026920777309929496)) (node (node (lf 15369347237) (lf 1130517868833275972) (lf 15369347237) (lf 15369347237)) (lf 909391) (lf 3227927) (lf 117659287601196))) (node (node (node (lf 10000375941) (lf 15704342586) (lf 10000375941) (lf 10000375941)) (node (lf 12953460881) (lf 7231817308207136849932) (lf 12953460881) (lf 12953460881)) (lf 15101305045) (lf 3252619)) (node (node (lf 5435957257) (lf 1117019166726733924) (lf 5435957257) (lf 5435957257)) (node (lf 12819284142) (lf 107762206408726) (lf 12819284142) (lf 12819284142)) (lf 16712016103) (lf 963880280480464968)) (node (node (lf 85232590957989897410068490) (lf 16845717546) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1044949476249731208) (lf 1044926379994841126) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2007269) (lf 1026937269984591896)) (node (node (lf 11879637157) (lf 5534689829625983565832) (lf 11879637157) (lf 11879637157)) (lf 123709085556881) (lf 3309863) (lf 109963242962996))) (node (node (node (lf 1188989885655154697) (lf 116561655005256) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1387137825643986964) (lf 936825693676175372) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101321425) (lf 15033491480)) (node (node (lf 14161191059) (lf 1130525561388253192) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 7674728322658879438870) (lf 1613893) (lf 1613893)) (lf 9224444023324234301610) (lf 125359359058020)) (node (node (lf 990895282651873420) (lf 1130500274633703462) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8043708269824413548682) (lf 936859778536783928) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056429) (lf 918820090991296540)) (node (node (lf 1400875) (lf 8781325793804024987656) (lf 1400875) (lf 1400875)) (lf 14430134467) (lf 3522869) (lf 1053942375476838454)))) (node (node (node (node (lf 1138821) (lf 1035951071812173878) (lf 1138821) (lf 1138821)) (node (lf 103915460059301) (lf 909801896486043656) (lf 103915460059301) (lf 103915460059301)) (lf 14967038103) (lf 3408201)) (node (node (lf 112710479126669) (lf 16644669516) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802505322647) (lf 93468420816916) (lf 135802505322647) (lf 135802505322647)) (lf 1603336999258325028) (lf 954862086377865268)) (node (node (lf 810733704834072708) (lf 1130514567077117972) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412670170696942895236) (lf 11811618864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449944145) (lf 10469212184)) (node (node (lf 15235113123) (lf 1130514568956166192) (lf 15235113123) (lf 15235113123)) (lf 8117504253868195217548) (lf 3293449) (lf 981879282807029804))) (node (node (node (lf 1409359877) (lf 1035940071326974010) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 8560289124092278980616) (lf 11745452199) (lf 11745452199)) (lf 136354475966664) (lf 3375461)) (node (node (lf 1695889) (lf 126458199326806) (lf 1695889) (lf 1695889)) (node (lf 12953559213) (lf 909808493555810324) (lf 12953559213) (lf 12953559213)) (lf 9076870068535266394278) (lf 136351656796214)) (node (node (lf 31337759301641) (lf 1130494776270176282) (lf 31337759301641) (lf 31337759301641)) (node (lf 7047028745) (lf 130855440597066) (lf 7047028745) (lf 7047028745)) (lf 2056439) (lf 1572888)) (node (node (lf 125905692565637) (lf 1130525565817438282) (lf 125905692565637) (lf 125905692565637)) (lf 14966972619) (lf 3490073) (lf 128654404042796))) (node (node (node (lf 13221666949) (lf 14362869846) (lf 13221666949) (lf 13221666949)) (node (lf 3959857203) (lf 104463000387596) (lf 3959857203) (lf 3959857203)) (lf 14832803997) (lf 3416479)) (node (node (lf 14026940557) (lf 128658296356966) (lf 14026940557) (lf 14026940557)) (node (lf 106115624304816) (lf 6272631657866327261206) (lf 106115624304816) (lf 106115624304816)) (lf 16712016073) (lf 136352864755784)) (node (node (lf 981870491076804746) (lf 16845881406) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 58829979607107) (lf 8781650069469870669862) (lf 58829979607107) (lf 58829979607107)) (lf 7986798647) (lf 14362001432)) (node (node (lf 15637815463) (lf 7231790284410349322248) (lf 15637815463) (lf 15637815463)) (lf 1008921229322190992) (lf 3260715) (lf 1117009267900710964))) (node (node (node (lf 900799099506311300) (lf 15034024008) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1098981675319574676) (lf 7674755338759085572108) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 6913040483) (lf 774704907143184412)) (node (node (lf 12013756563) (lf 16845471756) (lf 12013756563) (lf 12013756563)) (node (lf 55531042086981) (lf 90170288537626) (lf 55531042086981) (lf 55531042086981)) (lf 15906726093) (lf 1835147)) (node (node (lf 4228112411) (lf 1130514568285077542) (lf 4228112411) (lf 4228112411)) (node (lf 8634058124478159274122) (lf 1044949469739221048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1941725) (lf 8486403079600620503068)) (node (node (lf 10994736881380184383498) (lf 91268592222216) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 8043744303020015894674) (lf 3178809) (lf 963875885588070454)))) (node (node (node (node (lf 1204359) (lf 8634112154473037873206) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 7231979435594699227144) (lf 103915728511117) (lf 103915728511117)) (lf 16711868629) (lf 3178833)) (node (node (lf 7526974222789667537028) (lf 1117018066141347924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107986125593821334) (lf 111060607123476) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9003074085041039229124) (lf 136351522578484)) (node (node (lf 954862087519248516) (lf 16845553686) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 6912860233) (lf 13959299128) (lf 6912860233) (lf 6912860233)) (lf 7449747505) (lf 136350984929304)) (node (node (lf 10773132750418740527108) (lf 138001460478008) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8707854109071898083468) (lf 3293453) (lf 1117002670293975084))) (node (node (node (lf 2483134469) (lf 123159530078266) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 6051207673089068548108) (lf 16040452263) (lf 16040452263)) (lf 9224371956933029675162) (lf 3506533)) (node (node (lf 1695879) (lf 126458467762266) (lf 1695879) (lf 1695879)) (node (lf 1432179320012849182) (lf 7453367392674450538516) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 1108016365720846502) (lf 119855827861562)) (node (node (lf 1269787) (lf 1130507970409906202) (lf 1269787) (lf 1269787)) (node (lf 114912455598217) (lf 792723698129174564) (lf 114912455598217) (lf 114912455598217)) (lf 2056419) (lf 123158724673560)) (node (node (lf 161635054706722) (lf 1130525566220091472) (lf 161635054706722) (lf 161635054706722)) (lf 1712209) (lf 3293467) (lf 7896026217641687826484))) (node (node (node (lf 1237127) (lf 15302393956) (lf 1237127) (lf 1237127)) (node (lf 12148170899) (lf 7453223273088327909388) (lf 12148170899) (lf 12148170899)) (lf 12913148743045081579550) (lf 98965375057944)) (node (node (lf 936845489248239752) (lf 1130488177992351752) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 565315) (lf 6494019608349008805910) (lf 565315) (lf 565315)) (lf 1630363545429098570) (lf 1035944471588290644)) (node (node (lf 156132597465100) (lf 16846143582) (lf 156132597465100) (lf 156132597465100)) (node (lf 129206509478091) (lf 8781695107665167712298) (lf 129206509478091) (lf 129206509478091)) (lf 16712130743) (lf 15435874328)) (node (node (lf 15637717129) (lf 82472499068936) (lf 15637717129) (lf 15637717129)) (lf 5839167571) (lf 3522861) (lf 119858847760436))) (node (node (node (lf 614411) (lf 1117019164847685704) (lf 614411) (lf 614411)) (node (lf 34638441930791) (lf 5682272796012252938260) (lf 34638441930791) (lf 34638441930791)) (lf 15772459235) (lf 900805696709787676)) (node (node (lf 29139004497941) (lf 1130507969470382092) (lf 29139004497941) (lf 29139004497941)) (node (lf 125907840311491) (lf 104463939911706) (lf 125907840311491) (lf 125907840311491)) (lf 15906480301) (lf 1053968765970890854)) (node (node (lf 6375858207) (lf 1130534359494672422) (lf 6375858207) (lf 6375858207)) (node (lf 42336231399437) (lf 7674755366246876266558) (lf 42336231399437) (lf 42336231399437)) (lf 3162371) (lf 1117009266290098204)) (node (node (lf 1053936882281627786) (lf 114358336749576) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 186922681532436) (lf 3440955) (lf 7896125297933001785398))))) (node (node (node (node (node (lf 548869) (lf 116560447045686) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 7674593206973476683784) (lf 24741897609229) (lf 24741897609229)) (lf 121510330671253) (lf 3350935)) (node (node (lf 1155085) (lf 1117009269511323724) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 7231799298206673846292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15504007331) (lf 136349911965724)) (node (node (lf 99516339626131) (lf 1130485979774369812) (lf 99516339626131) (lf 99516339626131)) (node (lf 125908377247941) (lf 8781415875692177211418) (lf 125908377247941) (lf 125908377247941)) (lf 131407344877774) (lf 2031751)) (node (node (lf 11476967587) (lf 1130514568553513002) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 8781695128555888640080) (lf 112713566560397) (lf 112713566560397)) (lf 3293443) (lf 126454307012636))) (node (node (node (lf 1597579) (lf 954873077803057210) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 8191237149027105013768) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16711950549) (lf 3473749)) (node (node (lf 253969) (lf 119861129461846) (lf 253969) (lf 253969)) (node (lf 171527639580696) (lf 7231871355800711905300) (lf 171527639580696) (lf 171527639580696)) (lf 1892455) (lf 981884783653765174)) (node (node (lf 118209782145171) (lf 1103492969447112726) (lf 118209782145171) (lf 118209782145171)) (node (lf 1468229559387799618) (lf 111063828348996) (lf 1468229559387799618) (lf 1468229559387799618)) (lf 811091) (lf 12080021528)) (node (node (lf 125906229436579) (lf 1130517868430622782) (lf 125906229436579) (lf 125906229436579)) (lf 647243) (lf 3293455) (lf 1117009267363840044))) (node (node (node (lf 10000343173) (lf 14630469690) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 7674521151578461880332) (lf 11879702701) (lf 11879702701)) (lf 14832853205) (lf 3285391)) (node (node (lf 3288473613) (lf 15436873830) (lf 3288473613) (lf 3288473613)) (node (lf 12886466742) (lf 84672461881366) (lf 12886466742) (lf 12886466742)) (lf 7047258185) (lf 16644571275)) (node (node (lf 85231410240267290920763402) (lf 1130534358689366042) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14027399305) (lf 765703199876530214) (lf 14027399305) (lf 14027399305)) (lf 1728691) (lf 954875276826345496)) (node (node (lf 15503581351) (lf 7231754255613330292744) (lf 15503581351) (lf 15503581351)) (lf 123709085573321) (lf 3211559) (lf 963875885453852724))) (node (node (node (lf 9740205143287027277828) (lf 1008918480139419720) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 31339638464533) (lf 792710503989641228) (lf 31339638464533) (lf 31339638464533)) (lf 123160269373646) (lf 116557561364504)) (node (node (lf 10134659219) (lf 137997836550152) (lf 10134659219) (lf 10134659219)) (node (lf 15235326147) (lf 1044917583901818902) (lf 15235326147) (lf 15235326147)) (lf 129207851638955) (lf 14362402902)) (node (node (lf 846763051944411276) (lf 1130525563267301412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 129207314800843) (lf 909834881834975288) (lf 129207314800843) (lf 129207314800843)) (lf 136905708437736) (lf 8486313007608072929308)) (node (node (lf 127554490237064) (lf 7674521149379438624776) (lf 127554490237064) (lf 127554490237064)) (lf 14295916739) (lf 3391797) (lf 105565330554934)))) (node (node (node (node (lf 548899) (lf 117659958689846) (lf 548899) (lf 548899)) (node (lf 1351106279510409228) (lf 8781415865796572561416) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 12618104422856248672278) (lf 3227975)) (node (node (lf 81000834017446539126980612) (lf 1117018065604477004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642841239) (lf 693635710233821204) (lf 105015642841239) (lf 105015642841239)) (lf 1876069) (lf 963864887586111532)) (node (node (lf 117108525670533) (lf 1130500273425743892) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412670172896167502018) (lf 11140530214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407076245678) (lf 1026906483658555416)) (node (node (lf 12013854883) (lf 1130534359763107882) (lf 12013854883) (lf 12013854883)) (lf 130306155323533) (lf 3178761) (lf 1116991675177533484))) (node (node (node (lf 7158066364012550996100) (lf 13422362682) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 8781559980984648679432) (lf 11879702695) (lf 11879702695)) (lf 136354475983060) (lf 3277151)) (node (node (lf 1187979) (lf 1117018066275565654) (lf 1187979) (lf 1187979)) (node (lf 1414164371814629402) (lf 7231916391796985692180) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7449927719) (lf 1035927978913873974)) (node (node (lf 117659959222406) (lf 1130534358420930582) (lf 117659959222406) (lf 117659959222406)) (node (lf 4899512329) (lf 114362765934666) (lf 4899512329) (lf 4899512329)) (lf 2056437) (lf 1035927976698888216)) (node (node (lf 12148056197) (lf 1130525565414785092) (lf 12148056197) (lf 12148056197)) (lf 14027448523) (lf 3277079) (lf 1035951071141085228))) (node (node (node (lf 11074117765) (lf 2031674) (lf 11074117765) (lf 11074117765)) (node (lf 864788446912544912) (lf 90169349013516) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101305037) (lf 3449251)) (node (node (lf 5436219409) (lf 126459138850916) (lf 5436219409) (lf 5436219409)) (node (lf 106115691421873) (lf 111060741341206) (lf 106115691421873) (lf 106115691421873)) (lf 15638257865) (lf 123158725189704)) (node (node (lf 120407060603027) (lf 16845766704) (lf 120407060603027) (lf 120407060603027)) (node (lf 1663051) (lf 1071947978161717286) (lf 1663051) (lf 1663051)) (lf 2007253) (lf 1035944469373550616)) (node (node (lf 11208532105) (lf 5682263782215928414216) (lf 11208532105) (lf 11208532105)) (lf 123709085524113) (lf 3162411) (lf 1117004869854134324))) (node (node (node (lf 9731907717) (lf 117661166649416) (lf 9731907717) (lf 9731907717)) (node (lf 1387139475112755220) (lf 1071933684510556172) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15101305041) (lf 16644104216)) (node (node (lf 10403111059) (lf 1130534357481406472) (lf 10403111059) (lf 10403111059)) (node (lf 46734412161093) (lf 7674755344256643710998) (lf 46734412161093) (lf 46734412161093)) (lf 9224435015574619766954) (lf 126458870685798)) (node (node (lf 8117414155484147122316) (lf 137999849816102) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8634004080183119200394) (lf 1044946171204288568) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056413) (lf 954848888547131420)) (node (node (lf 58827831877675) (lf 84671522357256) (lf 58827831877675) (lf 58827831877675)) (lf 14430134419) (lf 3359031) (lf 136351656132662)))) (node (node (node (node (lf 1204357) (lf 15033876534) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 936823494652919816) (lf 95119232770189) (lf 95119232770189)) (lf 1108007568553951382) (lf 3195211)) (node (node (lf 112710479093893) (lf 119860995244116) (lf 112710479093893) (lf 112710479093893)) (node (lf 855784546461073558) (lf 9932570644) (lf 855784546461073558) (lf 855784546461073558)) (lf 1603338648727093284) (lf 963869285364187188)) (node (node (lf 954848892909928580) (lf 1130517865612050452) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8412670172895966150788) (lf 111062486171696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449944113) (lf 819749693805658136)) (node (node (lf 8338730055520019054755) (lf 1130517867491098672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8707800064226900869260) (lf 3178765) (lf 1053936877918699564))) (node (node (node (lf 2483101701) (lf 136353132675130) (lf 2483101701) (lf 2483101701)) (node (lf 12819226795) (lf 8781695088973470040072) (lf 12819226795) (lf 12819226795)) (lf 1794139) (lf 3391845)) (node (node (lf 1433739) (lf 128657222615126) (lf 1433739) (lf 1433739)) (node (lf 12953559197) (lf 936830091722686484) (lf 12953559197) (lf 12953559197)) (lf 1071984270166999206) (lf 12214919222)) (node (node (lf 31337759285257) (lf 1130496975293464602) (lf 31337759285257) (lf 31337759285257)) (node (lf 44535120437257) (lf 747687701855387684) (lf 44535120437257) (lf 44535120437257)) (lf 2023651) (lf 918844280247222296)) (node (node (lf 125906229436549) (lf 1103509465611436106) (lf 125906229436549) (lf 125906229436549)) (lf 16040714443) (lf 3195163) (lf 16644407340))) (node (node (node (lf 13221798021) (lf 14631305306) (lf 13221798021) (lf 13221798021)) (node (lf 3959873587) (lf 107761535320076) (lf 3959873587) (lf 3959873587)) (lf 14832738461) (lf 3383707)) (node (node (lf 11879456905) (lf 16644882534) (lf 11879456905) (lf 11879456905)) (node (lf 12953567408) (lf 6493992586751244533782) (lf 12953567408) (lf 12953567408)) (lf 1117020816129425608) (lf 13422878792)) (node (node (lf 119857170497674) (lf 16443326538) (lf 119857170497674) (lf 119857170497674)) (node (lf 99739700883462732043010058) (lf 792726996664057898) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986667575) (lf 14630469656)) (node (node (lf 15637733513) (lf 7674512142180183867400) (lf 15637733513) (lf 15637733513)) (lf 1008921229322158224) (lf 3309867) (lf 116560312827956))) (node (node (node (lf 106507) (lf 1117018065336041544) (lf 106507) (lf 106507)) (node (lf 9002857884217955877012) (lf 8191264172823892541452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7181475939) (lf 810733704162213916)) (node (node (lf 14161240211) (lf 1130494775330652172) (lf 14161240211) (lf 14161240211)) (node (lf 112713432342723) (lf 91269800181786) (lf 112713432342723) (lf 112713432342723)) (lf 15906726061) (lf 136354743804004)) (node (node (lf 6375596059) (lf 1130517866820010022) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 1044957166320730168) (lf 1679437) (lf 1679437)) (lf 1941693) (lf 109961632350236)) (node (node (lf 10994736881380117200906) (lf 9127264264) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 186922681647172) (lf 3277113) (lf 1035933479626129462)))) (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 7453340364479616499720) (lf 130304007577741) (lf 130304007577741)) (lf 15101255881) (lf 3244369)) (node (node (lf 7527046280383705464964) (lf 126458065109076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107989974220062870) (lf 122055723565076) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 9003074085041039229092) (lf 100064886734902)) (node (node (lf 47832447000599) (lf 1130494776001740822) (lf 47832447000599) (lf 47832447000599)) (node (lf 6912925769) (lf 14898937912) (lf 6912925769) (lf 6912925769)) (lf 860241) (lf 11543085080)) (node (node (lf 11611185315) (lf 138002265882680) (lf 11611185315) (lf 11611185315)) (lf 1695823) (lf 3162383) (lf 109962706092076))) (node (node (node (lf 4630618117) (lf 1035944469373550650) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 6272568601973985820684) (lf 16040583343) (lf 16040583343)) (lf 9224371956933029609626) (lf 3539301)) (node (node (lf 1695919) (lf 128657491050586) (lf 1695919) (lf 1695919)) (node (lf 174826577149982) (lf 7674728321559367811092) (lf 174826577149982) (lf 174826577149982)) (lf 1908841) (lf 15033524282)) (node (node (lf 50029859676187) (lf 1130511268944838682) (lf 50029859676187) (lf 50029859676187)) (node (lf 15638012101) (lf 7674638258362913259556) (lf 15638012101) (lf 15638012101)) (lf 2056403) (lf 1026930672914726936)) (node (node (lf 161635054829607) (lf 1130531063778312272) (lf 161635054829607) (lf 161635054829607)) (lf 5436448841) (lf 3490077) (lf 8412535051706494795828))) (node (node (node (lf 1368199) (lf 15436611686) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 7674584201973245181964) (lf 12282388643) (lf 12282388643)) (lf 123710025195735) (lf 100064886702104)) (node (node (lf 1204243) (lf 16845438984) (lf 1204243) (lf 1204243)) (node (lf 5033730115) (lf 765694403783507990) (lf 5033730115) (lf 5033730115)) (lf 1630363545429098538) (lf 14228185172)) (node (node (lf 86322065875085) (lf 16846225512) (lf 86322065875085) (lf 86322065875085)) (node (lf 129206375243971) (lf 882802288551723056) (lf 129206375243971) (lf 129206375243971)) (lf 16577781975) (lf 2031640)) (node (node (lf 15637815433) (lf 6272568599774962565128) (lf 15637815433) (lf 15637815433)) (lf 6107603027) (lf 3178801) (lf 15033860148))) (node (node (node (lf 1155211) (lf 126457259802696) (lf 1155211) (lf 1155211)) (node (lf 34638441930775) (lf 82473304375316) (lf 34638441930775) (lf 34638441930775)) (lf 15369789635) (lf 954848892238331932)) (node (node (lf 46731190542357) (lf 1130514566540247052) (lf 46731190542357) (lf 46731190542357)) (node (lf 125908377182403) (lf 107762474844186) (lf 125908377182403) (lf 125908377182403)) (lf 1067481769849749676) (lf 15436144742)) (node (node (lf 1335331) (lf 1130500274902138922) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 8560199081786545356862) (lf 44535388872717) (lf 44535388872717)) (lf 3187075) (lf 116558702215196)) (node (node (lf 1053937981793255562) (lf 127552476479496) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 14295916741) (lf 3473723) (lf 8486421108292781178934))))) (node (node (node (node (node (lf 286731) (lf 8043744286519220420662) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 8191102041038283653128) (lf 26941055082509) (lf 26941055082509)) (lf 9003002017000365523092) (lf 3547567)) (node (node (lf 42334217805837) (lf 8043744298613848326220) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 7674521155976508391444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15772442819) (lf 10470121500)) (node (node (lf 117108525670547) (lf 16845537300) (lf 117108525670547) (lf 117108525670547)) (node (lf 117111747289221) (lf 1044919782925074458) (lf 117111747289221) (lf 117111747289221)) (lf 131407344877742) (lf 2031755)) (node (node (lf 12013838499) (lf 1130517867088445482) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323589) (lf 8781695136252470034526) (lf 130306155323589) (lf 130306155323589)) (lf 3318163) (lf 128653330300956))) (node (node (node (lf 1335443) (lf 123158724673594) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 8560172030501967134728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16711852233) (lf 3490133)) (node (node (lf 647185) (lf 1026943874704900182) (lf 647185) (lf 647185)) (node (lf 171527639564312) (lf 765693304271880212) (lf 171527639564312) (lf 171527639564312)) (lf 7449944167) (lf 123157517230134)) (node (node (lf 100065692762246) (lf 1130514567211335702) (lf 100065692762246) (lf 100065692762246)) (node (lf 1646665) (lf 114362363281476) (lf 1646665) (lf 1646665)) (lf 811059) (lf 918834384642424856)) (node (node (lf 12148121765) (lf 1130525565012131902) (lf 12148121765) (lf 12148121765)) (lf 6375989323) (lf 3326223) (lf 116559775957036))) (node (node (node (lf 11074084997) (lf 1053968763756265530) (lf 11074084997) (lf 11074084997)) (node (lf 12953460911) (lf 6272586616372495335436) (lf 12953460911) (lf 12953460911)) (lf 14832853197) (lf 3482023)) (node (node (lf 5435957261) (lf 15705309290) (lf 5435957261) (lf 5435957261)) (node (lf 12886466734) (lf 91269531746326) (lf 12886466734) (lf 12886466734)) (lf 15638257893) (lf 1573003)) (node (node (lf 85232590957989897477251082) (lf 16845668388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 128107132035209) (lf 882796790993584166) (lf 128107132035209) (lf 128107132035209)) (lf 9224480056518695862450) (lf 123158993141784)) (node (node (lf 15503646887) (lf 7453115184498247565320) (lf 15503646887) (lf 15503646887)) (lf 123709085556937) (lf 3227943) (lf 1035933479491911732))) (node (node (node (lf 1188989885118226436) (lf 1117004871196311624) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1387139475112869924) (lf 882782497342423052) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 123160269340878) (lf 117656804573208)) (node (node (lf 10403094675) (lf 1130514566271811592) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 1071939182068695062) (lf 14161633475) (lf 14161633475)) (lf 9224444023324234498250) (lf 14630838362)) (node (node (lf 990878240020267148) (lf 1130534359360454692) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314768067) (lf 936856480001851448) (lf 129207314768067) (lf 129207314768067)) (lf 2056427) (lf 1116991674103791644)) (node (node (lf 127555161342088) (lf 8191029983444245594120) (lf 127555161342088) (lf 127555161342088)) (lf 14295916691) (lf 3473717) (lf 918834384642457654)))) (node (node (node (node (lf 9518817198302440800260) (lf 8486484158687564480566) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 97318390292645) (lf 792708304966385672) (lf 97318390292645) (lf 97318390292645)) (lf 14967038163) (lf 3293511)) (node (node (lf 81000834017453136398098442) (lf 1117019165116121164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015642742935) (lf 8781343814799604269076) (lf 105015642742935) (lf 105015642742935)) (lf 1603338648727339076) (lf 1053936880133685292)) (node (node (lf 117110136348821) (lf 137998641856532) (lf 117110136348821) (lf 117110136348821)) (node (lf 7822338331541218279556) (lf 111061815083046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1076488969238724782) (lf 1035913683047514136)) (node (node (lf 15235080355) (lf 1130507971886301232) (lf 15235080355) (lf 15235080355)) (lf 130305886822541) (lf 3227913) (lf 7527091331768779194412))) (node (node (node (lf 1089541) (lf 963882476215304250) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 8191291192222633558024) (lf 12819243183) (lf 12819243183)) (lf 136353804878024) (lf 3318163)) (node (node (lf 1187975) (lf 125358687682646) (lf 1187975) (lf 1187975)) (node (lf 1414162721943142426) (lf 855765297222058004) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407277777063) (lf 1053942377691824182)) (node (node (lf 13745439023113) (lf 16845586458) (lf 13745439023113) (lf 13745439023113)) (node (lf 7047094345) (lf 122059347443786) (lf 7047094345) (lf 7047094345)) (lf 2007267) (lf 116553870163992)) (node (node (lf 15369412773) (lf 1130534361507938372) (lf 15369412773) (lf 15369412773)) (lf 14966989007) (lf 3293463) (lf 15033794604))) (node (node (node (lf 13221601413) (lf 13423345736) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 93467883945996) (lf 1466419) (lf 1466419)) (lf 15101304989) (lf 3187075)) (node (node (lf 9731940489) (lf 128658162139236) (lf 9731940489) (lf 9731940489)) (node (lf 106115624304816) (lf 114359276273686) (lf 106115624304816) (lf 106115624304816)) (lf 16712016101) (lf 1035937874518523976)) (node (node (lf 85772310036618) (lf 2007096) (lf 85772310036618) (lf 85772310036618)) (node (lf 58829979623499) (lf 7674728331454972461094) (lf 58829979623499) (lf 58829979623499)) (lf 2007221) (lf 136353669611544)) (node (node (lf 15637733541) (lf 81372987424776) (lf 15637733541) (lf 15637733541)) (lf 1008921229322191048) (lf 3195179) (lf 112162266251316))) (node (node (node (lf 13490004101) (lf 119860189937736) (lf 13490004101) (lf 13490004101)) (node (lf 99517816152213) (lf 7453340366678639755276) (lf 99517816152213) (lf 99517816152213)) (lf 123709958095056) (lf 16644136984)) (node (node (lf 12013723795) (lf 1130485979237498892) (lf 12013723795) (lf 12013723795)) (node (lf 55530505183301) (lf 8191291199919214952470) (lf 55530505183301) (lf 55530505183301)) (lf 9224444022773874507946) (lf 16644833415)) (node (node (lf 990895282651824268) (lf 1130507971215212582) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8634058124478226456714) (lf 1071967769371164728) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2056381) (lf 981870486714007580)) (node (node (lf 10994520700901422022666) (lf 7674539163777948139528) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 14698569923) (lf 3408183) (lf 900825490804768822)))) (node (node (node (node (lf 1335429) (lf 8486529194683838267446) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 999873890375630856) (lf 97318390243469) (lf 97318390243469)) (lf 15101255893) (lf 3244363)) (node (node (lf 112711552966797) (lf 1026943874570682452) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161190) (lf 104463537258516) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 130307766132933) (lf 1035926879402246196)) (node (node (lf 954862087519248530) (lf 1130534358286712852) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8412670172896167501956) (lf 13153894456) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 909393) (lf 123156845395992)) (node (node (lf 1351717) (lf 1130525564072607792) (lf 1351717) (lf 1351717)) (lf 8707854109071898132620) (lf 3195149) (lf 136350985044012))) (node (node (node (lf 4630585349) (lf 13690830906) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 81373255860236) (lf 16040452267) (lf 16040452267)) (lf 52232909840411) (lf 3424613)) (node (node (lf 1695883) (lf 16644751446) (lf 1695883) (lf 1695883)) (node (lf 12685058205) (lf 1044916484390191124) (lf 12685058205) (lf 12685058205)) (lf 1108013067185963174) (lf 116557561364538)) (node (node (lf 1261038683667218452) (lf 1130500273828397082) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 57729796874249) (lf 765702100364902436) (lf 57729796874249) (lf 57729796874249)) (lf 2023635) (lf 954873077803057176)) (node (node (lf 8412526040113556504708) (lf 1130531063375659082) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040845519) (lf 3244315) (lf 7379517383576880857140))) (node (node (node (lf 7231862348606289805445) (lf 125359359524964) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282405043) (lf 111060070252556) (lf 12282405043) (lf 12282405043)) (lf 1826911) (lf 85771235328024)) (node (node (lf 14026940553) (lf 16644915306) (lf 14026940553) (lf 14026940553)) (node (lf 12953551024) (lf 7231871356900223533078) (lf 12953551024) (lf 12953551024)) (lf 1925227) (lf 13422911560)) (node (node (lf 1286173) (lf 16845979722) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 1044928579018096682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130791) (lf 1835032)) (node (node (lf 11879620745) (lf 8191020976244990836744) (lf 11879620745) (lf 11879620745)) (lf 1008921229187940496) (lf 3375405) (lf 1117010367412355124))) (node (node (node (lf 221195) (lf 125357748158536) (lf 221195) (lf 221195)) (node (lf 1098981675319459988) (lf 8560199054298754662412) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 7181492323) (lf 819740903416971292)) (node (node (lf 7748434236364146507923) (lf 1130496974353940492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907571876035) (lf 93468823470106) (lf 125907571876035) (lf 125907571876035)) (lf 15906676941) (lf 15301927012)) (node (node (lf 4228112407) (lf 1130525563401519142) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921925) (lf 1071984262045827128) (lf 44535388921925) (lf 44535388921925)) (lf 1810621) (lf 1008918477186629660)) (node (node (lf 783720904639398026) (lf 107761266884616) (lf 783720904639398026) (lf 783720904639398026)) (lf 186922681647124) (lf 3359035) (lf 1117002670965063734)))) (node (node (node (node (lf 1597575) (lf 128655075131446) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 7674701293364533772296) (lf 130303739076749) (lf 130303739076749)) (lf 16711950551) (lf 3375445)) (node (node (lf 7527046286980976582794) (lf 128657088397396) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653868811560468630) (lf 738671706507608084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9003056068993060733092) (lf 900819990092513334)) (node (node (lf 10256632915856673923090) (lf 1130496975025029142) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1468220762757857346) (lf 15570108472) (lf 1468220762757857346) (lf 1468220762757857346)) (lf 860209) (lf 98959939239960)) (node (node (lf 12148056227) (lf 138004682096696) (lf 12148056227) (lf 12148056227)) (lf 5436465227) (lf 3211535) (lf 7896125292435443646508))) (node (node (node (lf 2483200005) (lf 136353669611578) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651750) (lf 6493929530858903093260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9224362949183415074970) (lf 3359083)) (node (node (lf 927837190414745734) (lf 16644784218) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1432179320012849182) (lf 7674755343157132083220) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 7047274597) (lf 126452897726522)) (node (node (lf 50031738724379) (lf 1130514567479771162) (lf 50031738724379) (lf 50031738724379)) (node (lf 13490495625) (lf 1071946878650089508) (lf 13490495625) (lf 13490495625)) (lf 2056371) (lf 1053952271081603096)) (node (node (lf 1324114369164140578) (lf 1130534362313244752) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 12396576851988690042896) (lf 3178789) (lf 8486322028001467220020))) (node (node (node (lf 1122313) (lf 136355146891370) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 747674507715854348) (lf 12282388627) (lf 12282388627)) (lf 123710025195727) (lf 9328607256)) (node (node (lf 1543675923) (lf 1130493675550572552) (lf 1543675923) (lf 1543675923)) (node (lf 614467) (lf 882787994900561942) (lf 614467) (lf 614467)) (lf 131407546245347) (lf 123159664713814)) (node (node (lf 103914386186389) (lf 16846274670) (lf 103914386186389) (lf 103914386186389)) (node (lf 129207314784459) (lf 7674728336952530599984) (lf 129207314784459) (lf 129207314784459)) (lf 16577781943) (lf 7527046286976412385308)) (node (node (lf 96768164659336) (lf 675614714654539784) (lf 96768164659336) (lf 96768164659336)) (lf 6107619411) (lf 3211569) (lf 126455917625396))) (node (node (node (lf 1269899) (lf 1117021363870974024) (lf 1269899) (lf 1269899)) (node (lf 31339772698647) (lf 6124994653782087483412) (lf 31339772698647) (lf 31339772698647)) (lf 15369789603) (lf 963856091493089308)) (node (node (lf 46732801155093) (lf 1130517865075179532) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747322053) (lf 111061009776666) (lf 117111747322053) (lf 117111747322053)) (lf 7449960551) (lf 15435874315)) (node (node (lf 2617548835) (lf 138000118251562) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 8560199085085080240196) (lf 114912724082885) (lf 114912724082885)) (lf 3195139) (lf 1117010365801742364)) (node (node (lf 1417261) (lf 7231862342004387381256) (lf 1417261) (lf 1417261)) (lf 14295916693) (lf 3244351) (lf 1117004869988352054))))))
set_option maxRecDepth 524288 in
private def p21651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2a2dbc0e302e201e41548283028a321c60c85b68bab18bc2ea4c9b81ca3262647c185191d326602d8413025116ee0b980770b75325e1158968842301f42b3821103f1180e118850a8b770aec0a286030c5e16ea619cc33015532562cf80aa992725f4154898e992302043294c8f8ace020410781fa991b030c04480651917163c2cc4c8781c6047a642c07903dd31fe5e080e702dd314611581fc8ca7159c62845f98ca617e22e9c6450ba531be5e080e717a631fc48d459b8baa18bc2cd4c3d80fa034410b8c3c98a3062c11981fc97a318bc2c24bc586622eb60558bd100c9266e00a804302de054a4b1c5a50155233e49d8bd312451886329862090c3094c134481f84a60ab20a8c151103e15bc1678c508b9b17345d68242903f207c0a8c1510ace314412487b282a305445cd45f78c96171c5ea45f183ea174432585c70baf3094140c4a50a0905462b7852d0a7e14cc2b38c850bee19542eb8281190224bc5e98bed18d60a6c13981c70be201fc2b4815118de31ac2b7856d0a5a14ec2b581cb03a605bc24e80850ace1f8446781990419217e20c8118903f32045e245f18a0e30d2142c25304cd0a061408861103e24ea140c861190a17ec32685f104f209546468bd317da248c42f899b0502321c142485f84f22fb45e9892304fe266a3e4c07f0ace322a142c27917da14b4299856712de0a143e48963039e159442f47c9978214fc2b7852d032e09c413c8bed0ace039c48882650f91321e13c8bed190d323613c886117da24ea645c1fb1913009c5e04c85990a218615c856710c2321e2b782d0903f2f4c29f85330ace0a6440f4c858ade14b429f8567055a094c3f0827318d624ba0aec07f0ad20572641c07f0ad200c401988fb12220576073815d02a5320611e822f186931be5e9853f0a66159c1208c35047a0b2c637829a98ff04bc4834c7d8ace08f463dc3b10a1531e649a84d9127d23ae47588da98ef0edc2854c758ace142a639c3b1017d31c6252850698df071c2834c6d819e30c2635c0e7178131a6483892f02b223ca633c5670a0d31561298c54989f313c48d4bf381562fcc2e74c658c9e1732631c081046a159c0fc85dd83fe1772630c0ab182a2f5262fc64b0b8d238e48f890b11c63176097811e8b1f192c2c74c5b89b225ca091c0ab182e048a62cc5690812102c234897698af03340554c5584ce063c1564c538caa17da458c4ad081622c2628c56710c1313e0b8892e989b00cc0314c4b8a7e14cc14d82ca989312b44b94c4792ea184447a4c4584f22f52621c4ad126531062568968987f13fc45e4c3d809a026261dc079030630940f885c5187319442e74c15982a171a61bc51b128130d64af8519129930ce2ce864f0b2930c603e8043013130be02d8073185715bc2b68c0f808601140b64be1985625322bec0310b0e019c0dd858d001a15f430483208c230eb45f045898c2202ac2c485a68b0f170c2e5857d0b0e16343078c0e8b07160c616c5a1015530ae28d8986985302ac2ce85a10afa160c2c6860d181f303c0334215842a07e2613c5cb0c5e183a612c18303752f8603e85690ace2f82611c2df08160c92610c02703f92f4e03f8bd2983f018c60ec001023d177e26c899c8b2f022412185970ca2177a60dc083075a02fa60cc64b0b55305e2d58c158c961682609cc11128605e448c4c1182e205d44954c0f800a0c82606c4d9124d302e03b80791269302611c8bc4980f099409882a3023e17cc2d4c64f0b512f465e8858c980b09e45d74c03845e09241634c01873a02fa5ffc171023d2ebe1218baf03712ff632785c2978b15bc5e24bfb8ca216d25ccc229030a07f21c2c3750ad20e141c189af137e0e8416d832917ee27041d9846908122e625fcc64f0c112fde1d0817517eb02ac2ce857d0c360efa5f9c6510b3d2fc62b48bef80fe05425f6c56f058a2fae165822f05ad2f3629f853300b6017414d8bcc97d315f42c680628b5b16b432285c897cf047c0318be58b52193c2c64be38ace2f660408bd897c30e0c1b74bdf84ca00fc0cd4bdd8b0e172a5edc5cb0156161c2d24bd38ad22f4a5ecc23503f12f5e03f8bd297ab060c0dc4bd381da05522eec243015617745e8c64f0b392f3e0ec82d6979b02e41654bcb81620b2a5e4c5330a5a133c2b24bc7880604625e2c2d7058d2f0e0d78bb2978315a4311c07f02a9063e31185f6831b06340c785468bcb194c2f24bbf8a9e095c139462b830e00b22f6c6550bd9188e32a85e2850f047414345b38c9a188a2c5c58b0b65187e30f86550c552ef62f4858b0c4e0fda5c8c0270052122a297c53b0a5e2e425ddc2b50af12ee611a81f687af13cc223835f07210f3e1e780b307ad2ede1ed83f4976b0054014830e8427061410981f69767153c158827097630394089488f911a12fc4474baf8b862eb632785dc97570acc2bc4189816e02ec0164187830e06242a34ba9868a01ca5d3c3b7017d0fce07583f2974b11341cb4ba380b22e8619f8072973f039408a4b9d889a0e6a5cdc56710952e6618f83bf0c12193c30d4b9784621432475c8e7086e23aa5cac08305c22e5219dc05901ae0cec0394b9586fe0eb41b54b93836a06940164b91856a2e3e22a8578971b062c0fb46358ca618d21e6c44d0af10f161e283cd017d2e2e1f283e700592e260c582330391) (ReplayFast.packedGroup 6 0x23dc06180cb19b523de4bd83a90156168c3228601057d0e161d680d919f20dca15fc2bf04f6267a047ccf301060ea40ba80770ad2159c1c280bd06e60b840478c91045a260c4be8037065a0324667408f99e6020c2b48567070a02f41b9802b11ee08ac0fd808f1a0303240658ce39a0a18444ca408f83fe050429985670ad233cc29d84bb01060dcc170836f075205d403b80ab0b3a193c2c68cbf19c6184442580770156167432785950ace020c2b4836f06ea04fc047851911f1338e2b6856b0ace0e6c04b8d0f0ace342a65fccbd135d23de67980830ad2159c1c280bd06de0dd40a0898d19c6340406188f6870b33cc0a083a902ea01dc2b48d09070a32440558d11172a32fc4c14d119922261c28b898c9a13020c2b380c10192030c06588f703fa007405f83ad132a084447f4385828214cc2b3856919e614ec25d8083075205d403b80ab0b3a193c2ca83851a0207e40fe802b06e60dc41d68d091a1f04fc425c84b09fe2122686c031011934261ba81ff0156167432785950a6614ec25d8567011e342404b8d0b8f0e13fc3c24d0991fe23d41988d07895a30a2680c141075201dc0ba80ab0b3a193c2ca85330ace15a4679853b0976020c4b484ad109204fc28b898711ee0eb40188ccb01150e1604180770ad2159c4c681f903fa07fc015818506e2259c1ba8385006a02344814cfd881204b267ac84917ef074c25849b78ace212c29d853303a613fc2588848906f26e429d853309763124424411f81c604cc08f45f183a626da0a0c0770ad2159c5fb88370282020c1da8ceb06e6262417089ad006e0cb42f889bb0c2224040618cf5046208ec4cb89770406060c0f7806719f7163c2e845f180ee032c1d08c75047a269c0b98cce828320dc5fb80770ace26cc0a083b119f608c411d823d046e265c4bb89a7131203240c1817319fa0d442f84cfd8762159c67e4cfb99f6050265bc0c9074a32da0a0c837136601dc2b389bb01960e7c0a080bd047608f411b8977134e26240c1817319f905062b381410a1533fe1cf82df19cb0cc41904141906e26cc4dd839f0196159c05b82df066233fc4d382cb04f205044c48ce518220a3c4bb8cf197aa31c42c34ce5866220dc4d982df073e159c67289b3073e032c03b858882830b2c13c82c71376032c03b85670ca607f44bb817d030a259401a80670b1a193c2bd800f028233c267fc33105be0e7c06580770ace05cc05585a10c961834672cc71064133362b381fd030a33344b2483780ee15a42b38175086e20dc05a80bd046208ec11e823719ca33fc4c089a3131e0dbc1bf837301920b646834cff99ca0eec41b8237047608c405e80b5086e05d45fb80770ad2159c67f836f0c220dfc1b982d91a0234142b38d078a0a12942c1c3a90b06340a682c0c9018623e2681c60d0b8e0c841968c2512e134060ba807711ee260c06180310752340a67fc237047602f44c289730306159c28284a50376171c32585ff0579339641b823b046202f405a843702ea01dc2b4856719ca33fc1b7837306ea0b841408d009a070cb46674d0182ea01dc6718995135603241d4832d185133fe2b389b112e6032c1d1818319fb0a045ed4cad81c632d241bc56718f633d46728cfd086e05d45fb80770ace33544d880e301960e8c055859d0b3e193c328858d0b6a173c0a2850b1362032c05b80b3066232b441b81ee99fb159c63d8bf719ca33d42b3850b00ee10dc4d880cb02ea0e8c05585a10c9618342cf86510b9e16d42ce864f0b1a016c05b80b3066232b40f78837028a03740058cf7863e33a62048128906f055c2b6856b03fe20dc04c809f009e0e4241bc56d0ad60e5c47e8087106d2fde4ad813f028601dc6748bf7077633dc118823d046e32bc4c083a9131e030c01882031866022267dc3b118e933e600f80be97ef33a403b856d0ad215ac2b38cf301060ed41b7837306ea0b841cd808519ee08f45fb8cae99ef33cc67ac3b518e933ce21b895699e326ec03b839f19e231844c44cf193760e7c03b8567010207e46318249132d33be1da850a99db08f42854ceb8102159c11b81fd005615a41da837299d30aa4672cce51296339e1d88567046e142a672c4370ada15a42b5856712ae020c1da836f06e60dd401582e10736021467188f7046e07f2671c07717ef032c1988bf6999b02ac01a8ccc99c32704205892c99bf102c4524cdd920218444dd4cdb920618444df4caf934e269447d8437195d23de4c488f7130e10dc308898499b30aa40a54cd7855232ee2b38cba99ab24ac21b892699a7192c2c049a186e632fc17089a099a315a442282a9123e2624205845a999f02ac666c59d0c9e16340334ccb86ea0dba664c331025e0192663c375077d3316097812092bb0ccc0e9895c998700bc0334cc182a231e44a2435789b20d5a65fc59d0c9e163465ec037065a019a65dc4d9109532e6154800b001a052c1a981f49083102c4204cb7866630a265ac40b024532ce1d583a5137132c62ce80aa995f18444d14cad8006019a655c18317b72f6c0dd4ca98c5e172c0dd4ca78ad2215215dc2a90575329623589a4994700d40314c1f894a143a5f3c98d191e259a2d7c079129500262d7862f0b9606e4004800317cd16be2c985af183d305660a81bc9943252c647894697d32fa42ce4c9f931e0a0c4904c9d845e)) (q (ReplayFast.packedGroup 6 0x26340a08902857b07cc06580c30192023c1d789611362265447f814119ae261a10ac53b0a66159c15e897483e7322c04781f3076608542b383ab0742257c61480830ad2159c1d9837305c20b64014801f08ca11ac03b89751356060c01b832d00ce1634327857b0b86003c5ea80e304f2049c4944c8b8ad2023c0f983b308ca11a420480830ace0dcc17082d906de0dd40b98077015616742d0864f0c96186c3068c8a9973020c2b4856706e60b8400f836f0ad608b41c280bf01a22e72645c8f7063e0cb423589aa83e7023c64581f29957211c6594c8b8ad20e7423283a50742180a5f0c567185117c61168c7483e7085403b817301561684325860d0b3e19442e782a9011e15a40f98cd70be211a42328409135e0c7c191800d09fe07d24d7c3310c0711ac4d845f1842a07cc66b8603011e0ebc4d885f10a36264a2f8c33100ee05cc05585a10c9618342ce864f0b1a26bc67284a70be126be00280668c0707cc10a807702e6335c4b9823b989232aa0f9c08f0ace180c0f989b9076e30a20f9c21500ee05cc05585a10c9618342cf86510b9e16d40478569197207cc05e823b08d21194204831f066225c2301c603042a01dc0b980ab0b42192c2e3808f0ace26bc4dc8973076e175a4d7c21500ee05cc05585a10c9618342cf86510b9e16d42ce864f0c360aa40f582b9011e15a42b38cb9135e25844d68469047e102414083248c07023c2b38603045a07cc63b89b883e7085403b817301561684325860d0b3e19442e785b50b3a193c30d858d0552023c2b48567197226b419888f7063e0dd41a783790812330c36081f308d207fc05983b7013a240a301c08f0ace2f844dc83b70c052f8610a807702e602ac2d0864b0c1a167c32885cf0b6a1674327861b0552023c2b48cb9135e25844d68465046225c24d7c569066223dc18f834f081207d42348183076e25ea4d6c5690ace2584234846508120c94252850f12e311ac4df4961875e0edc4df48f786620efa10ac173011e01dc2b48567042a020c1d9836f06e60dd401582e111ee252c67581fb03fe0eac1d089af19b632fc01b8c8b011923de2b483b308d21024041856706e60b8416c88f70ca633ac055859d0b42193c325858d0c1a32fc18f8325065a12b44b848f78ad20ecc041856706e60b642c488f6842b023c4d68cb3042a05cc047807701561684325860d12c232444c5c98519220b7c47b83af13162f8247bc56908d21194204831f066223da4c5cc91075e261c67f84a703a6262a4b0c215011e331c040807702e602ac2d0864b0b8e18342b3896112e631240dd81bd02fa003413c828303fa0c9449380b919f9258603b80ab0b42192c306856905be332c4b080bd08d21194204831f06622f1e235897492c302042cf86510afe167432785bf0b1a01dc2b381f903fa07fc00b802702fa06144b08035001e066c03380e104c60cb44848bc712e1332e16f808101561684325860d0ad2159c2568325081211a405e81fd02fa2f6a663c07702e602ac2d0864b0c1a26144b4856905be12b41928cff0812261c1d78468842b023c4d689b9196626340b98077015616742d0864f0c9616343068214997b102409142158ad20b7c10a8331137e0ebc4b3c46b08c9085604085690ace0c7c0338409006200d4234890312ce02f410a4caf8b42192c2e3898d0102194c4bd856717ce08ac0bf81fd0372007401382790506049c4964c298476142a4d6c9ad136f0e941d0898519ce26c24d6c17300ee02ac2d0864b0c1a15a41db8469081211942b3895705be0c9418f84a50662143c11b88f788d6261a425c3b7108f159c30146bf895a2f6a15fc6bf00ee05cc15482be8d7f030c0658cdc857f27042b385690756020c055859d0c9e165415f89970a3626ec30883ad1096240215fc2bf13820eac05585a10c9618342e389b713820eac29d853312ee12ec0c184ad037e1afc191827905061024096892a857f15a41968331135a2e544dd42bd897608462568846828308ac108408f92b60504679808f057e0af447b80c3019632bc11c8ccf181123de047814119e60afc15e895f01060ea40ba80770ad2159c055859d0c9e16546148c09131e146c4d288f7195d212e101884a9853050467982bf1852257a623c4ff0c030cc404185690ace1802614c22d0a2e333a15ec17500ee0aa4614822d1a020af2614c05d01060af406080c90186032c05f8cdb075a265461480cb0106017406080bf075a03244ca84a703a626f2614c53b0a6633d2300cce505b2331c1b842bd875202ac2d186450c020af247bc203075a212e6658d0c8b070cc461442bf811e33cc0a088f7057e160c06480c3019632bc1178ce28b070504679808f11ee257c04185690ace02f41b982e105b20ea40ba807701561674327858d0b0612b465e8970857f14cc29d84bb075205d403b82a9057e02ac06180cb19b621242568c46857f14cc29d84bb02ea159c42585a30c8a180415f897a91ef33cc47b80c90196338c667c38512b123de047814111ee257c2b3856919e6020c1d4817500ee02ac2d0864b0b8e342c6678b95075a0dcc16c8cf91a05342e28b895e9a13146c4b54cf9895a25221c2c0830ad2159c1c24ccf92ea26940c184ad059609e40df48f7828214cc2b38cf30a7612ec047817500ee0aa442588f693070b84068839a91ef) (q (ReplayFast.packedGroup 6 0x16ac48d8c87026625420f9c583037a08b4165828f057220a4045807703e6257c22b895b0766262c055859f0ca218544ab835785be0d5a4c5c2bd0379115e04585330a7a115c20a898b0816246a4c5c569114907ce2c181bd045a0ae441481f292e3102c0904583837a08b42c188fb82e620a2374cc9113120ecc301c5a10c961834648898b195d160e30181bd00ee1ba44af8583094e074c4d446e9811615a465283bb1a2206f2301c3b703e6116e0b98175134d07ce03b80ab076a06f411681f2811f1684325860d011e33920dec1bd073a211c1d5895e837b06f422d86031292182c37446e78a16257a0dec1bd0dce182c1d789588dd301dc05585a10c96171c0dfc22f059609e40dc8bd502fe32820dec45b037e257c11782cb04f20cc44a484ad0b0e06f2373c1bf12be252422d822f059609e403b84ad0dcd06fe22d822f059609e403b83b70762182c0df897510861b9e60a80aa837f0edc0df860b82ea256a0dfc94908b601dc11782cb04f202ac2d0864b0c1a171c3058ce5001a06fa305c22f1085116e22d808b0c16211c4af88fb12dd182e305845b134a25bc04585690a7614cc1d88cd088b7182c22d839d0dce211c2b4839d08ca0eac4b846e78dce0ea41d589c08dcf0e74423445b88b6182c373817300ee211c05585a10c9618345e3856912e21192373c08b0ad214ec29983af076e2584667897488b7182c045856908b630fc4ba80d9108a1b9c37480bf0552325a61fc17300ee116c42380ab011615a429d85330976333467a445b8c1630fc0b980770156168c322862d011615a429d8533097633e44bb897512f6116c45d831d094e21bc1a1897899f3022c2b48ccd02e601dc0558cf5811615a46578ca58552211261fc0bd017605cc30580770a7e14cc1da83b1136226ec16f80ab0b42192c306884318460c9449484091949210e2b38c708c170e84421896f187e022c305884712be23ee2b4853b0a66333a305c08b00ee0edc1d9895f134612b416f8cff11f6182c679c6510c29210e1d08c3f108615a42348409108e01dc0b980ab0b42192c30688f6998f020c1b748f78662331a421c173187e022c03b83b7076602ac2ce859f0c9e194430d8615108625cc4bd82df19e623da421c3310a660edc29d84bb017601dc0b980ab0b42192c306859f0ca216d4045856919ea0aa40a5884301ba002c07184ad063e33a44964cf580ee05cc0558d07195d00060a5800100cd32fe055859d0c9e1634033800317b523ee1ab835513020de40a088fa987f022c2b4853b0a6632fc42384bb187e25bc666895e987f32fc1d0807702e630fc0554cf386ae0de447ac969028223d261fc3a1108e1684325860d011615a42b3895f19e6020c1b982d9187e3392679c3a1011e33e46724cc7863e0c8c16c82df19c631244dc4cbf811615a429d8533197e269c4b78175198e33464af8ccf8976333625688ba998f02f41d080770ace0ed44d1858918e233fa661c8fb0282260265fc331074201dc0b98cc30156331c2048cbf00ee05cc05585a30c8a18b405e80b70116159c6688ce1199a07f4205817d0d7e2472663c5a10c9618342cf86510b6a05cc19883a1011601dc18f83230016052c1548cf9195d330e0b983a1191701dc64580aa997f02ec29f8533194b0a5c0964c8b876a02f41d081f38ace1684325860d011e31c4672408f85be255a045c08f03e6022c06080c90186032c4a9894d11e608bc03e8959075e336a4aec56912cd180e2b484690a7e14cc11782cb08260a6a2cac0ab182e04820a1c56719d9022e0458c350286023c2b48cc308ca07cc2b38ced1949050e0458cc303e6050c5f0895f18120da628d898e82870cc41d0808b0ad2023c6618469081207cc03b821112be16540a180ab19160da22cac5330a7612ec65f421186620e8463a823d046e26044b7818304220c7c16c82df19c6268a108c5670c1e18bc2e582810375022e2b4808f1986119423481f300ee022c65c822d042217c465988290156165430148298276313c4a98609851e0b2a2cac2df08121684325860d12ba0c7a108c08b0ad2023c66184651972255c661808f0ad211a4204846506620e8403b856705be0c7c304860d0c9e192c30d85a1077e0d3c0558143083a20a2045c1f3198e022c4ab8953027b08bc667408b9986211c4af83ab00ee331c0478bc70c1a192c2d080ab027a050c304864f0b2a04ec2b7856d0ace0d3410889ab010a00c4045834f02d61dc25e3c3ab0ad211a42048465178e0b6416f8ce3189226bc1914ce38ad2159c66ec08306e5336e5e680be978f0eac2b484690812119419284ad178d331e661884712be33e4661808f0ad211a4204884712be0cc466d8369075614cc29d84bb00ee331c4244369875615a42b3859d0b42193c325861b0c1a0efc18f832306ea0b641b48c4899b70cc4661884712be0eac2b4808f08d2102403b82df063e1824306864f0c96186c2d083bf069e2e6c663c1430155330e04783af19862562645c5a10c9618346458cfe9987023c1db8d0a997f2124645c4ad1a110af6648894a83e707cc06180cb11e601f4064894d13560aa406082bd1852084430889589853017411680be857b023c1d982bc842314ec2998567108e12ec4ab895f129213641084215936226fc26c82149357252c0a088f291ff23fc0a089868af7) (ReplayFast.packedGroup 6 0x16ac00584ad125a245c30bc28318b90ee6299853b0976032c1ce800512e615f4493428197a614fc299829f017a159c05b856902aa009c0fe802907760e74000811f07720dc41ba82808c2b14cc29d84bb138225dc49584ad0af90a0619880cb0502180403c8bf48c0331044c642818a6614ec25d80cb0b4601e414045a392d2247c2bec28310390da6065839d000205444a283691922302c63c83b3023e02ac2ce85a10c9e192c30d860d188d0da600089450662032c1ce8151126612b41b48c7907660d5a1b4c001028215f447843578002251449984ad0a6614ec25d80cb07760e7408f83b90dfe0a06055859d0b42193c325861b0c1a18020dec0010ade15b42b48231037e11640de893b134a01fc5f881550036039c1b48001119e24ec2b4807f02aa039c488812f19060e741da83b71346269c16f8280837b159c118850b037a06fc00085690a6614f41db83571282168c5e9861512510d5e00083b7076a06f42b485330a7a0d5c49f89b317a6249c30ac41519bd180e2058cc48be314fc299829903910d5e00083b7023e0e740df84590462022a0dec1bf08b208c4000856f0ada15a40de893b134a01fc5f881550036039c1b48001119e24ec2b4807f02aa039c488812f190605441ce83b5076e268c1ab89a68b4b01fc5f881550036039c1b4c369017d06f62b38231037e11640de850a88b3032c4ac41bd80020edc08f83b5073a02dc0de8079037e08c42b480ab0b42192c2d584591282168c5e981551252037407385898816331448a4459800215a4045893f13662f4c0aa892701ba039c2058cc5122506f60df81bc86d303440b7435786a60a06198840b00ca084618f81f397f216320dfc3b1108d050e00085690ace24ec4c0807f028506f642381bf0462000405b83b5076e05ec08f81bc837f030c06588fe837b01ec1ce8231000202ac2d0864b0c1a022c4a085a310862f4c611892882f700042b48567127e26140a1cc2102a9047e0bb817b12562f4c4a1408b8ace31c4002c07b0b1233fa000c001018203240658005011634144ca807d186a08f41d88cda8117001400080cb0186029c05280c1011601dc117813d059625644ab88f304f201f40a08bcd12a202fc4a583b112be0d5c30b864b0b56171c0df8949051e047c48d400592a6022c15f80010192253400080c3135500060de8c35042200041ce8142800306f461a8567042208f400082cb000a31ec13c807712ea0a3c5f089290b46038c0b88cb4800b0014108823d059609e400080770ace2f542e5862f0b4a02ac0ba85a30a1500160028001042208f463e82cb04f2159c4c380810ca62f8c0fe81f312e908460de808b029715bc2b482cf10a9002e62d897a800b06f461a8005000206f463e8994800b06f4005808b000a3244301400b837a263c0b980770156167c32885b5037a263c0b98001132a022c03b8ce712fa324c005814b028e0cb406e80e102ae26444868053011f100c08a4001874206f404585690a7614cc000808f1812257c25d851b199a25aa047c001011e324404581bd0c29023e0de800108b2022c03b808f015605cc1b4895e811f0cc42b4859d0b42193c325858d0c1a171c47b840908d2001428d8ce100b610244bd8ce100ce000c0dc827902590016299853b097615a44b58ccd1331000622c856719da11645f08569000205cc22d846908120842000c459066201dc2b3808f015616742cf85a10c9e1944325858d0b6a18342e38001055225bc65f8bd500ce01ac2528279000a143c18f80b9081204740968922801701dc0de80ab0b42192c306859f0ca216d40f5808b0ad2324c35d814b01ba002c071831f19d22482047c459066201dc2b380ab050233ac11b8c1f011d0a0603b856712d20a0465f4459811606f422c8c910be2302430ac6030a36257a000c08b00ee0002301c569192621122f8c459017a0edc645845b0c1230422c1c9970816248222cc1bd186a02f419881bd0ace0edc645817508b625dc4cb82cb04f21164678898888b302f405b856703fa07e40f9c17d03fe2eba0dec1bd03e6115e1d0839d045a0e941d48457070a32aa22bc569137626c465c846483e706f411688fb03e50afe2b48ca483e706f411680770ad20afc165827903e631d44af85f101c611644ad8cbd08d107ce15f81bd045a0b2c147827903e63244045807708ae257c2f8845912b60ebc1d989870b0626c22f8c2bf037a08b4165828f03e6324404580771252247c1c289270b0702ac1ab8cf30b3d116603b8cac88af01dc1d885a3195a24a215fc1f3037a08b4648808b00ee15a42f88c750156167c2d086510c961854306845908ae160c15f84651972180c4d782df06ae26b22f8c1f300ee115c05585f1134a0ebc4d345f18b3e194430a81f30b4606f4648808b00ee1ba415f83af076625841ab89b08b470edc1d889ba88b326044d2895f070a0d5c4d1445780ee02ac2d186450c5a022c22c41f3837a08b447d81f3037a08b4165828f04f2115a2c1c5a10c9618342cf86510c2a16d40de8c91011601dc2b482bf08d211942048cb9063e180c0058cd8857f022c03b89c113120afc1ab89b283e707cc0de8c91011601dc2b485670b0602ac2cf86510c2a17c44c0895f06ae268c04189a08be306f4648808b0ad22114154894a8b0707cc2f881bc88af01dc05585a10c96)))) (q (q (ReplayFast.packedGroup 6 0x16bc055431f8b42192c2d5851b125216244dd42d9931a24b448b89bf00f200cc0978bc48477055c0008151132e24842c1890d12fa26544208033025e01e419881ed191a1eac04b88f882f700042b489371232302c4a280c9075602ac2d0864b0c1a05ec67182d905c224f4196831f0812102c2348942837b00045e989371816251406483ab01561684325860d02f6338c01482d905c224f41968cf682f700044a28937075a30da090c3b517c1001e2b4805f0002001c005c11f076611a4209836e800f001402f808b0ace15a4041853f0a6614f40038bd302aa0a7c014837300160eb41d9892912ea26ec20a828308162032003c08b0002251449b893318860eac064812119c60b8449e832d197e161c00381ba824300041d683b306ae2502045c56700020ed46758ce300520b845e0893d126e24cc49a8037065a0324033858d0c9e170c2eb405f80be0014000815102f632442f88bd30502186c2f8856900fe05540738bd3196606f40458985124e244c03c8033025e02ac2ce864f0b1a019419889af0d761192045c56900fe055406e8bd30002054403d823b0156168432585ab011611a42048c6f0241022e03d80ab0b3a193c2c6800102a22f4c2b4807f02aa039c1d7808b06d313644af41bd8be215a403f815501ce03745e98cb3000205440de807b0156168432585ab04760da426c8ce1198a245a1b4c90b0c06262211dc3b9125906f64c28927122626cc03c812f081616520bdc14317a60dbc002805f028615a403f815501ce03740138bd3050232cc1d281bd08d2119420e846b18de1d0c19889af137e25d403d8ccb02f506f602f8005028601fc5e982810ad2055401380dd01ce0e9465984af0156168432585ab06d2017c002814317a612bc2b4807f02aa037429f8533053e0a0465981bd047617743e444af8a7a14cc20a853b097601ec4dc89271366312420586e28477264c64f89210b0601ec09141bd828601fc5e982810ad2055401380dd01ce0e9465981bd0b46257c03c823a874b159c05e81fd0c2d017e02f8be100be050c5e9836f000a0a042b4807f02aa039c63a8237037a25cc4938913050604bc004436f82ee246a140c0c9129906f616f83a500f615a403f815501ce03745e980ab0b3a167c2d0864f0ca2192c2c6857f0b56171c0de828106d324744848c5919890a062b4807f02aa039c06e8bd30306003c019890505062f520dec56900fe05540738bd3121606f448f4143800224ba02fc005017a159c05b85690286055401381fd01ce2f4c00083b7023e0ec402f8c67094a12bc1b489bd130e26c44ca8079196d022e22c890b123e261c0198cc880bf02f42b380b70ad2050c0aa802703fa039c06e8bd300020edc08f83b108b20e7402f807901561674327858d0502022c49381bd12250a0622c8929122a06f60978c4c81170e7400083b7023e0ec422c80bd0115050e00083b7023e0ec422c839d017a24fc0458940800b00040a885690ace06f4002893b119e257c03f8155190600a40738911025e050c03c84d913460dcc1ce83ad076611644d289a7066205e45d64143800a050c1158980800b06f42b685690ad6159c1408005192208b42d286bf0be20eec041836f06e6260c614417b8002054426c894a800b06f414080010ad2159c0028469081205ec0418373005600a416c8bc1128a24cc62183ab064a183c31785cb18a20004612893482f70a042b4800508d2102423281bd000205440bd85a5045611ac20e8c6f12be1d0c19889af09b2261a0bdccb300022514499893f0be212b416f8c8f064a24c4307817f1951001629981bd0a7612ec14080010ad2159c08f800501060dcc01482d905c22f0449e894518860cb41d583210dfe183432585a10156030c22c861111e1001629981bd0a7612ec140800102a214fc29e800502f62f4c2d2829f082a08ac2d1895f09b231244d98653124d05ee299853b097600044a08945126617c406c84ad010208ac37e80be800b06f46598001023e0a040a885690a7e14cc065800500fe2f4c0aa85a5053e0374073822b0b46185403c80ab0b42192c30685ab11ee05ec2058c0c800b032c6598001128a24cc49f84ad000916962b7856d0ad216922f8c00119810a06140862d017a02ec0de8c910d7e2f4c2b480b702aa009c2f8853b0a662fda35fc00102a225044a2838518f118b6140862d0d7702f405b800102a215a42b383af12c20ecc4a089b102aa136401381fd130d18b629981bd0a7612ec14080bd000214f43168385137e25044ba89bb095a2f4c49484150ca7102c459462d8002047c0de80bd016e05442b4853f0a66159c3168bd302aa0a7c01381fd0b46257c300c4d912ad168e299853b097618042d1462d873a02f405b800102a2159c4a28933127e31e403d814103fa23c40be80c30d7d185e1ce800102a2017c03c80ab0b42192c2d5817b09b225cc4938617122505ee49689170c2e25ea02fc39d017a02dc02f817b12d2247c03d82830156305c47143698662032c1ce80bd016e00140bd8927122601e4019812f17590a0629981bd06d22f4c00580bb0ad202dc0aa80270a7602f45fb85f0801702f42b380b70ad2055401381fd01ce03745e9800102a214fc299829f05020ecc005861b82ee24b449383b989b2247a005c0cb073a00040a883b90c0201e405585a10c96) (ReplayFast.packedGroup 6 0x324402e894b055207540e6856f0a5a15ac11185330aca051c29d84b10246033c03e856d0ad602745d08390824714ec296856b093a15b41cb8cbb0245051e2b685690ad6159c02280431856012463483990ede1dc41a7876a81170014032856f05a62f841db808b194d050e4ac80c711e504865f981f480cb001400ec1d101190016002892e800f012419d400592a6255c0038005000215a400e894d0296019446e895f0086033c0f583af0a362562032c17300ee15a403280bd08d210244a4895f075623cc06280ab0b42192c16f84ad0c1a0c92032c0810ade15ac2b38b9903f10076003800502e601dc11f801d0296023402c806500fa033c05f83af12960aa410a81470b3e19442e78143030604820a1c36903e901964a4800703dd00764be8cd7133100164ab8007000a15ac2b78567010208dc0fc81fd030a08a40be801d011a033c05f83b1129201dc0b981430b42192c2e3856718e206ea002c0070ade14fc2998065130a0aa414b82cf000a1f920f5c46508d201640f5406580ca0ec42b48967029507be0b980770ade15ac2b3822712960aa40c1894d050223cc10180c50f2a07bc1a88bf28297001c045814a850315a43c9820311e501960328948828f0e7c62b4065800e023402c856900ca033c0218147076e119423481eb883a01ca0a3c0cf02e601dc4a582a90306050c2cf86510b6a173c0f781ff186205040ab8147028a038c66a414392b20e7c05580cd1299050602180cf00fa15b42b58c31013a30bc09ec33f072101962b780070ada15a429f85330ad60e5c0b5813d076e11a4209829f00c904f62b7856b044e15a44a582a912b610dc3b788310f26021c4794123937e240c4e18379111d01962b6856b072e252c15480651236047e1418948811b000446e40658ad2159c3f587e9069e1f9a003c007023e2514499893b0a7e14ec29984bb095a019414f857d1231001e4a9811f000e159c040822b03fa007429f853b0a6612ec032829f024606f409e856b0ada05041cb80810456159c0fc81ff03fa14cc29d84bb02fa07ac04681430502247413e896c850315ac2b68397050624a44778379095a22420a1c1eb028612b447a828112e9050e2b485670286203a140c3791001050e40d834f0ff9023603b892d137e15ec5f380e30119048e29f853300ca0a7c08f853b0976048c09ec973124e26e4624857c8247001c2b38081045607f400e8c8f028207e40ff811f00ee05cc091853303ba019429f829f028604f415f41438a6614ec25d8569028625ec4bb8979086e129c40741438a7a14cc20a85690286203c40384ad19c1050e21b89c1095a2072091ccb30002239c0a18123037b03641d780be80cb001c2b38081045601940fe41238a6614ec25d80010ad2238447688eb1999047e0038567010208ac0fe81410ada14fc299856b0a7a06fc1cb8123076e047c4a1893b127e24cc4a088f100ca0de414f8919082a0a0c20587fa823f001c09183b70ad615b40a081bf072e159c040822b03fa07ac2b485330a7a047c4d189a51986269c0328379086e248c20a840b110d048e2b3822b0a15047e03b811f037e159c0038081045607f40a081eb109626dc03281bd12e6249c4d888fd13660a0c071840b018e048a0dec84b00ee05040df8567010208ac0fe817d03f207fc64781bd01c60a0421b82bf8492329a140c9bb12ca2404046c2df00760de4063808d001e334c2cc41bd8ad615b41cb856919aa24a4477837911150196013801d0a7e14cc0324143800223a446f88d900760de40638c330119047e0a1893b1096047a0a1c84b08b504f621b8cd5050625da090ccd712f5022e21b895a800f001c0458cc0814b091c05f408b9296001c04589a3055220da045c0071296254c66b895e80cb0a5c093400b8bee17fa003c92f108e252c1db895312ae256c21b82be800b25cc13d899c80030014032800b04720b2c1478001000e313c05283b30b49001e0908001801600146048007000a002c11c8c910b4a000405283b712bd001e002800b04720b2c1478c9100ca304c00385f08017002c0458121986a00142b3823d19dd022e045800b024230d2000c00102a218044a54121800a2f4c11e8c4a814b2f4c032891b02f2256a045c00b00ca029400280010ace24cc49b808b01022f8c11a81fd03fe0b2c0be8c048117000449f80050ace17c449a823d059609e45ea85cb0a16141c31783b1094a183c67f894080cb00140458c09024204f404581bd0242001409e808b04720e14165828f04f232440008c0b127224644a0845702660cc4055859d0b42193c325858d0b563074032413d800a032c09e828081170484005808b186904860008151024232440a1845912ae0a040df823b86d2252a0a1c005024208e4163856f02860b5c0dec00518d608e464885a518de252c1ce80790156241c0198be88243001429f85330242050c5e9828102f70a6c64e4121800a04846408bd318960012090c00b000224dc49f893302420e741d3839f128625744a04121800224fc03d80050156318c2d085f1126a192c11e85c700bf3114165400b800a000429f8533045e0b2c14d8bd3125d001e1db8be0800b254c00280010ad2017c003805d1922048400585670ad2020c299853d037a05ec5f88155050200a406e80e706e60dc41ce83ad0766105411d82d9063e)) (q (ReplayFast.packedGroup 6 0x2e9a2cac47b06a90c8e6138322863701ac18d8c24844b0394093811304f2098c1128bd481130814044459384a60aaa1c5c1610af1058e06981630716026a047c08f15fd16262a485788b0b009c0db4583847a14322c0c4130259051e021814685470d5423d8489036d06fe0ff809c811f2c3c0c18079037e032404782a28933018c0358031066229ca1d4c18317fa0b2616481b8811f06fc0648b0f011e060658c807902822a6c0998acd01ca049c64c8279165e2f540ba8bdd0751050609a8b18811f06fc0648b0f03022c2c0a08b1909ce2b342c080d3165a0394026812704f22f545ee859300c6126401b8093011e2c922c0cb1909ce2b340728181161603242bfc04d0306049c13c8bd50b8a2f7461c859303e2018c03581ff006e0274592838906622cb224cc06300d600dc1938337164a2cc424c8403062d148e2288578828306fc0c08b0b009a2c3c0c18141153605742c68bfd18ca06e40f8827903fe15fc0698523165915fe04c809d08aa05a415a82c48afb061c0db449d8b1e019a1a3c389157d06060648201030106fe587818300f20d1c52b8203018a06fa1a3cb0f13f2033c0218073064e15f405380cd165a001c1a38b2516620b6c254849d184915f6067804300e60d141728b0b03b62cc42908b2c8af701e40b8827f17aa2f741d08962827b11540b48575027915b62548b6c8acb009c094452d89520e845ed452b871a0272277cb6b09ce2bb2276c0bd05950a8e52b8203037d08962e483a7054508861128575044113ae58c84e715990ea61d4896281df009c0778273036d13a618084f70a5e0cea0f5c927124a07ac57644e784fe2f542d6838489630e2404e4181830200d40f88cfb00c501d6101807900ea000c0df422789ea089a044c03b030202242cd81f085cb01e41008181037d0b2613c82c8843f087c2bc42e385ca0b8c2a3421f809a087c1c7809c895f018c5f28384894700fc250c18104ca07c40cd84590ba1127e0948561052d0a760a485d118be06e214ac2950a720a7224ecc270641126e1a481e080eb01d42cb41f5808a051a0f8c07903e1022603a8088829301e40fa407780ee052222dc64d0c6d003e325800e88b3192c2e044578c9e32c2220c6070bd510fe30385da887b18c4313443b8c6216f221cc6470c85101e3238638874b19541d243b98caa18fa1d3c6450be90e7e328839e874b1924295400f8b02003a1cfc57f001d0e160718bfe86e702045dc42138102084a1b5c08306d5028603e80a0813b01f404e43718a96127213ac54f04e90db6041836c86df159c27441c980ba07220fec08103f907de04081f683f302040fc436981022e320fdc08103f50d5e2b4843a86ab159c27643538ad210f21a8c569087d0d3e2b48438825b016c096407380b201ca04dc07d0135026603e8098813f01f404f412b80b604aa094c05b02510cee2a5849a864b152c251431f8a96127a16cc54b09410b4e2a68406858f159c27542bf8ace13ba15ec56709cd09ce2a7827284ef153c13b42718a9e09c215dc5490ac9053e03f814e82a701fc0a9429f8ad2110200ec34d00390a0602e8b88847f0004473423b8002239210ac00111c107be00088de83d70e342bc41cd847a31ca0a0c141164506fe2e681f082fb121c016417b81ca049a0bbc4f30af1059e2f381658c8e17620aec0c91899055627b857882832c3c0a08b108297059c2bb8164828b09ec534407b81ba039403d814394ae056454d414195fe060c091c0790552048c0fa412780b6049a091c5d10c96171c5ea827b163101ee03c8173055201ec0a240ab895230ea04bc1730506321a046c5f70ba101ee03d81f48117119423383e9087d01ee2e985b8801705cc00582ba801305c413f800880cb0a0c13d8ae0803b001429f8533003a2f4c0bd401d800a08bc1658005045e0b1c00e808d0ade15b403d816b00ca05442b48567117a2e6c2b3813f0f0d01ee06a80050a6614fc14d8bcd045e01f405f807b1806001203dc04300fa02746188141078230ba032c065109608ea032c92f000a08bc2b38065016e252c26c86e680cb0014305808d01aa2f34117807b017e0e744ad894b11e610dc26c895f037e050c4ac80ab06f20b7c2d383550c0a186200ec24917c500164ab8953000a023400e81cd00ca2f040bb80dd01ce25444a3890704fa301a00ec0050a7e14cc5e98299003a15bc167808d0296076c5e9813b02a2022c091805900fe15bc2b6852d0ad214fc29d856b17e2055401380e702de09cc0678097036e126c1808072829715bc169807b02760544653835300ca01fc2b4815501ba039c4a48947120e0a0c0bf803f0372003c5e885ca80cb2f4c48d401d803a019208fc029062901964a9800500fe159c032811e8117022c653411f800a02340eb80d5023e023406a8123028f01645d44123808a01fc2b7856d0ad2266a08fc56f05a200145e9853f0a660a7c4ab853b0a7e0654653805917a604ec0a8807f0ada15ac03d8353069e252c48d811f0fe20e5c1c8815d008625240c18bd50b9618bc2c2807305ea00b406e800f120e00fc4a3408b869e246c08f87f080cb08ac64481fc800b00042b7856b000a324404588db126a019449b81cd059e24c411182010f31022e4a98957011a022c1a28005011a022c15e82a9028e035c02e80728117022c0028065011a) (q (ReplayFast.packedGroup 6 0xd7c1a7412388fe11f40164121821e09d207ac1650bf9038e23d8370818f094c15740ab84920b3a054c04f0135029e19081f300cd028e24082bc812f113c0b7408f81da049a035c46307d20d3a032c0ed029d0186079814e80830fa4221845d069d00e62788594801f053c5f780f5069d00265888009161e003c06080a70072018406580c315fe2cb452b807d00ca2c64099806b159a2c8c07281cd1666049c0948279081212b41918bd480732bfc007808f008200e44fc800f018207d201cc9f903ae0d140608073008600e454d4041801e2c3c0478041014627e4063804b01ca03040eb812300e6025c05440a3818e03040c189f903ae010c03980a9045e02ac09083a90b7e028c09e81be815708bc06381d7030631b42d581ff075216fc0514041801e0304587818300f2023c05589f9159a075c02280e316322c2c039827f067e2f5459285c505b601041cf40ab80122b3454d81311631003e57f800f161e06040044089891205f2032c1411535003e4fc808f001e2bfc06a81f503ae022406a8146801f2bfc04780d5161e02ac022807303ae051400780650286039404bc12702520a3403d885e801f023c58780d5015601f4007822f012e05d40b88c9b165d025e58c809700f203942d28127073a09e4630400f83ba060c03c8173001e01ac5bd852d16f901ae0c1806a801f060c5b08b6b0742003a0a2c0d501560114039814301ca106408a41439632025e596857b159901960ee81d70306025c15481490ba2317c5ea827902f60192091c0d5008a01cc0eb816118da026c2ce821d08a20bfc1c840ab83ae035457f80ab0296010c0398a9b163204f404e84a3161504860a582b5049205a422a809c8157075c05580898286295c0448b0a8157060c63681ff03e2174422c80a396162a6c5ef8b18812f29bc5a08b7d040a02aa03dc2b704e1003e03c82a9024100265888aff001201ec0618a57001201ec065800101822c3c047807d001e012c04b8955165a058c0a284eb039a086c5994097801e012c004807b0196000458781830182023c5918955165a0aa40b181450292174460c8459012e2b34072838b009630f404c8113161607fc13180350335003e004807b161e003c03e80cb0306028c0608a9b165a038401984eb039a2ccc2568c25187617140ff839f05b62c9402784b0801f002403d8b0f0306028c5918a9b0552038401981490ba2163c62f800f00d20c64612407b95fe0024587808f00f6048c0f589f9008a08bc0c180c109d6039409381d704f20a345ea85c5187207c40ff824d059a2ecc089811904f7114c0b541eb824607ac4fc421b895a30ec0ff838b013107ae02580c102c213ac072812903ae049c250807282c3086c0b08c6c828b08742954123824627e454d81d70073295c58c80391615031e52b80c71659048e4fc80c1045e060c09181ff03e2174462f8bd504f209241614123808608bc2d0407b961e060c047856d00f502a60c18123164501ee50e8a1300d70aa413d829c80bf095c138400996222c3c047807b028a2bfc117800914ae00c402f40098012034403e8175015205c4597805b0b2e167c5998b2d095a0cc42c38c24801307ac117807900d60364004805f006200cc5398a3901ca326424c8a750b1a0e8c22b405f80c616345fe805e80d708bc03c806b0b1a2ff422b8bd5073a09e400485a5043f0084093406b80c601ac10f80310666076453b421f9946018c0188a5a83d708bc03e80d100f207ac2c68457073a1694004cacd00122c620f5cca300c601ac0178037006603445858c3d042e076404e84550592058400081eb16fe26d410f41eb866e07ac072857e83d707ac277800907122d92164cac115760cdc1a3414595fe05cc587807b028a2c8a112c4f306a905160c18079055205242e88c390b1e317c18d8c9480f72c3c047807b15fe05144fc82c909d6168c042815702862c6402282248b4f11ec19d42c989d60b2452b4419883204a2164c05900fa0b240ba8b2f0b2e167c5998b2d0a26077459842c980b208bc03e80bf073a010c0c180790b4e30b44b182c918be17541668bd503e209e40ff809d08aa05ec0b4417182e22b32164c18300f230b462f82c8894707fc25145a780b216b203dc08f00f6051606a89f880f72bfc587808f028a01ec4fc85a38112075c585407b810a060c0ab814313f22c8c02282a90292174460c8459012e2b3403d81d702262c2c131803b040a066a0a2cb0f030601e4047814502e6168c50e89c7055216dc03e814913c630e402d8c95073a02fc11883ab1459168e587808f0adb2c8c0c182a90292174462f81dd17aa309413d856c828b2c3c0c180790b4605cc0a28a1d138e0aa42d34145830616bc53782a90292174462f814517a916be02c817302ae060c2d6c07900fa31b40ff81f11872300464a45ab849231b22d3c07d0292174461c8c19192a025c1ce89e30b4b016c05f45a3961e023c2d189c7048a16922d1c1730462060c03c85a314de29e4154814918720eac64a45a382ae168a0b9c173164516960ab8c6d13f1168e1228c6c8b4331b404e845502d20b34126459f845e06f22cec115023603a413844a1851a09c442f4039807212822cdc0e50255073602d81cc811f023c58a44a1840a1282047c08f16210e1613f83848b330edc2c1429385260a342a34597847a) (ReplayFast.packedGroup 6 0x419a846b142d0cd61a18001064e15441948059003e004411d8335142108fe00e823e8aa3000402c8a14896b28a41bd89c880030cb402e8343096a11ac0008327003e004419a833116cd12e61988b1a896b0004193801f00222ca419ac4030669129600f8011066b0c4c18784f706690eee1958a1080bb0174377434386860c9c1dd8587081b0cc455a43bb86860cc454e846b15690d0e02c89d0866f0cac51143358036004408c81150a9e16e216dc4b90a6a12d2161c32d16cd029e00d8622801b066424a4003801a000c053405d80ba19aa05cc473091d017600d801100ba16cc05c81190b8d085619489d281730d0c05d841b084e119c36a805b00b20cc41948a1713ce2894098840313ad01761a1805d0662085421386cc80bb017402c89f3042a109c20d83bb00b60164161869f0d9604744ef84cb01721b3a161c21508360eec36f831d09961bb210ac3bb00b6016400f8011042a133c16d84d306261a9c36686d9066a1baa05cc0b900b6016413f89e7058612b44f5433585e2284413f89e085b70eec19b834308420cc436a421587760d0c2a4805d00b6016400f801b0022085420684090842154416d8335026a04cc53f8ad70232045418784a50b710cd602e801f002216ac5a342db806e0cd4065806707420b6c108455180ba01644f944a5803e004424b8312881b0cdc1ddc343077601642de85cd0842109c1a582eb00b60aec2a885570b5e16fc252840d09522bc40998b74881b1ab436d86e107b6047420644a580b6016450b89e7146609fc25245cd8b9a0d0c02c82bb0b5e173e198832f1465173602e805b0d3e173415d85570b5e1b3c56c84a915e1173608e86cb0b97156415d45c981fe0fea2d9c55b0b6505ce0b981be8b5f02ec2ac8466868719ac1a185ae8b8f016c2e080590b87276c4e7813113e917062e08a95026629f22e0c12f026a2b222d7c0bb015e0f542d744a589521ab21a1c66b017610842338343094a126437e45bf80ba016c02c8a0715b204cc5a444a5817602e402e84a50a1a16fc5a884a716a516fe25484ad170d0d0e02d805906862dc45778133145d16f62ad82ba8b730adc5c745b7889215e22dac0ff03360d14430440d881a187c1fa45b380ba016c12b829a8b5f2c6c02d805913f604cc56745ad88f212da2d5c4cf0625161e05d80af07a9066e07f819a893b161c0dd43bf877e127430e45a58086033c03945a38472182218ac05308060c522d0c44706b201aa0afc15f0235167e1e5846e87730ee42f1459580b604a401080be8b1f1c54043870887c30f842bfc5610a8d15ee178856d88ea123a2aac44f08dd14b61f484148a5715d42b9816b02d2012c04e44ef84b6042413a411f802a047a264c04f01410f4e23a849102e705cc31e42838aae132415d421f80fa020412481a7044105260a486c302921af434e821f0042004c1d1841f0cf21ae421286b7022a0f4c32f4149843e052437983a30e0e107c141868d0ce600840098425022a1a2c32c83d381fa047453e4283883e0e8c10f82830cfe0f4c34181ed015a00840098081084a10a408a865700e604745408add026a27721e9c41f0cfe02b404180250042004c04080390d021094214867d022a195c33d8073062604741788a8513c204d456f428387a60e8c212828289d702dc05a8083010214d42ab8320850700840098115043e02d41658282896309fc5b3427b856a01f403f827a8947128c52283771481128e1bc837b15d50f4e05a802303920f4c24cc55705750f4e05a8023099607221d4c4d3057505260a486a8866f134c21541498d661a241d4821f066e10941d18677027e1a24041807d004a004c040807f0d46052422686a1010e291c0f686af00721aac18a849882931a8c1d18677027e152434480ad0042004c03f81490852197408a807301fa27340998a7a866f0e8c33b80b501060084009808100fe1a9419b844306a20b2c2a0811507a60b442ba83548293020c03e8013010201fc5818a4903da021c10286af0d422c04279814905451286524820516010c6e0418081007201f4012801309e60c6a24cc2f31495124e21e83f48643143415f431b87320e5c1e3831285070c8418d82a90505116620385e688af094413443a3856a01f403f83a2850701fc141831a883311d424843d3864207b4381432181020c841e9815915250f4e03e8081149d0ea605a8083059600121d1c44f02d50cde041807f088a0cda1c5c38b0746196c0808664874703f407d86928717195c33a80ff0cf90a1e2aa8286868f09a41a2c4410c510cde1f1835085070cdc1418ac4866f01fc57a4323880e123a190c08100fe2bda18dc07d00fe2bec54b815914a50c660eb82d6862f153c0a4430d87aa0e5a17fc57705ad0b26027809c832306440c9854685870edc286429d81b20f4a107c22b041e06160c281f6808f011c039428d88ea124a133c051023109360408235017d0876279836e8437080c0c18c8483eb015401641f384ae0adc13941f1843a07ae068809c839b0edc5cb41bf88e612420cdc3db07ed06061f483568237039c0a741178236005408b417d861a006418b41758a6a0dc20b9c44104cd05c63108635091e14941fa416387c60b4a0b0c5610829052e2b0829882930ac42bc4147856209ca0a2c30505b1050e0c78860828316cc2fd413d888e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a420b3c1670411129629c84a4864302dc05a808301020c823b5c0ab02911c4e27b833a89df0ac4277433788a20c1419b81448e130d6422f834e8db3020404180388b070ed42c143838706034c36c47038ef603fc3b342af84a607b415746ff88a21aca37ac0e900591bbe2a6829b0cee0f84094437189f20dc22c3c58700590b9e1f482e6819f15cc2ba816a8087010c06746ed876e33b2375ca5102b22be2062c207018a317c2f082428dd313dc192466188a60b4a30cc4f10c310eae29b866080070eac00146e795fa056452a46918dea1a440cc869a8dc7009c08946e1804a0c4236fc2b502d51b6e0c881f68db30eb41e846d1829e1b3600a86cc8d9f095415646cd80520c42130c02b0052098417146bf80922e8a35ec4d30b491aee262877281db03b409446b9808a2ec2057c045023101e603c80ae81570acc05546b78b4a077a30fc055036d05d60d7861f04e215d40ba41f3821e07ca359c56709e616220bac17505751ac6158805e8d5f0d9c1a741f98c12133c2de828103c1064e0fc81f703260af2071c4f109a2038a356c4f509a211ec0d58370873f11141cf46ab89a616f2354c4cd05b51a9e1968b808d4b114c5dd42298a8614d414d409b813608a22d5c2b30b5506ce27d81b2828b13dc0a244dd888613720a6c4490299068e27c81a28d4703940944395856a0b421c9c3950ae60e4a350c053176a045234ec04500e51a5e03e808307311a56092829a8b0f19ac2c340cf819e0272345c4490d150a662a1853505311a4e15a80968d1b117c237468b80d602fa334c30b0cd11a261f183e70c45068e23f81a306e11a0e02981188d03097c311467f87d60ba2316c5610c5908260f6820889bb11740c043b98772137232ccb55166e081c53145c78b8e07da0a6c14d0cb108ae11581f88cf719ec2bc408b81160d4a33ec22b03ed0aae0f682aa8cf731fc0b54679846a07f2173c2e706d518c6094829a8aff152c2bf854b0b0e18c230bc61706a1038615480e08ceb19d43da457f84ae15fa24fc49f052919de14d80f10a8d19d646b81ed1099173e2e78b828b0f15842c34673820a00b2336c25904b600b2334c2b705fa19a2335c25d04be00b2205c40b13d119a608784ef04ea09640164667821e09da332c56107da097c2a346618a8a0a5a32fc55b0cb503a607480eb0a8d197627a85670af1196e12f82968cb30fc41ab464f8042193a32bcaeb0662278232ac4250fc5194e0f3804703c11946323827089070bcc241464f80260464306428d851a02ea326c1cf0535192e32187ca8b7702cc234448385e2219a1e5c3cb078602fa070c0e10b750e2624183888c930be41694647833e06b401645b1899a12da22dc45b0b61191644a87550c870944150819a8b730bcc1788864851b16e41464641827605a22d8c47509b90f4e0cc83d2879317942d843c187820f2231fc2f3017618e62dc84948c6f05a40b5863580960462318c3eb172518be1d98cc68c5b0fac2a34627875a331a310c2bb0ab210aa30fc5390575066e07f819a8c3b13fc462431f88f20c7a187c01700560c3a30dc47f03420b6230cc4d10675185e1d98466861b01f404180ad016e0c3230ac0010cc1183e09482948c1b01fc03e816c8c171b44358866d05420002259c55f038e11e426384b28c13132c24c460798da0d2a302c04b01a20262301c47f03420dc2300c44507c617fe02a85fd80a20b4a249c3db05e215ec249863a8bf703f439245f78bb218ea2fac55b052d0e961288553074917c622c826c8bd7070c14a45298abe0a6a1a3c55f0a51066e1a3819a8bbb013405045db84d217642f443f98c7618f4220843d07f209aa294c1c7096d088e0d5822287f314a41fc45d9887a0fea2ebc3ad06d917561798bb68ba70eb41ea45938566164a2e8c2b30b11116e320845b0ad9173601480190231171e013862287930f2405f4593849208a20c7c18f0b2516fe1fc85b9887a18ea2d7c1ab064916ae12481ab0451163608080ff0e25161e1f685468aa30fb409281608a0f13fc44e423385e22eda0d9c30903660b620c5c18b046607f20b9c4bf02e50efe06583be81df03940774075818a01d2053c333014d0f862a683e08637113418d41bf897e06fa1b4c23306d1141602681b689b3331c1b683e305c20b4a001c4ad000512e61db8237017d082e0cc820a894b150c25b449d8a8a0a6a001c003093912165b68b7709b22d5a236c4c50986232a206c87d09fe22021fac4bf098a21ea1cfc3e306ad0e26242802c868713cc243835d05790d0628280bd0a0d06ee027809882f301241a0807281bf114416940bb87ba0fd2057c5c50375018e236857880671a5418e86968003000407c85c700b227d401980c3065a0c9c05d80af09720f445288389162d00ce000803300c612e4335805b08d62b24000858d0b52037c58e817912e101e603c8183073d0cde2a082d2837327dc19489fa8003000402c89f482ff0ca44f240a7865e0cda000c001065a2c5a00fc17f037100060008327094a0d0a000c40d064e007c00884a5061e0dfc00080bb015e016c5418ab308160f542e386670082029c3348437151912962018a94881b01642528403081a2742252c05904760c9c2a884a5156915461938059066227441a1c0590476129219ac539082901760cc826d08b21252000c05d00b2) (ReplayFast.packedGroup 6 0xd3c33b855506c20d942eb46018a9a15a4300857c8d4b18ac318459387b604043bd45878cd6161a28bc2490d6e164a281c5010a0602fa25ac54d0d49128e573851715c503de07b80df005907c602781f088b7022415f437d8946116c099837b86f60df41bc837714cd0df65b2837d14d1116e22d84b506ee0df44e3437b94d62dac1bd8b6682db188c0b642e38c461b7a000c2e30001098613083108d6b035403942758bf609d2052c24b01491abe068809e8003000439044b9800212e21f8c00107e1161e00085868af300042bc428780020a1a34fc00110851a660008c1a819700040654231800208c2091c0010245022e000808a814b0004052468b80021a2a2bfc0010afd19b6000866c8cd3000433443cb80020f2a335c0010cd50f0600083c08c8f0004323424d800209322cbc0010b2d06f600081bc8ce700045c940bf800202fa1e2c001078900b6000802c8ce300045c5465185e61cd2319c19908b1185615a84550d65050609f83f702821b3a264c2b104920b5a248c0a1099201343ca43d789220f5a2ccc4f306be1fa416384810b3105ce0cc8172801f111c1af800f06a5120e434848310e9182e00083f10d5e00b2044c0010111086e0008650811b023410d45b38002042c339445b8e9a2712090c32d169d046609989fc80b713cc226831680b30ad416b401b821e04842a2866080030004319870480030004378401183da116a000c05b00b2006c00880010e0a19c435a85b3084a04642e0400180021c1436a841f0dca18240ba86fd0dee130c01984250db900ce178847310a9000613c86d50002182c01982a10ce100ce304841f0065182e305869880031c14000861508421b5230ac6330c2a1fac00086cb00b61e1c2d9869f023a2b223c3c01b002204643c347eb884e000436a4163888a058a296c43506d512fe22e852c864712fc23983228fa7043c15b86610f831514139478780b601642e086148c7b17dc24a430386061862319c4290de110fe23984bf091d0566319863d18a610fc22081588d4f1e1c3538a308efb0af41aa82370db51db6262882a8403080452c472197160b4a2c3c62d0b0d0fc61f883ef0059128e251872114860df4576476585660b5a105c20b00091cbe23d872e8817102c519474f86d22f6414b44b9810212e2101cb3914ba080c59e45238a9a148a37ac059008a1bd21cbc48706ce0afa1c8c8d5097e23420aec59102b90c1e17985f7060d06ee1cb81bb07211cbe0d587ea832b12240ca46e180261b82110c07d044116362c687650efa03ec3ea47238042044a38fc12501ed104e28180a281fb03f4209871e81fb03ec07e87c08e071c8c38180fd01f61f4a391c74f0e220404391470b883e2162209c4130eda03fc3854413820203ec397434587f60d142f84181829e1372032c41300ca06021a8c14f06a103ce07981528f0f0cbc3c3470981b2211a2d7c4fb0b5d0f262b383c88c931144324467788861c2230cc47b0c31167e226859e8b4f13c42d34175899e05d2315c25f0ced03be00a80ee8af30144315449d859a15e21c4c53709390a1e08681070711095612a828690ab2154119464181f219022d7c30109a216ba374c4d10dd1217e0e382948bab0bcc2ea885586461892111c4f905660924111449182fa0c4c0278ba488b3124422c85f09097235427f88d6908f0ec41ea48438d160d9405f476986aa0af411b850c840f100c103403d807a1da451e4137823a04da420c05308062ed408c45f184a609aa0dfc5f1037d20de26785bc9063077c0c1c239039101e60c180788aff095c2bf479589e21e52414c2b51037092c16b480f88422322403c7fd09162e4400b81128fa30ac416846e986021ba23a6ca2306f22882390c4a315d1081e02985cd062500f6042876915a6081c56d403b810a080c32c4031806200ec01e89fe8bf7005c01381148ba3132c2de446d8bf611b407e81010e4111b63a680fb0fa108461d6836a80cf019c1d08210809705ac0258168879313d42e8413781f60a8409b83c908ad0fd623683f4868713340f441fb805607dc0fd823706850c1e179848e81bf0c1c06f480185621ac40288bbe8d53071c35442a996c62d5c1548b068ffb00a400c8112826b15d4167413182622a1c571813513c904c609889d502662ad2098c131025e28523fdc57705a11fc615a814e855f120423d84d48417159c376895e82b3094c0cc82af03da082c0ac826a8fd713e416c4121856e04823f4c35f04491f9e2a18535052d1f961588bbe87eb0fd443a47c9868214341da83548f330d6c27980a280cf0cc4033479588f60b62118c0d904610db666e836d088e0d5a257c133095d08c61188c7285b707740e882da83eb112c16940cb85c607d2033c0cb00cd050e0a1881e8f2709c45df805102291bae3758a948ef32a84554820115591da63b48205040228fa3b4ca3b04062b523b2c58d0ea11c3e58b8133159517ee387877901fe1d922c6c58d0bf61da2045c465011602fa2e1c0d70d3917062e085c28f0f0cc41948a268ee3043c3b8477b977a09aa3b9c1c703cd1dc615b84530c191dae27b876a87ef0f7407e83f68ed7114418286968b5713e42d5422780fa0204113408b8ad202dc041807f0115087e10f81488d8f1c1c25e876b0d8d0f7e1ef83a48ed702d42de82cb0ed51dbe5268af302b2)) (q (ReplayFast.packedGroup 6 0xac40cf8053080a0be40a283f5090e00a40f58883041e0d5415f857306a2053c22d8403039a173c1c084370eb9051615884a50289044608485f308061f92084c1c5039e01542f982b102121ac45d9827703d2079410f854504b2220c0888247049610140e482af06c60d741e880a68213071402a85670be60ac42a781ad033e0a9c0f383170d4e1f9412b82170212020c04481eb0a8e0c7e14882ce842f0c7c03e80ad016e085c1e880a70dad0c7e3f28109056207ac202808905d10c5e0e282a7033e06b402a81cf0be60ac43b9821f03d61014157836306ba1c3c3c942af89020ba2153c055054e0ac42f9819f035a020c2028363038a0d7412583d1014e073c44142a78396067c0d680550be60ac4153821f03d6101424382e8854f0ac43f286d5021204a412b829b071214d419082e90809085e2798868836b069c0da41cf838a01542f982b10e6a0aec0e781ad033e14dc29a84eb108e085c20241c5838a17cc15885a904c7100c13b422d877a1d1a0e2c0550be608b415785a90f2a13541588bb304b209dc08886b1043e101429c85450ace100418b81c505d2138425d41c59036074c0e2422d80aa17cc15885a90d622ecc13b821f0a8a150c12c8111080a219c10bc2470496215417441cf85620aec29c8145880609ca02ac5f3056213240e7844b00aa1ac45d98277029214fc12c8111062e10140a282f90fd213f20a2c055045a077c123826319de073c26480550d62052415885f304ee04445d98259080a206c11681df048e085c13182a70896079421285430a7212ec26a81450c5e11ba153c361017d098e02a85f317660ac4264827702221514358814904b21c4c2024217845a01540e785f308962ecc29f831703ca132410b422d8be6073c02a842505621ac41168263059e08e4165426383a61e4a116c1cf00aa2ecc29f84c904b21ac40a482b10a9e0b5c168822d03060c7c031417f84fe036632b832d02fd01562f980d90992073c02a844b0562100c3f28273029214fc3368745062e0bf427e40d9839e17cc21285a901b21e4a08cc119090a2d2a06cc4c90b5217cc0e784250562112c3e081090a9e098c16b82d101b208bc3388699025206bc0e5823f00c60a9c36945f7987a0b5a0e7c1cf0861101633685f6861b101417c830d0d9d1f063e082d290d311441cc486588962eaa3d1c2b106311c3e40d83d08be71ce412385f30d621e8a254c609085d129e25484a7169917ce43285f2877712a42538a088267046409984a9158d0a9e153870f0776046419589f68e1f0cb438742a790d20a9c1ddc3bb143121a61968333165521960ec85bd085d07160e28865017e13b409a48678c1213ba432c503038a028c42ac363017d211e2de86090d4d116e1e883b10d3202dc22d47c98f920dba11bc23703ed20ee1b782c70106022239cc2b105ad1cd615d8539176518fe39e87370e6a18fc39c4485890a2b945bb88b116e920ae5d9825909dd1fae59a8a5f040a2d1236fcb5d065a283a08cc11915a1048609086de8f470b2c3e8406380c60f2c27e479b8f3607b44154793814e220a36ac2b104ae157c36a476b94020ca44ff46df940a0ca4501412186620482353c1e703060b3a2f9cc9d0fa116a61588bce814f029c353438582660cb432b42a7854e17cc2d4838489df20c41674437866204c2029c05300aa09da1c2c9db13e60e144f6440b86622e121c0ca2b081627c421b88a2808f011c039811104ed085e15886df08d60b5c0ec84ef1766017c2a2854304b2018410f8217073e0ba41c086268dbf0ac42018497177e13f40a4874485871b7c1618a148e8b100c06fc2f901bd073e0e787278fa20ac45f547138a860ba22fbc6cf04e515ee17885f70af51b7e1988329142118e6276846680231e8c44b8011107509c6138827300a22e7a119c2f10c7208ca0e7c5bd0ab6095c35882b1039e1b522dbc3ff0a8d0f862fb843e8247048c33583e088fb11e42638712866f15a42db40df81be09ca122c22d0391006e0d7801a828b05143b5847d066d037e2a280de803709143b8801a80b7159c02d464987ca1922334c2570f25019e19880668077090401d4667898e1faa0a3c59b0256096c0a3431f898e0c7a122c7710cd1078612281e08cc30bc41778744856f0f2c237421b856e199a10bc6cf0c8e09da06fc2590d9e037c33641eb856215141f383e5043506d612481e8834b113c34980e70dbd006e087801b0cc206d40d2419d842e07aa04dc017033a026a338c061023609ca2edc10b035a067c2ed410b856e01ec13b810b0cd9176e15b85b30cda09ca2c7c58f0e4d09d612c8274820304042ed41a5834a19c2421c4fb0a451fae23c86728fd30bf412c86ce8f0f04ec04286de8e9b045c51b459384a6164a390c0b1038a194a38cc2e90cd503a607481148e1b0134028816e8ce70c1438945ad889e2eea2c3c1ed027e2c1223fc24900b106c60e385ac834306c40d0802c88fb11f423f86ce85f70bec2c346658a96159c23d8664803b00744ce457f8ce611f42bf4705972203a237ec70d0e92021c38c46f797221992378c0150139012e025809d0dbd064e0c982c68da3058c368839e8dab1b5414d404f809e05ba372c54d0ad20f8c2a346dd808a0b4a36ac2570252039413946cf82221b3a300c3e30c011b3e084802c8d97092c16a46b788be) (q (ReplayFast.packedGroup 6 0x3f213ac56d0172234a139c39f02be1b42138c3a3089e1adc05f425b8a9a159c27a88648097096c025408380fe020c1a941238db21e5433281228317062c111426f817e012c1e2855508be096a091c30b05fa048a030c3e3088a0184372426388a60054086816c84b7188c37881a48097113c15a804a8363157c26381b084b3112c23784170b75095e207846e8317062c1b881a30cf21f9a0d2c44f034a0b8a0c0c57505ad04962b08181024a12fa122c2b5066d08de124876480c30184077422d90a6213c18e885c843f0ec40dd421d88860d5a10dc08909e61a5a050c0a1002a053a0cec48109750136026819c84331ea40438888842f1454104420f8d5610aa0fdc0ad00e505160a2848283e707040e1805e828f051c01641eb8dce2a620f3c36f058e121c1b5417f845a1cea0bac3b708dd051e1f88146822b022408a802c81bf13cc06f41418b420d7c3b440eb916e1d7408e882081d31cdc328873c81a31a740bb4049809201ca022c141008a213c06880eb02ea05fc0228425083e216c42e80e910a200cc42941cf8902104c0c28354835f15dc2ba839b0732035c34c41ad8ba60e62093c089024e020441d417f808a05fa0d3c41f10c5067e46284ff118d0626243811583f60452093c3410112138c26f80b5024d05fe304886282f7141c44f4121858605fc090414786ce0ba20a2c145028e226a0bbc1e9048a07920a4c4f3044a08dc15e414785da0bc4446414585de0bc444240298c921114014835106c213620a0c0d1085203aa08fc44b08dd04162b3817681d7011443140e990ba130442d40df8ace148a014c029088a0d9c1a840d1808a216202fc1f70f91011e2e0875c808b011c158804504ee1f9413980110a720ea420e81470eba0c642e0405b89da0b42023c2b1008a206c008854f008e067c0d3826f0e4e016c082839500b20e8c2d9841d0582072c0ec81d7025202fc1e2829b0aaa14cc1a580d108be16b41648623019d016e158872700be19a401080451036011c137827101d20b0405f80eb023e19dc2268011078a1aac0d7805b0bee065c0a0839305d6037a0a0c2b10cd2008400882c1078a04ce1d9846e823f0ac416b8047035e017c15880450e4e09bc13880e9002219a408f802105820f14099405f80be011202dc047035e011402d80110e4e09bc15884230cd209c4010811f01d20b041e282d7026707640eb834a81d30b3c0e5829481bf235c45088bf051a234202fc4230021011e02282b10022153c5d9805f0a7e14e42a18423022203a403780df0562017c0088343042d011600882b1008e01141394127890e20ec0c4850c808f004402381198d56232208ac35d0449043e19f833d03cd03be30b8356808f011c39c406b86ca01aa023c145008d034617a83c10695011e158810f008e18e41684047808e0764158819f035a087c0688405021e10b415d853500220a0c32380e701d6069c0d780ef0396075c10781cf172e04641a58115062904665cb820f039607640eb829d022b08741b6829f022a072c0ec81d705a20ae43ab8119077604cc25341199092227440e88bb02821e1208ac1190ead043e407801081a3011c0d68029022a0044065c4271191011e5d98011008b14e41d488c8802300443d182b105ae00441588277008a1ad2008c0470562153c0f580110d62200406583a3089e01641ca82c1021e15ac33d80d1033a02fc1e584610aa9043e1ca82c100b20e8c3f2810504ae1ac4158854f0b5a15fc10c85db103618b405f848708c2018c2aa410b89e61f22065c01103d607cc35884330b5216f2008c1eb002201641ca822f008e0e8c15885db1036032c01483eb017e2f0c09384610669032e0f5801100b20e541178047082e0e8c15885db103600a41f580bf024e11842aa841507961a6429a817d0cfd006e041807d0cc60df43644011843e00440f582b10bb6069c124802b0436032a008c01102ea07ac008801b0865004600887388197219c219405388362322008c1490022014c02381d90b9610ca029c1eb008e0ac4229810f0fa609cc02980cb06220b84123824b04b60674345816c80f72d3c2588aea802307ac03d85390562011c0a4821b021609dc21982bb0496091c30484bd04b219f42a1854501f205ec05f841507660edc15f82e905d621cc46188c70c3a15ec00841eb8e721c9c0f58047082e158412b86b1056209c40e5829a83730b0c1c281b881bf037c3e84217856220aa10ac40b146907ae02382b103d61ac412b85611192106c2de82710c9907ae0f588c9008e15642d482ba83d72324023841b056209dc2ce801304ea219c123824b017e073e27687d08393100c350405583920cb402a41c996f20cc450d412f81b204bc0dc41b586620cb455e412f825e06d20e2c21513a906d61968a98828b32741ca40df8d623272023c04701be01640a286b103b216f20a2c04702230e54084cc9d00b1037e0238059072a10bc0f98c9c81971dc408780de80ab0ca450f40478be60ac402a881b008d01562f982b10212098c08480550be606bc0cf80cb043e1b843f2805b09e60c32065c1c5056217cc084819f028a04440f38053036a0154202848701961a9c390818506aa0b2c09a40cb8052159c158854f04ae0c7c065414580a6020c1708404822306bc0e785f300aa071408481cb048e092c0888147043e) (ReplayFast.packedGroup 6 0x16f425e841f0d561824022806700d201ac3f0857b0f9501ae034806b01220b8c436857b116902460cc87e10af60c32035c79d0f66124c3d54067884a011408b855b083e0af42de84bd0d5618242a4848d00d2019c0ec867d00d605f404886af146e02e404c8aa105e61f3a05cc199040a1f3c1798aa880d7113427982710209019e02286090d56107c2de84bd084a01a408b848d00ce05f403580990f9e0bcc31e409981321494293877a81331164183882310660c74417406b8c1216f425e80910ab60af4022819703321f3c17983070ef211c41b9813500d502463d0830708e61ec2035c55b057a18240f9805f058208fa033c549089a019c08240698f4e1f540cc806908b211cc44e4069904a20f418e883880cf107c3048575017a15dc2ad82bd084a1aac022818905d2053423481910b3e005405f81b705dd0026004823705e9002600488c880cb071c02280e504ce02bc0f2400980d6002417a80ef091a152430486ab0b7a019c27e824500c9019e077800905ea01ac15a86090d5616f422a806701f2083c2a48045091a09e43ee889904ca03fc08182a5074e164403482b103b207740f786f70c4618da034c0450fba11542de84bd105218241a086ab0a92123415a82cf05822f6461a871d017e1bdc2d0816d0d7a0244178840d104e1cfc03481ed14190246006863b087a02ec3aa4067897a0114033406b801203bc17a88c9008a182435585bd097a08dc2c680679132019c1fd8625080e09d2033c10b05e211d4239887880130a6c17a800900ce1124035406785ea002407788c90c121aac2de8615046e019625e804504f2019425e83cf091a05f402287dd1132019c13285b901fe05c40ec82a502fe18fc30983a7067205745af4067879e12340be87dd113209942dc80ff02fe2d0a032c7dd113216e41fd8625080e003405c87ac80130024464405784be1a52004c48d05ea0a6c004860907d215842a4818700ae03bc355817d008a045c188858d1531015e1f48447027a05041e4806505320dcc2cc402f836a0712004c8c901de011408b829b05ea123430486ab046e00240be80570d5e0c445f7802e80af12340be8045022e0b540c082c117de00ac18880b3013e00be0f58780801313cc18b8bef058216f425e86ab0812011402b857705ae092c0e981dd014a0d6c0c987090b1a045c26b80910726026400b802f029207dc238800900ce042e3ee889905e2209c186845880cf2af44e982df00cd02460c4848d05d60c4c00b814908e2123c31d85d91131015e2798317058216f435586090a92159c359849d00ae0236059835b043e064a02bc4f3031212f40228117091a143405f846503260c64046858d00ad023635e81ae80af01143ee84f30aa209e4085854109ca086c0b08091051e28dc0938057154a2ab40468aa886330c4c5ca80da862f16f430482d505a202ac13881d304ba17d2188c5b91131049e3ee889900ae0bc4413410b89e6042c0f9818503bd015e2388489024e11640cb8056853703bc107842c821b16f416a81d3047d03be464841b0d56182443988c5063a22aa044c6cd108204a4041c5c10ead018622280ef00c1013e22982b50ace0af42a6831103a603b414d868101060224086804e805714340c9836b0056121c02f43118492092c295849c85f32f5c3518168853f092c149c503097501ae03580a5063108fe32f860e812b107c2ad85bd0c12152402c8395105209240e981dd014a069402583c3012a15541d9823f0b5a041c1c7829304521c6414d42938a9204a45c8829281b701b404880da850f15a402c82b50492091c031868d014903be2a0822901da03ba0acc7b511ae1e243f181591099085602c839510520924123822b08460a7c0d2831f079616942aa86ed050e212c1fa84d5042a2d6c3cd887e850f157c0e384bb0a8214bc143838f03e90bbe03982ee85d313cc059835b078606ea0c8c12908d2167c0c880be84e3091c16681d30fce017a0a6c3170299096e20f85bd00b220a412381d30096041c138409389e601642978247014a0f2c1ad80930aa9065602c824705f202920c8c2c10bd5037e12d82b501be0c7a05ec5670a8207cc08340838106119c1db8089017a0ba418841878ace09740e0818703220652194c4730c650c7e02c8829048e0a7c0254319856a20a416782c10d3d051e399884f10ba214401983190fb1041e2ad85490a821514352408982c604340838089028d0bd6431870b10c6011417a885908521744399885d06321f2c01987d8863303fc427885305e20f6c2df843e862f11ac09e42f590c62164212885081cb097c07282f482b306640ac431588e61162186c79d03321f2a185cb4306621daa17ec4cd0ee50be622786b708be0fa42aa83c5085d0bd60e3852885df070c0ef42e983ee0e5a171c233105a164c3ba42e187da1c7a0f0c1c303c10a0e0e3855f05050676281819c8443020411042bd804e09740e08630854f11d422c42258bca17e4153409389e62e9415e8225012612e20a6c35f09e60f5a041c449029a020a158c5a101490abe5f582d0828313cc0a042a790c2190440f429f87c609c20acc15908310a76028858502250a363a4874b05da1cf2074c66101d10a0e42f865b0251048e2b3812281ef192407b42778ace1df20abc0450af900ce26280328107020c30540fd82ae)))) (q (q (ReplayFast.packedGroup 6 0x8dc0e382c10002014412582cd014a06740418529045214c4044842f00c6047a044c3b70975020e033800100a201a4094800f059a03c407686a300020024217854d089607d424e81690d9a0e3c375878880a308dc2af82bd038e002416b805903be06dc282801500a204a43f885c10dd61c42033c00100cd02060ef8129004e00540db406980020a0c033c009009f13541fa8b1e80372c1c0058b56801f10c4000c00100ce109408b80090b1a2a52000c5bd085604340008107001e12d4229882900c2013c3048341001223144398b2109fe006a027c2b50856156c2de861509ea02e402781de801f00040868609001e0d04004819f1641018603981790db9003e11b842b0ab60b0415e86090b7a00241b9806900c20b340ee86ff001d018626b842b0ab601845f786090b7a00240ef86bd03021f242a182290c621ae400a86eb00e603045848b1305ca19643b140698ab60af405d81b70ae600543e485430c6100062de81d300b2156c2a48609021a0a2c2de81d303aa168c160842b000201a404188070b6d01a616b8577030208dc004808d001f0f3c04482c310e500062ad85490c12043414585bd03a607542d1842b057a003c16b857700d200643fe800080d3122c2a3875707fe1702007c2370582119c304850d0856156c15e800906e60b5c0c080bd00d2003c13940698856079c5f7887301ee2c8410385190dbd00260348091001220dc362406980d2024400484b30db202dc05a850a80d30114048807f00120204111883700d2030c26e83a30db2020403f80ac81bf20dc46440698122002441b8021002601a408983a3119101a60048091016e1b6405a850f106e1b1c03484d11192108c1d1838b10962b0a004c09100121be2048c045012102b642583410f6a1e2442688d70b0e22fa054c54b015902460548091083e037c085847f10c5042e08580a9034e0242085c0a901be042c04cc09b03561ba427c8517044607040e181fd0a96159c23d872f03660bea048c0df01520244091809910c5048e09181ab01c613440c5412389f206ac28b81c10492088c0fc8433044609240d581230cf20b5202bc56100ad040e438831d118102a606f814d015210a408181ab0d5a13440d181e102aa218a081c14d015210a408140a9829a037c08588370152113c0ac88628153037c0858147106e218c04dc4f90566092411185ab0156206c04d80a90e5e19e20a3c14d0216037c226814702b313e40d5854b0446145c6488baa8217042c11b80de82ab07f4111414d82aa05340a34155829a002442b414d8232037c12480910356088c0fc84308283097c170405f88f6017c3ca40df81be05040a3c83710c5050606f810b8012216a06fc0c30216037c092c13d083e06c420b8703022e051c3c48125029228dc24880a110960d0445f8141151d05263da80871125051e09e81b1082e045c20f8703024a00b4425834117de2a3c45f8789028304fc426402d889a152c27b813d0ac211ec33282e9005a1da430d818706fe095a06fc0c301be042a09ec41f00b220a420b8247014a0654230804b0796155206fc41f0205019e06f8067085d042e06180690216049e2688423024e016441484e9048e09ba093c6ab0e06045c26881270f6a1e244498087146e31b435785dd03d1049e1e384f70602181c5ce410b80d21aac08141058ace13c42d6410380122342034c06901eb20dc0d88883116e0c7446a406980122344004860901e9019e034806681eb21dc457831d1199037e21280df0429038e30c80e30cca0bdc0d040ef88f61f22061c099119100b60c4802d03420c243ca40bb8ab6106c15e8107036e187c2fe40b98ab6106c30082bd036e141413140ad88aa055202fc30f00bd026600488371185024600488c2810b1a8c14a406b87f21252018c1ad079d006e18e88b480131234022800900260084363801b0cde1a6c36286c300d60e8c342811301f6009415982490442089c0cb82a70e01009603e8013004601fc34881b70edd006e0128429003601142e88425083e051a012c8590037002405b80b5015a00940108013008a123413c86090d5601cc03583a3083e1094089859506260e2c00d8237016a02dc284848d00fa28dc009802506261b1c011807f036e00c40428091081a15ec0bd409193b2030c5478a8b095e2762042c6c70df61a3c36083290fc1006e056801300e602d401080810636116c017801a80d71bcc00440678a92113c035400985ea00240228067012201641ca823704820ae415a844f0fc61ed4426819904a602642f880f90d2605a4042813b041a03d415640998bce178c0b28c53041a1e1c40f409185ea08dc0484095827e207a048c067008a02443f180950fc61ed40cc88d702b221342f885e702ca147c104409180ce01143f18091012b1d7407d87888123011417a800900ce1f8c3da8095114202442af81c7090216c40cc888305e20fe400683450ed90246022848d0722024204ac0450fc61ed40cc8567012a157c0e384810dde093c13585e7080e026425e84b68133159c2af81c709021bbc2a2854d0c56105c15e8045092a0bac0fa87fd0af21bd414f81de812b108c022848d07ea02463f187b50332213418a88d480cf002417a848d0a92019c227806900d70a1c04a4069846e159c30a825a80cf0bd411b800905ea1094022858d084a) (q (ReplayFast.packedGroup 6 0x24409802b00e200cc05e806f00ea12f4004841f084a02ac26784cb1012205c1198199046e1e4205ec0750012132c3fa40ab8996200a037c02b006601d405588d5099a01ba055c07509a601b2015c071005601d400484cf103201d4269806d083e002421280ab101900ce03a8009017a1efc01987b709a601e205ec60900f100ce00480750fba01e4267841f0f7a10943dd80330f7102ee185832d0ed502e607d87dc816b15cc1694053882e014a057c255044a17ba056c387079d02ae01988048137133c4534001808a000204cc0090475024e1288172812314043cc408d89861aec3c1408584321dfa041c71b0f1a03fc3d240818566197203fc423019501e602287e280ef01d403b82a1000e1d5a03bc007008a1f7203ac0070057002440a400780ea001c15d85570852107c3a9802b0eb501d63ae8007808a001c03a841f0fc501d6003841f054201c202fc7030e99001e022800700be0a843f140718012208202fc0091042001e0038009101a002424c8007103a10a4015c31d00d9001e214806d0542017c21480110fb20474015842500be10a400881170932002418e846d025a2a24197832b06662a1c54280071395017e43184290576155c022800900be1fbc00487f3063a1fd202fc2a10f861f1418e87c6809f1ca418e872c8057013c0158862809f01641d180a500e20aec2ab805f083e10a4027407180120444431405f801213b201fc5a5007d00ae004802b02120b12015c41f0852109415d802b009f0e541164041808a0004096402d82ce0a12015c5570aba10ba011c54b020900862a988208037100c3414019802e1b8a007c0450ace00240108001083e003c1258249027a008c20b81170036008402285670002003c1248124801f01142b380210002003c1608059082e006423d84f101c606c404c87c9005a061402f4019808a01642b380210002105c08b841f00120064159881b0036008e2b0802a803301142b380210002158400c8023005712040e382928047008402285670002016420b841f022e002400dc58d083a006a00cc04500b2159c0108001082e045c2b0841f001e0b04004881b0ae215dc00c846f04ae107422e818717de050401180db0229008e08b817d004500660598561083e011400483cb078a035c00c81df038e013a00cc5710aea159c109801905460b9c0ab4019802a00640a784dd005608440e74023828a1c0c55840218746004c0228021022601f403f80090dd61a1a007c00f004500e61188174804701142b38001004204a414c885f0641006e26a83f5156d003e00d800f0d960b4416a8577048e1a6409980be8037011401180ab0db2004c0db8021083e0e5400484170716044c3488a9e801f01042b0841f01561b2c1ca8045001209e420b811700721514298854304ba03cc13b84f1026a19f415f841d0a06003c26a83f51696006c5b14039808a0e5420b8117015601042b0814b052e2f5c1b4803905aa003e0e3841f008a00240e9841d07ea2adc15480fd001d01be00487f705421d02036c06d0e86002415087f880db01b400887ca80db01143e180090fde0a84398406983da019e0c7886080c7133c15d405183da0ee4430404b802607ea01fc16f02d6039c05740378a9613dc1e640358e861d6c18e875280530ec4286400b90b20006000800b01be049c23f85af0135007e33a8b58801703d4000400389e203ba000c00900021aac0148063006a000c08b808508fe0654414804b058206941e280930c6a1554072859700a1000e01a8063005200043558009000601c400582c1078a02fc00f824903ae07741668037032a113c025855502d21afc04985970766188c2e386a901ba212c5a68ab916ee2cfc5b78b6916b2129c01f82dd00f1007e3558059001209e43818aa315562ad4066806703fe090c2f08c5f003e148454f81db156d019e0048aab154631b451b8067001209e40ed8a9f018a007a005c003006a018c00086ab072a02ac0348703052a03b400585650cf901a603780ab052a04a401381b70935000e01a806300520004355806900060b3401b8195089e0be402340378002018c35580090e062a52001c0010052018c01a806905820f1400482fd00b216344e88ab5155603245518327021e2ac401b800307422ae41df858306ee2aca034c6ab072a0a54076806900da1c0c005c00904f22a8c5578a8d00162a9a036c0ab0cfa009c12e849e80d302ac0408294806b018c01480010d5600240e181c7006a045c2e6847f032a0e5441483f305160a440d2826f0c6a024c5c8894f0a8d00d60e186ab001200d40e881d500b20f14381806795562ad42908ab6806b00d435585a3008d00d605583950d96070c35580090e06274416a81d303962adc54f8035064e0f140528ab5073a0efc1ba809f146e144c1bc8ab9076a2aca031c02908460002028c84b164100a608c8000801f002413c8b6316ae2adc0708b068003019c0e380510002092c0ee8073002a04a411483468003014403480670abe0af4007823706e6071c00082d70aee018c2948389085e016401480610ca500a612f806d01ae096433581130051018e16b857700b2169411b855f057a071c004827901da04a435186eb002a037403981b701ae11bc2dd84350ec61fac32c84a117aa17145fd807703da294403a8b1280a301a4033855f001e) (ReplayFast.packedGroup 6 0xb4259819911a100760118417000e228400e800711260014003875d0046011420e80250c52110401580550fc5009605783fa80470074001824b04920114003875d005600140118025089611bc1e883ad016e00e416d823b0002010415785c10aea2104051807108f2131c19d4025800e10ba011c003008a001c3ae802b000a108c266802300ca243c55b86c70001008e00e824b0492001c0228111013e1d7402f88a100de03bc042401d8006091c02280070eba00ac0118025074602940908027193a0ecc0e3801d0001009601182470596000c02280070eba00ac0e3802500ae053c013807d0d0a004c3754027848e02942308120804b000c2af81c7048e09240038045036200940528121000214ec04440258d0a004c0124023889a091c0038707079611bc0018045000e1c1c0528091089a091c1258249000a06f41d983950eba00ac0dd84f700e1007e043883480070924003804d0f6a092400f84bd004600dc0038603008a1d7401588d5048e001433e800311ae212c23b80508047001c022875d005600dc46a8249000a13c446b884b08ee1ed402887e2803f00dc003824704960924022806b089601e400f884b00460c0c00780770006012420b80270cf9007e1248007010601143ae802b0456007a041c045000e1d74015800500460c0c03b830503922ae203cc1cd005211ba035c037000e235412380450eba00ac002806b0046003c001811705022adc58684d103ba274408c84ad156a00a455c406b800e212c46b88d508ee01341248045000e1d7401580050f6a0146028884c80ab0014430884c809b001c03c4037800e235402288d10fc6092402280070eba00ac00280cd0f69001e022803700561c942128007099e12f42148005009a1d643a880c100d50136022803700561c9400384cf046e1d640cc871c808f03a4146402f805e2ada01bc41f085210940228037089e0ad41d1803f00b20e5411d8001193900de2128005008a045c54a402f82262ac408a806d13a22ad406b8048800b03b402280050b19005607b80d8800b03e4349847f089e00bc23780d3056a05a400280e1006e0e3420e841f008602741c18015056a05a4023810f08220362002c13b0ace14cc0a88611000a2fb4160800900aa31ec2ef899e806f0e8c0008110805f03e422782b502d204ec01b802f072900de23f83a30012016405283b308c2000429981510416177c02a402f8572011407c844f056a05a423f869301da2fb404780e1005e1d7401b804308d604c4026841d010603fc450408381861f32026c0f9089e2fb4070802f0eba11fc34982b9006e0134076842f056a010c06782b9008a2f2c16580a7013a08e438681e3097a134426688d111aa024c23985d5114100de07c80e1005e1d74067804508fe03b4041844f056a05a409d803711a21f8c0cc80ff18aa20fa026c3a309da0292017c04508fe1a4c214841f00b220a4017846b0b4a013404e82c9017503b621280f90846049c212841708961a4c15a85a502d203b402341278eba049c07d84250f11049e0228654824b04645b9412381ce0362090c44d056d01b6197806c823f0cb40364119866201b208ac33300d9044e195806c821f10d4311410d886a054a03ac35700e9042e1a9807482130d6403a410786be01d2082c46300e903f6221807481ef0fa403a409b813622a203bc47b00ed03d6161806c807302dc01c406186920182074c48d01d103ce03f806d097a131433988d0804f009c00c812b008d03c612982510fd903be321882081cf0f8c03a40dd82c601d206cc34f00e903161cf8074805f01b42ba85730ad610941d180c5072a016401f802f045e0f2a057c2ed00d9029e44488350ffe02bc3e640558a7e159c004874f12fd013e27d844d01b900be212804f0aaa011408b802e809f015402780a680ab160400482c2809f107c21280e7058606e402785fb008a00be2c6802e809f0024265804f01b2048413e818300a9039e20f82c301b206e400484cb009e048413e81d300aa0164162408d811a01b205dc42900da0054094812f058602ec01782650e4902f605e870481cb02f413040e3817a1bda070c0bd0b59037e05e86da81bb02f45d540db817a0632040c0bd0101033e022802a80e321343f188d10f6a01c446b40cd833206fa049c0930fad01c623a88610bce0594129819900e20f4a065c6a302520f9c16940c9817a17fc0ab40c5817a006c2d640a9856a2f2405440c3877a01b2060c2f100d902f64a7854f005615243ae406d9106182443e8873110601b441b8883083e21b43a18425008a02f2036c045109e08dc43b888300da21cc3e5830d084a06fc3a180ff10d502f6435864b0ff102ae2f6825107be047425582888127202c3d48093115900ee32c803b0402299203bc4f10b4e076416c4075808a1f6c03b8811117e01d44378421084e19144524077808a1f6c45f807510de00242138421108a225445285b50ea901d645f8075114a182418e88ba80eb1d5420d8075117201143ed889505e217243048625064622ea03ac55900c500ee32c803b040a2cea038c21700a101be3e68767010e1e3200dc575071e033c0b780e7003500ce31385d707de0872009c0130e4500ae01582a100f21f7403b803309a601b420f831d0fb100ce03b802b054201e426587de805701d403884cb0056))) (q (ReplayFast.packedGroup 6 0xac55b80090a3e144428e8aab15722ad412380288007000c3ab400b800e003c00180010c42133c00280450b1a004400588c28023000c00488c4801f00040018898801703041f04005856a0b5c12480070016001415a82d70002003c02180d50d3a025c0ee8620801f001c005800500060f3c02280010c42133c0be800f000205f400183cf02fe011c593400f805603d2005c2b505a20b5c117800a800b0ad416882d7045e0014005c0070d560b2a002c455056a0b440228001007e002c00380a910521824000800f0856156402282b508aa193c30a82d105ae08bc00a80110026043c0024015800e185422a82b5008a00040b480bd0c6d004e16882d7045e02fc008810f01ee042406c401181c60aba006c04500061f72000c2370001002e04c8bec8013182400340018002001c21287ae8003001c00084030012109c0088425002600ac00684cf001500360038013001a109c0088053000218241758009084a1e0425e802b0fba03ec02e8103013500360038427002200ac000840300121094005c02f01721e02000c0070012109c008842500a60054000804b0b4a07740ed82ff001a15d42b782b30036002c0ea812d002e039c06e80610032170c36583730736007401d803d00561c940bf82030042066413f86fd14c1007600e8b1b00561c5a00ec0c302fe1e3c3c5879f026e1d7a00bc007002a0034212842700020044159800903ba0bfc0ed8013003a0b4c1f283e7021a0b5401585a50dd61d8401d823506e606bc00b83cf00e602cc296837b0eed0076003800d0ade109c008800100a61094025800b0d3a02c416586ca8037001c00a856300c5003600a800103ba0b5a000c007084e10940298001001a0f3c22880cb0b82004e00384250ead00360038427002210940064001800e109c00880090026014c00d80990001006e00384270022002400a8237099e0a7402984cb08020ffc00c8563084a166c00d81d30496091c302802305a215d42b780310736037c07a802b02fe00740af811f003d008e0038015046e0024265842700220064267829d193a006a00ec07b0b1e29c200dc83105a900560038009084e00442de8609057614dc29a8237002a060416a82ff06760b4c5e5829d0032034200ac007057614dc3048009084e0044212824b0036075c34e80150eae00ac01787dd01f6023458f401b800e006c2de8c9c8037001c11b82bb0a6a14dc30485bd0012109c00882d10ff615d4169833b00320a740bb400d803603d2004c00700120ad42de82ae8013001c22982b5084e20a4004806100e61a246074009800e20a415a8427084a0074004805b07a900260038427001a002407a401d803a014c13d8000803f282c50289e509ce27ba004c00902210076003800d08a6109c00884250a7a0b4c414869d003900360038453056a109c0088425001a16244148049003b08ec00dc02b0ead0036003800d084e109424c8829009202b400e8007084e004401580530069003600384cb00a6158c2b58453056a100c30683fd084e004441480010092007c00d800c80431c540cc872a803705bc00d81f0803f001c029856b08a60ad4201860d0002125c2b183fd084e004406481a910860392006c00d09dd007600e811500da285200ec1251431005605a8324801b036c0ef40079192000c4314005820a022a001c0050572000c16a4005809a001c01b802d008a1d740158015009a003c0068037005a08dc0038023000a03f400f801d0042028408d8a36804303f4085803308dd007e46b80450eba00ac129814300ce04ec0f680c500ea1e9407b819b116d005602a85e318a60254426400f800e01143f18237000e1d7401b800d00460114015800f104200b42268015008a00ac002882104a201c4333847d11420bac0804015800a115c2f188d711aa11dc1d283d90bce10e442584db069a03641ef83dd004e22da007c44d000e003446b8037005a011411b80230eba00ac002800f10960d0455c899f0026045c20b8000801f071c00287b500aa21342f181ed18a6019c06382b9027604fc1d58074801b011400387e3003e003c2268037005a011411b800700461d740158005004a03c42f385e30bd2101c2c58821002a008446a8481116e066c08e88a100fe199c46881390f6a03cc08f800c8043008445b4015800a113420b8039020e0052010c02101e2066c45080ab020e048a00fc00f000e20840038237006e013401680450eba00ac002801f08ad00e60158025114217a421e83f6806f000c02c402d800e1e22013c4171141008e001802305a9009607882688047011400180070046009c01287e2804f113402780810dda30d2012c023000e000c02c875d008a00ac002802505720b2c078823d046a09a42f18c53109a1ed43c482ab012a235c2798107058d009615c8005001e235c3da80691099008e003875d000601140158005004602c411b82d505721f8c3da884d0596019c00781ed11ad008e00380450fc608dc00380450eba00ac00182d500b2027c3da87891126021c5328023076e29b41d7851b14d5008e02c809f000a093401d819704da007e2f4843b0292056a00ec01f0f2d000e02280070fc6001c00e82490006091c12080450eba00ac0118279003a091c02280070eba00ac38381bd014a11841db812d01d6128a011c7b51042003c42688d718ee) (q (ReplayFast.packedGroup 1 0x40038003000a12a2000c001045900260008858800f109400340058852001a001c41f000d0006003800d001e000c07f800b09a600140228001022e) (ReplayFast.packedGroup 0 0x480050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21651 : (runProg 6 (evenMask 217) (s21651,get4 s21651 0) p21651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h35 h56 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s21651 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5463 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,Z6801,Z1077,Z1077⟩,(R u108 Z2175 108),Z3610⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5704 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1351,Z7041,Z1351,Z1351⟩,(R u121 Z2544 121),Z4100⟩,⟨⟨Z459,Z6092,Z459,Z459⟩,⟨Z1750,(R Z7310 u92 92),Z1750,Z1750⟩,Z2863,(R Z4716 u60 60)⟩,⟨⟨(R u1 Z817 1),Z6460,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1953,Z7810,Z1953,Z1953⟩,Z3321,(R (R (R Z5041 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5508 u60 60) u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1123,Z6857,Z1123,Z1123⟩,(R u108 Z2276 108),Z3708⟩,⟨⟨Z298,(R (R (R Z5788 u60 60) u63 63) u127 127),Z298,Z298⟩,⟨Z1397,Z7087,Z1397,Z1397⟩,Z2611,Z4328⟩,⟨⟨(R Z515 u3 3),Z6192,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R (R Z7452 u16 16) u80 80) u92 92),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,(R u56 Z2897 56),(R Z4794 u76 76)⟩,⟨⟨(R u84 Z894 84),Z6572,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u35 (R u7 Z1984 7) 35),Z3385,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z6909,Z1182,Z1182⟩,Z2347,Z3805⟩,⟨⟨Z334,(R Z5838 u48 48),Z334,Z334⟩,⟨Z1584,Z7161,Z1584,Z1584⟩,Z2669,(R Z4408 u93 93)⟩,⟨⟨Z612,Z6276,Z612,Z612⟩,⟨Z1860,Z7533,Z1860,Z1860⟩,(R u121 Z2961 121),(R (R Z4847 u60 60) u76 76)⟩,⟨⟨(R u84 Z945 84),Z6708,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2057,Z3491,(R Z5330 u93 93)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5649 u32 32) u63 63) u127 127),Z159,Z159⟩,⟨(R Z1282 u93 93),Z6966,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2432,(R Z4002 u76 76)⟩,⟨⟨(R u1 Z392 1),Z5980,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),(R Z7251 u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2748,Z4602⟩,⟨⟨Z695,Z6352,Z695,Z695⟩,⟨Z1908,(R Z7735 u92 92),Z1908,Z1908⟩,(R u121 Z3060 121),(R Z4930 u48 48)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z6756,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u121 Z2112 121),Z3547,(R (R Z5414 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5476,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6817,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2189,Z3642⟩,⟨⟨Z268,(R Z5723 u60 60),Z268,Z268⟩,⟨Z1365,Z7051,Z1365,Z1365⟩,(R u121 Z2551 121),Z4196⟩,⟨⟨Z476,Z6120,Z476,Z476⟩,⟨Z1757,(R (R (R Z7401 u16 16) u80 80) u92 92),Z1757,Z1757⟩,(R Z2874 u120 120),(R Z4736 u76 76)⟩,⟨⟨(R u65 Z847 65),Z6484,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1963,Z3328,(R (R (R Z5056 u60 60) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5528 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z6869,Z1128,Z1128⟩,(R u108 Z2285 108),Z3715⟩,⟨⟨(R u7 Z315 7),(R (R Z5800 u48 48) u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,Z7110,Z1461,Z1461⟩,(R u35 Z2623 35),(R Z4344 u48 48)⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z6216,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u35 Z1819 35),(R (R Z7465 u16 16) u80 80),(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u57 Z2947 57),(R Z4804 u76 76)⟩,⟨⟨(R u84 Z902 84),Z6596,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u35 (R u7 Z1995 7) 35),Z3422,(R Z5283 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1219 84),(R Z6922 u92 92),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u126 Z2384 126),Z3833⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z7192 u16 16) u80 80) u92 92),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2700,Z4472⟩,⟨⟨Z624,(R (R Z6300 u16 16) u80 80),Z624,Z624⟩,⟨(R u108 Z1864 108),(R Z7594 u92 92),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4853 u76 76)⟩,⟨⟨Z969,Z6726,Z969,Z969⟩,Z2069,Z3503,(R Z5348 u32 32)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z5670 u60 60),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6995 u92 92),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2453 u79 79) u127 127),(R Z4018 u76 76)⟩,⟨⟨(R u65 Z421 65),Z6012,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1706 u99 99),Z7266,(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2767,(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R Z701 u80 80),Z6404,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1918,(R Z7747 u92 92),Z1918,Z1918⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z6762,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u121 Z2121 121),Z3569,(R Z5423 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5487 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R Z6840 u92 92),Z1105,Z1105⟩,(R u108 Z2219 108),Z3651⟩,⟨⟨Z286,(R (R Z5746 u63 63) u127 127),Z286,Z286⟩,⟨Z1385,(R (R Z7068 u16 16) u80 80),Z1385,Z1385⟩,(R (R Z2582 u54 54) u58 58),(R Z4248 u60 60)⟩,⟨⟨Z486,Z6136,Z486,Z486⟩,⟨Z1761,(R (R Z7428 u16 16) u80 80),Z1761,Z1761⟩,(R u64 (R u56 Z2883 56) 64),(R (R Z4749 u60 60) u76 76)⟩,⟨⟨(R u65 Z854 65),Z6504,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1971,Z3355,Z5217⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5534 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1165 71),Z6876,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u108 (R Z2293 u76 76) 108),Z3763⟩,⟨⟨(R u71 Z321 71),Z5807,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1539 126),(R Z7129 u92 92),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2660 u99 99),(R Z4362 u60 60)⟩,⟨⟨Z549,Z6240,Z549,Z549⟩,⟨(R u35 Z1825 35),(R (R Z7477 u16 16) u80 80),(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u121 Z2953 121),(R (R Z4826 u32 32) u76 76)⟩,⟨⟨(R u84 Z906 84),Z6656,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u71 Z2013 71),Z3433,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5616 u32 32) u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z6936 u16 16) u80 80) u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2391 126),Z3868⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5862 u60 60) u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R Z7200 u16 16) u80 80),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,(R u84 Z2708 84),(R Z4506 u60 60)⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R (R Z6312 u16 16) u80 80) u92 92),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1885,Z7630,Z1885,Z1885⟩,Z3018,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1002 84),(R Z6738 u92 92),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z2079 u120 120),Z3521,Z5377⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5687 u48 48),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1336 u92 92),Z7011,(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2507,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z428 65),Z6040,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1726,Z7290,Z1726,Z1726⟩,(R u126 Z2803 126),(R (R (R Z4670 u48 48) u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),Z6420,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1922,(R Z7760 u92 92),Z1922,Z1922⟩,(R u126 Z3206 126),(R Z4975 u93 93)⟩,⟨⟨(R Z1046 u23 23),Z6777,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u121 Z2128 121),Z3575,(R Z5432 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5498 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,(R Z6846 u92 92),Z1115,Z1115⟩,(R u108 Z2270 108),Z3670⟩,⟨⟨Z294,(R (R (R Z5773 u48 48) u63 63) u127 127),Z294,Z294⟩,⟨(R Z1390 u92 92),(R (R Z7074 u16 16) u80 80),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2602,(R Z4306 u60 60)⟩,⟨⟨(R Z490 u76 76),Z6172,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u35 Z1768 35),(R (R (R Z7447 u16 16) u80 80) u92 92),(R u35 Z1768 35),(R u35 Z1768 35)⟩,(R u64 (R u56 Z2887 56) 64),(R Z4778 u76 76)⟩,⟨⟨Z882,Z6532,Z882,Z882⟩,Z1975,Z3375,(R (R (R Z5246 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5542 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1172 71),Z6895,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2342,Z3780⟩,⟨⟨(R u71 Z328 71),(R (R Z5827 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,(R Z7136 u92 92),Z1553,Z1553⟩,(R Z2664 u99 99),(R Z4388 u93 93)⟩,⟨⟨(R Z570 u44 44),(R Z6256 u92 92),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R Z1844 u44 44),Z7507,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u121 Z2957 121),(R Z4841 u76 76)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z6672,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,(R Z2024 u99 99),Z3446,Z5317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z5637 u32 32) u48 48) u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1270 121),(R Z6949 u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2425 u48 48) u63 63),(R Z3984 u76 76)⟩,⟨⟨(R u71 Z370 71),Z5956,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1659,Z7224,Z1659,Z1659⟩,Z2735,(R Z4562 u48 48)⟩,⟨⟨Z657,(R (R Z6332 u16 16) u80 80),Z657,Z657⟩,⟨Z1899,(R Z7651 u92 92),Z1899,Z1899⟩,(R u121 Z3047 121),(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1009 84),Z6747,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z2083,Z3531,(R (R Z5389 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5698,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,Z7026,Z1341,Z1341⟩,(R u121 Z2535 121),(R Z4068 u93 93)⟩,⟨⟨Z440,Z6060,Z440,Z440⟩,⟨Z1743,(R (R (R Z7297 u16 16) u80 80) u92 92),Z1743,Z1743⟩,(R u126 Z2816 126),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z6444,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1928,Z7771,Z1928,Z1928⟩,(R (R u126 Z3210 126) u128 128),Z5016⟩,⟨⟨(R Z1073 u93 93),(R (R Z6787 u16 16) u80 80),(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R (R Z2161 u46 46) u58 58),Z3591,(R (R Z5453 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5468,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,Z6810,Z1079,Z1079⟩,(R u108 Z2177 108),Z3611⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5707 u60 60) u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,(R Z7043 u92 92),Z1358,Z1358⟩,(R u121 Z2547 121),Z4108⟩,⟨⟨Z460,Z6100,Z460,Z460⟩,⟨Z1752,(R Z7333 u92 92),Z1752,Z1752⟩,Z2864,(R (R Z4720 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6464,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,Z7846,Z1954,Z1954⟩,Z3322,Z5042⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5521 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,Z6858,Z1124,Z1124⟩,(R u108 Z2279 108),Z3710⟩,⟨⟨(R u7 Z302 7),(R Z5794 u60 60),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z7097 u92 92),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,Z2612,Z4332⟩,⟨⟨(R Z519 u3 3),Z6200,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R (R Z7455 u16 16) u80 80),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,(R u64 (R u56 Z2898 56) 64),(R (R Z4797 u60 60) u76 76)⟩,⟨⟨Z897,Z6580,Z897,Z897⟩,(R u7 Z1986 7),Z3386,(R Z5270 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5561 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z6911,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,(R u126 Z2377 126),Z3806⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5842 u48 48) u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1600 u79 79) u93 93),Z7172,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R u56 Z2672 56),(R (R Z4416 u60 60) u93 93)⟩,⟨⟨Z615,Z6284,Z615,Z615⟩,⟨(R u108 Z1861 108),Z7541,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u121 Z2962 121),(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z948 84),Z6712,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2058,Z3498,(R Z5340 u32 32)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R (R (R Z5652 u32 32) u60 60) u63 63) u127 127),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1288,(R Z6972 u92 92),Z1288,Z1288⟩,Z2438,(R Z4004 u76 76)⟩,⟨⟨(R u1 Z398 1),Z5984,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),(R Z7252 u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2758,Z4603⟩,⟨⟨Z696,Z6368,Z696,Z696⟩,⟨Z1909,(R Z7739 u92 92),Z1909,Z1909⟩,(R u108 Z3105 108),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u84 Z1019 84),Z6758,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u121 Z2115 121),Z3563,(R (R (R Z5417 u60 60) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5479 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6824,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u35 Z2207 35),Z3644⟩,⟨⟨Z269,(R (R Z5731 u63 63) u127 127),Z269,Z269⟩,⟨Z1378,Z7052,Z1378,Z1378⟩,Z2556,Z4216⟩,⟨⟨Z483,Z6124,Z483,Z483⟩,⟨Z1758,(R (R Z7405 u16 16) u80 80),Z1758,Z1758⟩,(R (R Z2875 u120 120) u127 127),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u65 Z849 65),Z6488,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1965,Z3337,Z5197⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5530 u60 60) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),Z6872,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u108 (R Z2290 u76 76) 108),Z3716⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R (R Z5801 u48 48) u63 63) u127 127),(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7118 u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u35 Z2629 35),Z4348⟩,⟨⟨(R Z543 u76 76),Z6224,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u35 Z1821 35),(R (R Z7466 u16 16) u80 80),(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4807 u76 76)⟩,⟨⟨(R u84 Z903 84),Z6612,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u35 (R u7 Z1996 7) 35),Z3425,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1225 84),Z6924,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u126 Z2386 126),Z3854⟩,⟨⟨(R u7 Z341 7),(R Z5855 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z7194 u16 16) u80 80),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u84 Z2701 84),Z4478⟩,⟨⟨Z625,(R (R Z6304 u16 16) u80 80),Z625,Z625⟩,⟨(R Z1867 u99 99),(R Z7595 u92 92),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4862 u76 76)⟩,⟨⟨(R u84 Z997 84),Z6731,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2071,Z3505,(R (R Z5362 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5671 u63 63) u127 127),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6996 u92 92),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u108 Z2485 108),(R (R Z4022 u48 48) u76 76)⟩,⟨⟨(R u65 Z422 65),Z6020,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,Z7267,Z1712,Z1712⟩,Z2769,(R Z4650 u48 48)⟩,⟨⟨(R Z702 u80 80),Z6408,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1919,(R Z7754 u92 92),Z1919,Z1919⟩,(R u126 Z3197 126),(R Z4968 u93 93)⟩,⟨⟨Z1023,Z6763,Z1023,Z1023⟩,(R u121 Z2123 121),Z3570,(R Z5427 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5489 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,(R Z6842 u92 92),Z1107,Z1107⟩,(R u108 Z2222 108),Z3653⟩,⟨⟨Z288,(R (R (R Z5752 u60 60) u63 63) u127 127),Z288,Z288⟩,⟨Z1386,(R (R Z7070 u16 16) u80 80),Z1386,Z1386⟩,(R (R Z2585 u54 54) u58 58),Z4276⟩,⟨⟨(R Z487 u76 76),Z6148,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1762,(R (R (R Z7434 u16 16) u80 80) u92 92),Z1762,Z1762⟩,(R u56 Z2884 56),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6512,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1972,Z3357,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5537 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1167 71),Z6881,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 (R Z2294 u76 76) 108),Z3775⟩,⟨⟨(R u71 Z322 71),(R (R Z5810 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1541 126),(R Z7131 u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2661,(R Z4364 u60 60)⟩,⟨⟨Z554,Z6244,Z554,Z554⟩,⟨(R u35 Z1828 35),(R (R Z7478 u16 16) u80 80),(R u35 Z1828 35),(R u35 Z1828 35)⟩,(R u121 Z2954 121),(R (R (R (R Z4837 u32 32) u63 63) u76 76) u127 127)⟩,⟨⟨Z909,Z6664,Z909,Z909⟩,(R u71 Z2018 71),Z3437,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5624 u32 32) u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1242 57),(R (R Z6937 u16 16) u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2393 126),Z3875⟩,⟨⟨(R u71 Z364 71),(R (R Z5865 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1656 u80 80) u128 128),Z7203,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u84 Z2712 84),(R Z4508 u60 60)⟩,⟨⟨(R Z650 u93 93),(R (R Z6316 u16 16) u80 80),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1888,Z7631,Z1888,Z1888⟩,(R u57 Z3033 57),(R (R (R Z4875 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1003 84),Z6740,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R Z2080 u120 120),Z3522,(R Z5380 u60 60)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5692 u48 48) u63 63) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1337 u92 92),Z7022,(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u57 Z2509 57),Z4056⟩,⟨⟨(R u65 Z430 65),(R (R Z6044 u16 16) u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1729,(R (R Z7293 u16 16) u80 80),Z1729,Z1729⟩,(R u126 Z2806 126),(R (R (R Z4672 u48 48) u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6428,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1923,(R Z7761 u92 92),Z1923,Z1923⟩,(R u126 Z3207 126),Z4997⟩,⟨⟨(R Z1047 u23 23),(R (R Z6780 u16 16) u80 80),(R Z1047 u23 23),(R Z1047 u23 23)⟩,Z2131,Z3581,(R Z5434 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5499,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,Z6848,Z1116,Z1116⟩,(R u108 Z2271 108),Z3689⟩,⟨⟨Z295,(R Z5777 u60 60),Z295,Z295⟩,⟨(R Z1391 u92 92),(R (R Z7076 u16 16) u80 80),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2607,(R Z4308 u60 60)⟩,⟨⟨(R Z492 u76 76),(R (R Z6176 u16 16) u80 80),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u35 Z1771 35),(R (R (R Z7448 u16 16) u80 80) u92 92),(R u35 Z1771 35),(R u35 Z1771 35)⟩,(R u56 Z2888 56),(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R Z885 u20 20),(R Z6536 u92 92),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1976,Z3378,(R Z5256 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5544 u48 48) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1174 71),Z6903,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2344,Z3782⟩,⟨⟨(R u71 Z329 71),(R (R Z5831 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1574 u23 23) u32 32),Z7146,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,(R Z2665 u99 99),(R Z4390 u93 93)⟩,⟨⟨Z599,Z6260,Z599,Z599⟩,⟨Z1857,(R Z7512 u92 92),Z1857,Z1857⟩,(R u121 Z2958 121),(R (R Z4842 u48 48) u76 76)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z6680,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,Z2030,Z3447,Z5318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5642 u32 32) u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1271 121),Z6953,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2427 u63 63),(R Z3988 u76 76)⟩,⟨⟨(R Z386 u80 80),Z5968,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z7227,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,(R (R Z2740 u54 54) u61 61),Z4570⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z6340 u16 16) u80 80),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1900,Z7687,Z1900,Z1900⟩,(R u121 Z3048 121),(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1012 84),(R (R Z6749 u16 16) u80 80),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u57 Z2086 57),Z3534,(R (R Z5396 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5700 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1346,Z7037,Z1346,Z1346⟩,(R u121 Z2538 121),Z4076⟩,⟨⟨Z452,Z6068,Z452,Z452⟩,⟨Z1744,(R (R Z7298 u16 16) u80 80),Z1744,Z1744⟩,(R u126 Z2818 126),Z4696⟩,⟨⟨(R u7 Z725 7),Z6448,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1931,Z7782,Z1931,Z1931⟩,Z3317,(R Z5019 u60 60)⟩,⟨⟨(R Z1074 u93 93),(R (R Z6788 u16 16) u80 80),(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3593,Z5455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5472 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,Z6813,Z1082,Z1082⟩,Z2180,Z3613⟩,⟨⟨Z247,(R Z5715 u60 60),Z247,Z247⟩,⟨Z1363,Z7045,Z1363,Z1363⟩,(R u121 Z2548 121),(R Z4116 u60 60)⟩,⟨⟨Z472,Z6104,Z472,Z472⟩,⟨Z1755,Z7342,Z1755,Z1755⟩,(R (R Z2872 u120 120) u127 127),(R (R (R Z4730 u60 60) u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6472,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z7848,Z1957,Z1957⟩,Z3325,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5522 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,Z6860,Z1125,Z1125⟩,(R u108 Z2280 108),Z3712⟩,⟨⟨(R u7 Z304 7),(R (R Z5795 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1419 u20 20) u32 32) u60 60),Z7099,(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z1419 u20 20) u32 32) u60 60)⟩,Z2613,Z4340⟩,⟨⟨Z535,Z6210,Z535,Z535⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R Z7462 u16 16) u80 80),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,(R u57 Z2945 57),(R (R (R Z4798 u63 63) u76 76) u127 127)⟩,⟨⟨Z899,Z6584,Z899,Z899⟩,(R u35 (R u7 Z1990 7) 35),Z3388,(R Z5275 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1209 84),Z6912,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u126 Z2380 126),Z3823⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5846 u48 48) u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z7173 u16 16) u80 80),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u56 Z2678 56),(R (R Z4464 u32 32) u60 60)⟩,⟨⟨Z620,Z6292,Z620,Z620⟩,⟨(R u108 Z1862 108),(R Z7568 u92 92),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2963 121),(R Z4849 u76 76)⟩,⟨⟨(R u84 Z950 84),Z6723,(R u84 Z950 84),(R u84 Z950 84)⟩,Z2061,Z3500,(R Z5343 u32 32)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z5656 u48 48),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1302,(R Z6982 u92 92),Z1302,Z1302⟩,(R (R Z2451 u79 79) u127 127),(R Z4012 u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z5992 u92 92),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1695 65),(R Z7255 u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2764,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R Z699 u80 80),Z6392,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1911,(R Z7742 u92 92),Z1911,Z1911⟩,(R (R Z3119 u92 92) u128 128),Z4947⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z6759,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u121 Z2117 121),Z3564,(R (R Z5418 u32 32) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5480 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6828,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R Z2212 u44 44),Z3645⟩,⟨⟨Z270,(R Z5741 u60 60),Z270,Z270⟩,⟨Z1379,(R Z7058 u92 92),Z1379,Z1379⟩,Z2560,Z4220⟩,⟨⟨Z484,Z6128,Z484,Z484⟩,⟨Z1759,(R (R (R Z7413 u16 16) u80 80) u92 92),Z1759,Z1759⟩,(R (R Z2876 u120 120) u127 127),(R Z4745 u76 76)⟩,⟨⟨(R u65 Z851 65),Z6492,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1966,Z3351,(R Z5206 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),Z6873,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u108 (R Z2291 u76 76) 108),Z3754⟩,⟨⟨(R u71 Z318 71),(R Z5805 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7120,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u35 Z2632 35),Z4350⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z6232,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u35 Z1822 35),(R (R Z7474 u16 16) u80 80),(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u121 Z2950 121),(R Z4808 u76 76)⟩,⟨⟨(R u84 Z904 84),Z6620,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2007 71),Z3427,(R Z5293 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5586 u60 60) u63 63) u93 93) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1232 u120 120),(R (R Z6932 u16 16) u80 80),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u126 Z2388 126),Z3861⟩,⟨⟨(R u7 Z344 7),(R (R Z5856 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1634,(R (R Z7196 u16 16) u80 80),Z1634,Z1634⟩,(R u84 Z2702 84),(R Z4486 u48 48)⟩,⟨⟨Z632,(R (R Z6308 u16 16) u80 80),Z632,Z632⟩,⟨Z1871,(R Z7596 u92 92),Z1871,Z1871⟩,(R u126 (R u121 Z2997 121) 126),(R Z4863 u76 76)⟩,⟨⟨(R u84 Z999 84),Z6732,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2074,Z3517,(R Z5371 u60 60)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5679 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7000 u92 92),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u108 Z2491 108),(R (R Z4042 u60 60) u76 76)⟩,⟨⟨(R u65 Z424 65),Z6028,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1723,Z7278,Z1723,Z1723⟩,Z2770,(R Z4654 u48 48)⟩,⟨⟨Z703,(R Z6412 u92 92),Z703,Z703⟩,⟨Z1920,(R Z7757 u92 92),Z1920,Z1920⟩,(R u126 Z3198 126),(R Z4969 u93 93)⟩,⟨⟨Z1032,(R (R Z6764 u16 16) u80 80),Z1032,Z1032⟩,(R u121 Z2125 121),Z3572,(R (R Z5429 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5493 u48 48) u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R Z6843 u92 92),Z1108,Z1108⟩,(R Z2241 u99 99),Z3663⟩,⟨⟨Z291,(R (R Z5767 u63 63) u127 127),Z291,Z291⟩,⟨(R Z1388 u92 92),(R (R (R Z7072 u16 16) u80 80) u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2586 u54 54) u58 58),Z4278⟩,⟨⟨(R Z488 u76 76),Z6152,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1763,(R (R Z7438 u16 16) u80 80),Z1763,Z1763⟩,(R u56 Z2885 56),(R Z4769 u76 76)⟩,⟨⟨Z859,Z6516,Z859,Z859⟩,Z1973,Z3372,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5540 u60 60) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1169 71),Z6883,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2295,Z3776⟩,⟨⟨(R u71 Z325 71),(R (R Z5813 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1542 126),(R Z7132 u92 92),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2662 u99 99),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z560,Z6248,Z560,Z560⟩,⟨Z1831,(R Z7491 u92 92),Z1831,Z1831⟩,(R u121 Z2955 121),(R Z4838 u76 76)⟩,⟨⟨Z910,Z6666,Z910,Z910⟩,(R u71 Z2019 71),Z3443,(R (R (R Z5312 u60 60) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5631 u32 32) u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1248 57),(R (R Z6938 u16 16) u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2394 126),Z3881⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5868 u60 60) u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z7204,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,(R Z2713 u120 120),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z6326 u16 16) u80 80),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1893,(R Z7633 u92 92),Z1893,Z1893⟩,(R u57 Z3034 57),(R (R (R Z4882 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1006 84),Z6743,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R Z2081 u120 120),Z3524,(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5696 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1339,Z7024,Z1339,Z1339⟩,(R u57 Z2512 57),Z4060⟩,⟨⟨(R u65 Z431 65),Z6052,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1739,(R (R Z7294 u16 16) u80 80),Z1739,Z1739⟩,(R u126 Z2807 126),(R Z4688 u60 60)⟩,⟨⟨(R u7 Z720 7),Z6432,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,(R Z7766 u92 92),Z1924,Z1924⟩,(R u126 Z3208 126),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R Z1049 u23 23),(R (R (R Z6783 u16 16) u80 80) u92 92),(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3585,(R Z5438 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5502 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,Z6850,Z1118,Z1118⟩,(R u108 Z2273 108),Z3691⟩,⟨⟨Z296,(R (R Z5782 u63 63) u127 127),Z296,Z296⟩,⟨(R Z1392 u92 92),(R (R Z7079 u16 16) u80 80),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2608,(R Z4316 u93 93)⟩,⟨⟨Z503,Z6184,Z503,Z503⟩,⟨(R u35 Z1773 35),(R (R (R Z7450 u16 16) u80 80) u92 92),(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u64 (R u56 Z2895 56) 64),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z891 84),(R Z6548 u92 92),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1977,Z3382,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5546 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),Z6905,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2345,Z3783⟩,⟨⟨(R u71 Z332 71),(R (R Z5834 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1577 u23 23) u32 32) u63 63),Z7147,(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R (R Z1577 u23 23) u32 32) u63 63)⟩,Z2666,(R (R Z4396 u48 48) u93 93)⟩,⟨⟨Z603,Z6264,Z603,Z603⟩,⟨(R u108 Z1858 108),Z7517,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u121 Z2959 121),(R Z4843 u76 76)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z6684,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,(R u56 Z2042 56),Z3456,Z5321⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5646 u32 32) u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),Z6954,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2428,(R Z3992 u76 76)⟩,⟨⟨Z387,(R (R Z5972 u16 16) u80 80),Z387,Z387⟩,⟨(R u1 Z1666 1),(R Z7228 u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z683,(R (R Z6344 u16 16) u80 80),Z683,Z683⟩,⟨Z1903,(R Z7689 u92 92),Z1903,Z1903⟩,(R u121 Z3058 121),(R (R (R (R Z4903 u60 60) u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1015 84),Z6752,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u57 Z2089 57),Z3545,(R (R (R Z5402 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5701 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1347,(R (R Z7038 u16 16) u80 80),Z1347,Z1347⟩,(R u121 Z2541 121),Z4084⟩,⟨⟨Z453,Z6080,Z453,Z453⟩,⟨Z1746,(R (R Z7299 u16 16) u80 80),Z1746,Z1746⟩,(R Z2821 u120 120),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z811,Z6452,Z811,Z811⟩,⟨Z1937,Z7785,Z1937,Z1937⟩,Z3318,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R Z1075 u93 93),(R (R Z6791 u16 16) u80 80),(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u108 Z2164 108),Z3594,Z5459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5473,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,Z6815,Z1088,Z1088⟩,Z2187,Z3620⟩,⟨⟨Z267,Z5717,Z267,Z267⟩,⟨Z1364,Z7048,Z1364,Z1364⟩,(R u121 Z2550 121),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z473,(R (R Z6112 u16 16) u80 80),Z473,Z473⟩,⟨Z1756,(R Z7360 u92 92),Z1756,Z1756⟩,(R (R Z2873 u120 120) u127 127),(R (R (R Z4732 u60 60) u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z6476,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1962,Z7852,Z1962,Z1962⟩,Z3326,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5525 u48 48) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,Z6861,Z1126,Z1126⟩,(R u108 Z2282 108),Z3713⟩,⟨⟨(R u7 Z306 7),(R Z5796 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1420 u20 20) u32 32) u60 60),(R Z7108 u92 92),(R (R (R Z1420 u20 20) u32 32) u60 60),(R (R (R Z1420 u20 20) u32 32) u60 60)⟩,(R u35 Z2619 35),(R Z4342 u48 48)⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z6212,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1818,(R (R Z7463 u16 16) u80 80),Z1818,Z1818⟩,(R u57 Z2946 57),(R Z4802 u76 76)⟩,⟨⟨(R u84 Z901 84),Z6592,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1992 7),Z3390,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5577 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1213 84),Z6920,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u126 Z2382 126),Z3830⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5849 u48 48) u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z7189 u16 16) u80 80),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u84 Z2696 84),(R (R (R Z4468 u32 32) u63 63) u127 127)⟩,⟨⟨Z623,(R (R Z6296 u16 16) u80 80),Z623,Z623⟩,⟨Z1863,(R Z7589 u92 92),Z1863,Z1863⟩,(R u121 Z2964 121),(R (R Z4852 u48 48) u76 76)⟩,⟨⟨(R u84 Z952 84),Z6725,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2067,Z3501,(R Z5347 u32 32)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z5661 u60 60),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6993 u92 92),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R Z2452 u79 79) u127 127),(R Z4014 u76 76)⟩,⟨⟨(R u65 Z418 65),Z6008,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),(R Z7256 u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2766,(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R Z700 u80 80),Z6400,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1914,(R Z7743 u92 92),Z1914,Z1914⟩,(R u126 (R u121 Z3155 121) 126),(R Z4950 u60 60)⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z6761,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u121 Z2119 121),Z3568,(R Z5420 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5483,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1103,(R Z6829 u92 92),Z1103,Z1103⟩,(R u108 Z2216 108),Z3649⟩,⟨⟨Z271,(R Z5745 u60 60),Z271,Z271⟩,⟨Z1384,Z7067,Z1384,Z1384⟩,(R (R Z2581 u54 54) u58 58),Z4240⟩,⟨⟨Z485,(R Z6132 u92 92),Z485,Z485⟩,⟨Z1760,(R (R Z7417 u16 16) u80 80),Z1760,Z1760⟩,(R Z2877 u127 127),(R Z4746 u76 76)⟩,⟨⟨(R u65 Z853 65),Z6500,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1969,Z3353,Z5211⟩⟩,⟨⟨⟨Z35,(R Z5533 u93 93),Z35,Z35⟩,⟨(R u71 Z1163 71),Z6875,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u108 (R Z2292 u76 76) 108),Z3756⟩,⟨⟨(R u71 Z319 71),(R (R Z5806 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7128 u92 92),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2646,Z4356⟩,⟨⟨Z548,(R (R Z6236 u16 16) u80 80),Z548,Z548⟩,⟨(R u35 Z1824 35),(R (R Z7476 u16 16) u80 80),(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R u121 Z2951 121),(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R u84 Z905 84),Z6628,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u71 Z2012 71),Z3428,(R (R (R Z5297 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5597 u32 32) u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R (R Z6934 u16 16) u80 80),Z1235,Z1235⟩,(R u126 Z2390 126),Z3866⟩,⟨⟨(R u71 Z361 71),(R (R Z5859 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z7197 u16 16) u80 80),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,(R u84 Z2707 84),Z4494⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z6310 u16 16) u80 80) u92 92),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1879,Z7607,Z1879,Z1879⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4866 u60 60) u76 76)⟩,⟨⟨(R u84 Z1000 84),(R (R Z6733 u16 16) u80 80),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z2077 u120 120),Z3519,(R (R Z5372 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5686 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1322,Z7003,Z1322,Z1322⟩,(R (R Z2504 u80 80) u128 128),(R (R Z4044 u60 60) u76 76)⟩,⟨⟨(R u65 Z427 65),Z6036,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1724,Z7284,Z1724,Z1724⟩,Z2771,(R (R Z4666 u48 48) u60 60)⟩,⟨⟨(R Z704 u80 80),Z6416,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1921,(R Z7758 u92 92),Z1921,Z1921⟩,(R u126 Z3199 126),(R Z4971 u93 93)⟩,⟨⟨(R Z1044 u23 23),Z6774,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u121 Z2126 121),Z3574,(R Z5431 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5494,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R Z6845 u92 92),Z1114,Z1114⟩,(R u108 Z2269 108),Z3665⟩,⟨⟨Z293,(R Z5768 u48 48),Z293,Z293⟩,⟨(R Z1389 u92 92),(R (R Z7073 u16 16) u80 80),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2598,Z4294⟩,⟨⟨(R Z489 u76 76),Z6168,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1764,(R (R (R Z7445 u16 16) u80 80) u92 92),Z1764,Z1764⟩,(R u64 (R u56 Z2886 56) 64),(R (R Z4777 u48 48) u76 76)⟩,⟨⟨Z864,Z6524,Z864,Z864⟩,Z1974,Z3373,(R (R Z5233 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),(R (R Z6886 u16 16) u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2310,Z3778⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5816 u60 60) u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1545 126),(R Z7135 u92 92),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2663 u99 99),(R Z4384 u93 93)⟩,⟨⟨(R (R Z569 u16 16) u44 44),Z6252,(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨Z1837,(R Z7502 u92 92),Z1837,Z1837⟩,(R u121 Z2956 121),(R Z4839 u76 76)⟩,⟨⟨Z915,Z6668,Z915,Z915⟩,(R u71 Z2023 71),Z3445,Z5315⟩⟩,⟨⟨⟨Z87,(R (R Z5632 u32 32) u48 48),Z87,Z87⟩,⟨(R u121 Z1265 121),(R (R Z6940 u16 16) u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2401,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5871 u60 60) u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z7219,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,Z2719,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z652,(R (R Z6328 u16 16) u80 80),Z652,Z652⟩,⟨Z1897,(R Z7650 u92 92),Z1897,Z1897⟩,(R u121 Z3046 121),(R (R (R (R Z4888 u48 48) u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1008 84),Z6745,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z2082 u120 120),Z3527,(R Z5388 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5697 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1340 u92 92),Z7025,(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u57 Z2518 57),Z4064⟩,⟨⟨Z436,Z6056,Z436,Z436⟩,⟨Z1741,(R (R Z7295 u16 16) u80 80),Z1741,Z1741⟩,(R u126 Z2815 126),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z6440,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1925,(R Z7768 u92 92),Z1925,Z1925⟩,(R u126 Z3209 126),(R Z5005 u48 48)⟩,⟨⟨(R Z1070 u93 93),(R (R Z6785 u16 16) u80 80),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3589,(R Z5452 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5505 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1121,Z6851,Z1121,Z1121⟩,(R u108 Z2274 108),Z3707⟩,⟨⟨Z297,(R (R Z5785 u63 63) u127 127),Z297,Z297⟩,⟨Z1393,(R Z7085 u92 92),Z1393,Z1393⟩,Z2610,Z4322⟩,⟨⟨(R Z514 u3 3),Z6188,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R (R (R Z7451 u16 16) u80 80) u92 92),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,(R u64 (R u56 Z2896 56) 64),(R (R Z4785 u76 76) u93 93)⟩,⟨⟨(R u84 Z892 84),(R Z6568 u92 92),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u7 Z1981 7),Z3384,Z5259⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5549 u60 60) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1177,Z6906,Z1177,Z1177⟩,Z2346,Z3801⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z5837 u60 60) u63 63) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1579 u23 23) u63 63),Z7158,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,(R u56 Z2667 56),(R Z4402 u93 93)⟩,⟨⟨Z609,Z6272,Z609,Z609⟩,⟨(R u108 Z1859 108),(R Z7530 u92 92),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2960 121),(R Z4845 u76 76)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z6688,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,(R Z2052 u48 48),Z3488,Z5322⟩⟩,⟨⟨⟨Z141,(R (R Z5648 u32 32) u60 60),Z141,Z141⟩,⟨(R u121 Z1277 121),(R Z6961 u92 92),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2429,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u1 Z389 1),Z5976,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z7249 u92 92),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,Z2746,(R Z4594 u48 48)⟩,⟨⟨Z684,(R (R Z6348 u16 16) u80 80),Z684,Z684⟩,⟨Z1905,Z7707,Z1905,Z1905⟩,(R u121 Z3059 121),Z4926⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z6754 u92 92),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u57 Z2095 57),Z3546,(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5703 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1349,Z7040,Z1349,Z1349⟩,(R u121 Z2542 121),Z4088⟩,⟨⟨Z456,Z6084,Z456,Z456⟩,⟨Z1749,(R (R Z7301 u16 16) u80 80),Z1749,Z1749⟩,(R u56 Z2826 56),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z6456 u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,Z7806,Z1951,Z1951⟩,Z3319,(R Z5027 u60 60)⟩,⟨⟨Z1076,Z6798,Z1076,Z1076⟩,(R u108 Z2166 108),Z3609,(R Z5462 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21651 ok21651)
