import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s26520 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7379562404179991855128) (lf 155653) (lf 155653)) (node (lf 62126769446929) (lf 900818886352912436) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106603545) (lf 9150639008433912496192) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 137999715909668) (lf 3244301) (lf 3244301))) (node (node (lf 647215) (lf 9150666008041444212760) (lf 647215) (lf 647215)) (node (lf 16711688377) (lf 1080963973643714614) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 1053962166686400588) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 1130534361507938372) (lf 3375425) (lf 3375425))) (node (node (lf 1946378261) (lf 85770363306012) (lf 1946378261) (lf 1946378261)) (node (lf 97926090784102505085681668) (lf 1035927978309894198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177901) (lf 8412724221582542372950) (lf 16175177901) (lf 16175177901)) (node (lf 3539315) (lf 882806691967041556) (lf 3539315) (lf 3539315))) (node (node (lf 126456052375714) (lf 8412580083304722071596) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388872717) (lf 1080992560946430010) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 1130494775062216712) (lf 8523800679) (lf 8523800679)) (node (lf 126450682986507) (lf 107764488110142) (lf 126450682986507) (lf 126450682986507)))) (node (node (node (lf 872488965) (lf 8412616101106624823320) (lf 872488965) (lf 872488965)) (node (lf 3691405331) (lf 900818887158333492) (lf 3691405331) (lf 3691405331)) (node (lf 66526426767385) (lf 981894675970031688) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277079) (lf 1103490771766001706) (lf 3277079) (lf 3277079))) (node (node (lf 29138736029715) (lf 8412526031313100505116) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738356244527) (lf 900819986669961270) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369543845) (lf 1080990361923141708) (lf 15369543845) (lf 15369543845)) (node (lf 3424585) (lf 134706147213406) (lf 3424585) (lf 3424585))) (node (node (lf 1335331) (lf 8265123215508996046876) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 105561572507706) (lf 118210990497987) (lf 118210990497987)) (node (lf 131957436268774) (lf 8412724223781565628506) (lf 131957436268774) (lf 131957436268774)) (node (lf 3473791) (lf 12348538902) (lf 3473791) (lf 3473791))) (node (node (lf 1450121) (lf 963864884029259820) (lf 1450121) (lf 1450121)) (node (lf 62128917192781) (lf 105558754033728) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161176) (lf 1130534357481406472) (lf 206716307161176) (lf 206716307161176)) (node (lf 8412417942723020161048) (lf 936856480001851454) (lf 8412417942723020161048) (lf 8412417942723020161048)))) (node (node (node (lf 13221601413) (lf 1008889885857841176) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424759972) (lf 1008905279020630068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 745549) (lf 8486511190180933402696) (lf 745549) (lf 745549)) (node (lf 3227943) (lf 134701986283568) (lf 3227943) (lf 3227943))) (node (node (lf 99516339626117) (lf 819740902544556060) (lf 99516339626117) (lf 99516339626117)) (node (lf 21475369008) (lf 100064014467126) (lf 21475369008) (lf 21475369008)) (node (lf 16711999717) (lf 117656200593492) (lf 16711999717) (lf 16711999717)) (node (lf 3359063) (lf 936823494652968968) (lf 3359063) (lf 3359063))) (node (node (lf 55528894275619) (lf 7379508371979579588652) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 8456339514) (lf 48933703852101) (lf 48933703852101)) (node (lf 17248952529) (lf 8855473106447699329120) (lf 17248952529) (lf 17248952529)) (node (lf 98961684070411) (lf 882795691482005540) (lf 98961684070411) (lf 98961684070411))) (node (node (lf 26941055131685) (lf 8265105209906579554348) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 1080969471202066496) (lf 6107586579) (lf 6107586579)) (node (lf 69826975227967) (lf 138000118136854) (lf 69826975227967) (lf 69826975227967)) (node (lf 6715425574329711493144) (lf 108857960104006) (lf 6715425574329711493144) (lf 6715425574329711493144)))) (node (node (node (lf 13490135177) (lf 981868290106933272) (lf 13490135177) (lf 13490135177)) (node (lf 135252279746726) (lf 1008905281033994292) (lf 135252279746726) (lf 135252279746726)) (node (lf 1843297) (lf 126450682986572) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 138004682702958) (lf 3424565) (lf 3424565))) (node (node (lf 48929945346069) (lf 900805692481929244) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624729795) (lf 8412697182392592056374) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 1080989262411497556) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 666609716570521612) (lf 3424615) (lf 3424615))) (node (node (lf 15369347237) (lf 819749698637578284) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 1053962166686400570) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 9150639029324633423974) (lf 2023635) (lf 2023635)) (node (lf 105558753935367) (lf 1071947978161766438) (lf 105558753935367) (lf 105558753935367))) (node (node (lf 8707709976289488437388) (lf 9150620983040286703660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 8412724209487914467392) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 138001863180314) (lf 3227907) (lf 3227907)) (lf 7896026202248525037592)))) (node (node (node (node (lf 286739) (lf 8043645190834743672856) (lf 286739) (lf 286739)) (node (lf 11216124835161333678096) (lf 98964502691892) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882121) (lf 1116998269160849472) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 134702523793446) (lf 3211535) (lf 3211535))) (node (node (lf 5435957261) (lf 6715389547731715719196) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629418) (lf 864791189114060854) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 1026943867054456908) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 134703462727750) (lf 3522881) (lf 3522881))) (node (node (lf 12684861581) (lf 1026906483659014172) (lf 12684861581) (lf 12684861581)) (node (lf 1026930679425286276) (lf 1116992771602710582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929895) (lf 1008923972731666518) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424633) (lf 1071957876316946452) (lf 3424633) (lf 3424633))) (node (node (lf 1368229) (lf 9150449846254446313516) (lf 1368229) (lf 1368229)) (node (lf 6376005711) (lf 131949851967546) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 138001058430984) (lf 7986798647) (lf 7986798647)) (node (lf 1026943867054456839) (lf 891820490707484740) (lf 1026943867054456839) (lf 1026943867054456839)))) (node (node (node (lf 1409392645) (lf 900803496814116888) (lf 1409392645) (lf 1409392645)) (node (lf 12282388643) (lf 98961684267060) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1053952271081701448) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 138000118513706) (lf 3162395) (lf 3162395))) (node (node (lf 29139004497941) (lf 9150395794262824747036) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956079) (lf 8486403093894271664182) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029808136231) (lf 1117021358502264908) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 101164196741128) (lf 3342667) (lf 3342667))) (node (node (lf 2886000675) (lf 9150566931048665137180) (lf 2886000675) (lf 2886000675)) (node (lf 117661167575234) (lf 1035937872303685690) (lf 117661167575234) (lf 117661167575234)) (node (lf 16040935654) (lf 8855464095949909688410) (lf 16040935654) (lf 16040935654)) (node (lf 83568521052171) (lf 108857557303318) (lf 83568521052171) (lf 83568521052171))) (node (node (lf 58827831877675) (lf 1035922479140929580) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461298487312) (lf 1026926274868248640) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056427) (lf 1130496974353940492) (lf 2056427) (lf 2056427)) (node (lf 9150287705672744402968) (lf 108857557303358) (lf 9150287705672744402968) (lf 9150287705672744402968)))) (node (node (node (lf 7231862348606289805445) (lf 1080947480969510936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9002857885867424645268) (lf 1080962874132299828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794653) (lf 9150611991234194735176) (lf 794653) (lf 794653)) (node (lf 3162411) (lf 16443179070) (lf 3162411) (lf 3162411))) (node (node (lf 810733704834072708) (lf 85767544586268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1153027620096901296) (lf 1026920777310175286) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1974503) (lf 1053962166686400596) (lf 1974503) (lf 1974503)) (node (lf 3277151) (lf 7674728314962298044424) (lf 3277151) (lf 3277151))) (node (node (lf 55528894275589) (lf 8855247897879028072492) (lf 55528894275589) (lf 55528894275589)) (node (lf 12101460473106039095364) (lf 125351037141050) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 974947) (lf 9150666047623862812768) (lf 974947) (lf 974947)) (node (lf 100060658843655) (lf 882795692824231972) (lf 100060658843655) (lf 100060658843655))) (node (node (lf 1351106279510458404) (lf 8412697176895033917484) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134419) (lf 8412679173491640680512) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640382) (lf 138001863180310) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 810731501447970840))) (node (node (node (lf 352267) (lf 1008889887871205400) (lf 352267) (lf 352267)) (node (lf 101717107974297) (lf 1035926878798266420) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248821457) (lf 8456405068) (lf 17248821457) (lf 17248821457)) (node (lf 3424567) (lf 138002265882686) (lf 3424567) (lf 3424567))) (node (node (lf 10330573011789929414664) (lf 8633977032190565351452) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15235375299) (lf 8412724203990356328502) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 1080990361923141716) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441003) (lf 792710506137124876) (lf 3441003) (lf 3441003))) (node (node (lf 99517413499013) (lf 94563637608492) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385855918090) (lf 1053965465221333050) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 1117019159881777254) (lf 1859795) (lf 1859795)) (node (lf 1080969471201902599) (lf 93464394448938) (lf 1080969471201902599) (lf 1080969471201902599))) (node (node (lf 7449485359) (lf 1116987274044571692) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 9150593972437638709312) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326211) (lf 16845045786) (lf 3326211) (lf 3326211)) (lf 8855256894083166552088)))) (node (node (node (node (lf 1204357) (lf 8633941001194523066392) (lf 1204357) (lf 1204357)) (node (lf 16174817457) (lf 7896071253637961613364) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 1008916274136842312) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 1103490771497566246) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 8855211860285916020764) (lf 1543675923) (lf 1543675923)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 1117015860944044108) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 1130517869235929162) (lf 3227973) (lf 3227973))) (node (node (lf 1581209) (lf 1116978477548601372) (lf 1581209) (lf 1581209)) (node (lf 1630279) (lf 963875879145439290) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 8855473100950141190230) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539321) (lf 891794095985967124) (lf 3539321) (lf 3539321))) (node (node (lf 12416508041) (lf 7896107278036934131756) (lf 12416508041) (lf 12416508041)) (node (lf 7449731147) (lf 7896107289032050409536) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 1103490769484300296) (lf 16712130743) (lf 16712130743)) (node (lf 6715317487938654404632) (lf 936857586492899398) (lf 6715317487938654404632) (lf 6715317487938654404632)))) (node (node (node (lf 4630683653) (lf 1026904284635693080) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 1026919677798481972) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107521051) (lf 8265105225299742343240) (lf 6107521051) (lf 6107521051)) (node (lf 3293467) (lf 134702523875376) (lf 3293467) (lf 3293467))) (node (node (lf 29139004465157) (lf 7379517370382741323804) (lf 29139004465157) (lf 29139004465157)) (node (lf 11732696719620923932718) (lf 963870381587398710) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15504007367) (lf 136347898544204) (lf 15504007367) (lf 15504007367)) (node (lf 3342673) (lf 792708305369038856) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 8634103132980131954716) (lf 11476967587) (lf 11476967587)) (node (lf 126458200121538) (lf 117653516156986) (lf 126458200121538) (lf 126458200121538)) (node (lf 202317723713584) (lf 1053962168028708954) (lf 202317723713584) (lf 202317723713584)) (node (lf 85767544340487) (lf 5906087962) (lf 85767544340487) (lf 85767544340487))) (node (node (lf 90068884532267569981440010) (lf 981879282807242796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16107839688) (lf 1116998268757835840) (lf 16107839688) (lf 16107839688)) (node (lf 2056381) (lf 1103473178103300116) (lf 2056381) (lf 2056381)) (node (lf 774702702684110872) (lf 1071971067906097214) (lf 774702702684110872) (lf 774702702684110872)))) (node (node (node (lf 581639) (lf 8265105198911463276568) (lf 581639) (lf 581639)) (node (lf 65424633159703) (lf 8265105214304626065460) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034775) (lf 8855491107652069310536) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 134703731900490) (lf 3309867) (lf 3309867))) (node (node (lf 47832447000599) (lf 864776895462899740) (lf 47832447000599) (lf 47832447000599)) (node (lf 5570601027) (lf 1116992771199762486) (lf 5570601027) (lf 5570601027)) (node (lf 1974501) (lf 1026943867054456916) (lf 1974501) (lf 1974501)) (node (lf 3375461) (lf 936823495189987336) (lf 3375461) (lf 3375461))) (node (node (lf 10773348927599370608644) (lf 7379517379178834346028) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14027399367) (lf 136347495596090) (lf 14027399367) (lf 14027399367)) (node (lf 679987) (lf 1035953267077333092) (lf 679987) (lf 679987)) (node (lf 1080963973643681803) (lf 891813892429758502) (lf 1080963973643681803) (lf 1080963973643681803))) (node (node (lf 103915460059277) (lf 8412724198492798189612) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369429) (lf 9150548936441364922432) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018049) (lf 16845094934) (lf 17249018049) (lf 17249018049)) (lf 8633886957998994522136))) (node (node (node (lf 81000834017446539126980612) (lf 1026904286380720152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416639129) (lf 100060658876470) (lf 12416639129) (lf 12416639129)) (node (lf 7181475939) (lf 1035945568885194828) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 16442441790) (lf 3440955) (lf 3440955))) (node (node (lf 12416393365) (lf 963856087936237596) (lf 12416393365) (lf 12416393365)) (node (lf 55530236715075) (lf 1008906380545622070) (lf 55530236715075) (lf 55530236715075)) (node (lf 9224444023324234498218) (lf 1117021358502264916) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3408241) (lf 882782498684698636) (lf 3408241) (lf 3408241))) (node (node (lf 56628540137507) (lf 1035922479140782124) (lf 56628540137507) (lf 56628540137507)) (node (lf 15705260235) (lf 1053967664244621370) (lf 15705260235) (lf 15705260235)) (node (lf 2040053) (lf 1103458883646619656) (lf 2040053) (lf 2040053)) (node (lf 123151745384459) (lf 101166881423408) (lf 123151745384459) (lf 123151745384459))) (node (node (lf 4228243495) (lf 819754093328646196) (lf 4228243495) (lf 4228243495)) (node (lf 14430126278) (lf 8855464081656258527296) (lf 14430126278) (lf 14430126278)) (node (lf 3547567) (lf 1130496975964553252) (lf 3547567) (lf 3547567)) (lf 83567984459800)))) (node (node (node (node (lf 1597587) (lf 900803493458673688) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 8633941016587685855284) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 1080973869248512072) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277077) (lf 1130534359494672422) (lf 3277077) (lf 3277077))) (node (node (lf 12013707411) (lf 810733700471226396) (lf 12013707411) (lf 12013707411)) (node (lf 12685058205) (lf 8855301946572114755638) (lf 12685058205) (lf 12685058205)) (node (lf 1603336999258325028) (lf 1080989262411497548) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 1130534361910591562) (lf 3227975) (lf 3227975))) (node (node (lf 15100780697) (lf 8412679153700431380508) (lf 15100780697) (lf 15100780697)) (node (lf 98531217785703672605851654) (lf 1035933474257109050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833839) (lf 9150639020528540401750) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359103) (lf 90165859352598) (lf 3359103) (lf 3359103))) (node (node (lf 1450149) (lf 8855337969871575646252) (lf 1450149) (lf 1450149)) (node (lf 1712209) (lf 8486403099391829803072) (lf 1712209) (lf 1712209)) (node (lf 1117028512710705334) (lf 137997836812296) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 702645109854011416) (lf 1071971072872398928) (lf 702645109854011416) (lf 702645109854011416)))) (node (node (node (lf 11074084997) (lf 1116976278525280280) (lf 11074084997) (lf 11074084997)) (node (lf 169328347742228) (lf 1116991671688069172) (lf 169328347742228) (lf 169328347742228)) (node (lf 16779010258) (lf 9150548940839411433544) (lf 16779010258) (lf 16779010258)) (node (lf 3260709) (lf 1103489672657010736) (lf 3260709) (lf 3260709))) (node (node (lf 99516071190675) (lf 8412535038512355262492) (lf 99516071190675) (lf 99516071190675)) (node (lf 175926223028272) (lf 1035927976699068470) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 1035945568885194836) (lf 15503777959) (lf 15503777959)) (node (lf 3391829) (lf 936849886690279432) (lf 3391829) (lf 3391829))) (node (node (lf 8338730055520019054755) (lf 1053928083168247836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 126450682921018) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194289) (lf 8634103170363527299168) (lf 16175194289) (lf 16175194289)) (node (lf 94563637493767) (lf 765702102512386084) (lf 94563637493767) (lf 94563637493767))) (node (node (lf 15704883371) (lf 1053936877918912556) (lf 15704883371) (lf 15704883371)) (node (lf 6107603027) (lf 1008911876090396736) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 1103489670777962516) (lf 2007277) (lf 2007277)) (node (lf 8412490000317058220056) (lf 936856480538820676) (lf 8412490000317058220056) (lf 8412490000317058220056)))) (node (node (node (lf 9740205138888510980100) (lf 8855401009271242670104) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101167352135846) (lf 8265123228703135580212) (lf 101167352135846) (lf 101167352135846)) (node (lf 69825364418639) (lf 117653516222540) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 16845832280) (lf 3244337) (lf 3244337))) (node (node (lf 10256777044238889312262) (lf 8633941003393546321948) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 13356277955) (lf 8855401025763917086774) (lf 13356277955) (lf 13356277955)) (node (lf 1974473) (lf 1117015860944044116) (lf 1974473) (lf 1974473)) (node (lf 3506533) (lf 6124985642184786214924) (lf 3506533) (lf 3506533))) (node (node (lf 99517413499043) (lf 8486322023603420708908) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455598217) (lf 1080981565829988410) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007251) (lf 9150666049822886068324) (lf 2007251) (lf 2007251)) (node (lf 5637619719) (lf 101166210596902) (lf 5637619719) (lf 5637619719))) (node (node (lf 6936768500368374268044) (lf 8855464070661142249516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385237) (lf 8634058116775067467840) (lf 5973385237) (lf 5973385237)) (node (lf 1157561459784024256) (lf 138000118136858) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 819738698957897752))) (node (node (node (lf 11543879812) (lf 1035911485635477528) (lf 11543879812) (lf 11543879812)) (node (lf 12416622745) (lf 1008906378532044854) (lf 12416622745) (lf 12416622745)) (node (lf 6913024035) (lf 117656200593484) (lf 6913024035) (lf 6913024035)) (node (lf 3244351) (lf 1103496271069052996) (lf 3244351) (lf 3244351))) (node (node (lf 10404368996933625331722) (lf 1035913683047907356) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 55530505183301) (lf 9150611981338590085174) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177963) (lf 136347898544212) (lf 16175177963) (lf 16175177963)) (node (lf 3539313) (lf 81369766215700) (lf 3539313) (lf 3539313))) (node (node (lf 10847144912192639614982) (lf 94566456180780) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 1053968763756265530) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 137997836304392) (lf 8523817079) (lf 8523817079)) (node (lf 117653516222471) (lf 891809487940730928) (lf 117653516222471) (lf 117653516222471))) (node (node (lf 62125695688749) (lf 8412535051706494795828) (lf 62125695688749) (lf 62125695688749)) (node (lf 135254360342726) (lf 8855473088855513284672) (lf 135254360342726) (lf 135254360342726)) (node (lf 3227913) (lf 137999715647524) (lf 3227913) (lf 3227913)) (lf 1053925882802421784))))) (node (node (node (node (node (lf 286725) (lf 864774696439644184) (lf 286725) (lf 286725)) (node (lf 11215908654132681342992) (lf 98961147248692) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348809) (lf 1053947874377547840) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 1130534359360454692) (lf 3293453) (lf 3293453))) (node (node (lf 9961593105863934033926) (lf 1080947481909264408) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 9150449853405433594008) (lf 1116992771199549494) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369789603) (lf 1080983764853276748) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 1103492972668338246) (lf 3408193) (lf 3408193))) (node (node (lf 1946378253) (lf 963856087936303132) (lf 1946378253) (lf 1946378253)) (node (lf 97926681115943859833552900) (lf 1053942376819408950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676909) (lf 8634085150467459645526) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 891813891221798932) (lf 3252619) (lf 3252619))) (node (node (lf 11879637157) (lf 8486367059599694495788) (lf 11879637157) (lf 11879637157)) (node (lf 5436448781) (lf 1117021358502264890) (lf 5436448781) (lf 5436448781)) (node (lf 8523800663) (lf 1103478674856214536) (lf 8523800663) (lf 8523800663)) (node (lf 131948912214027) (lf 114361557975102) (lf 131948912214027) (lf 131948912214027)))) (node (node (node (lf 1409359877) (lf 8633977029991542095896) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 8265042163909842763828) (lf 12282405043) (lf 12282405043)) (node (lf 103971162662587912732344344) (lf 1008916274136907848) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293463) (lf 1130512369530224682) (lf 3293463) (lf 3293463))) (node (node (lf 29139004465171) (lf 8486313007608072929308) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823350956091) (lf 8043681236124437119030) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074083391570215076) (lf 1117019159478976588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457353) (lf 138004682096734) (lf 3457353) (lf 3457353))) (node (node (lf 2617548835) (lf 8486484144393913319452) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 109956263641146) (lf 127007083520195) (lf 127007083520195)) (node (lf 131957436268774) (lf 8634085152666482901082) (lf 131957436268774) (lf 131957436268774)) (node (lf 3539327) (lf 114361557975062) (lf 3539327) (lf 3539327))) (node (node (lf 1515657) (lf 981879282807177260) (lf 1515657) (lf 1515657)) (node (lf 62128917192777) (lf 963875879145537600) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924184) (lf 137998104707084) (lf 25233924184) (lf 25233924184)) (node (lf 8486204919017992585240) (lf 107758045659198) (lf 8486204919017992585240) (lf 8486204919017992585240)))) (node (node (node (lf 11074183301) (lf 1026904284635758616) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759956) (lf 1026919677798547508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 745501) (lf 8855446071655795523656) (lf 745501) (lf 745501)) (node (lf 3260711) (lf 134701986332720) (lf 3260711) (lf 3260711))) (node (node (lf 702645114753925252) (lf 864776894657544220) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559217) (lf 963870381587464246) (lf 12953559217) (lf 12953559217)) (node (lf 15504023753) (lf 1008926169741606996) (lf 15504023753) (lf 15504023753)) (node (lf 3178841) (lf 74772696776712) (lf 3178841) (lf 3178841))) (node (node (lf 29140078338053) (lf 810742496027377708) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 117653516222522) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174948529) (lf 1035951068054077536) (lf 16174948529) (lf 16174948529)) (node (lf 98964502642699) (lf 90165859565604) (lf 98964502642699) (lf 98964502642699))) (node (node (lf 26941055131661) (lf 9150548925446248644652) (lf 26941055131661) (lf 26941055131661)) (node (lf 102157552558725185994768402) (lf 1116998268757901376) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826975096895) (lf 138000520839190) (lf 69826975096895) (lf 69826975096895)) (node (lf 7084360455804573614104) (lf 111056983359562) (lf 7084360455804573614104) (lf 7084360455804573614104)))) (node (node (node (lf 109961364447364) (lf 8412724187497681911832) (lf 109961364447364) (lf 109961364447364)) (node (lf 135252212596902) (lf 8855464075059188760628) (lf 135252212596902) (lf 135252212596902)) (node (lf 6510338137) (lf 128649974677580) (lf 6510338137) (lf 6510338137)) (node (lf 3473717) (lf 134703328297022) (lf 3473717) (lf 3473717))) (node (node (lf 48929945346057) (lf 900805693018800156) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161600707) (lf 8634058111277509328950) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 1117018059967332436) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457383) (lf 738667310608580620) (lf 3457383) (lf 3457383))) (node (node (lf 12148056197) (lf 864785690750566444) (lf 12148056197) (lf 12148056197)) (node (lf 58829174317131) (lf 1080983764853276730) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023603) (lf 1053968765098475622) (lf 2023603) (lf 2023603)) (node (lf 105558753935371) (lf 882796792335859750) (lf 105558753935371) (lf 105558753935371))) (node (node (lf 3288719403) (lf 1035922480751755308) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 8486511185782886891584) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 138001997414426) (lf 3260675) (lf 3260675)) (lf 8412535036313332006936)))) (node (node (node (node (lf 548883) (lf 8265006119719660945432) (lf 548883) (lf 548883)) (node (lf 12953460909) (lf 7379562419573154644020) (lf 12953460909) (lf 12953460909)) (node (lf 48934106505241) (lf 109956800544840) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244303) (lf 138001058676774) (lf 3244303) (lf 3244303))) (node (node (lf 3288473609) (lf 774704902915325980) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814629402) (lf 864791189650931766) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442819) (lf 1035951066443415628) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 138001997611078) (lf 3547567) (lf 3547567))) (node (node (lf 103364630315148) (lf 1035913683047972892) (lf 103364630315148) (lf 103364630315148)) (node (lf 1026930679425286276) (lf 900825483422728250) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574827) (lf 8486529212276024311894) (lf 69826572574827) (lf 69826572574827)) (node (lf 3449251) (lf 882786895388983316) (lf 3449251) (lf 3449251))) (node (node (lf 12416589991) (lf 864785694911365164) (lf 12416589991) (lf 12416589991)) (node (lf 7449747535) (lf 136347898544186) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 134699301715976) (lf 7986667575) (lf 7986667575)) (node (lf 1026943867054456843) (lf 936856486981271620) (lf 1026943867054456843) (lf 1026943867054456843)))) (node (node (node (lf 2483134469) (lf 83568521478168) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 963869282075770932) (lf 12282388627) (lf 12282388627)) (node (lf 6376087579) (lf 1080973869248577608) (lf 6376087579) (lf 6376087579)) (node (lf 3195163) (lf 134701583679530) (lf 3195163) (lf 3195163))) (node (node (lf 46731190542357) (lf 810733703289798684) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216705591) (lf 8855337975369133785142) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400242012121219142) (lf 128651317035084) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178833) (lf 74772696449032) (lf 3178833) (lf 3178833))) (node (node (lf 6644097059) (lf 981870489130188828) (lf 6644097059) (lf 6644097059)) (node (lf 126457260597442) (lf 1053952271081603130) (lf 126457260597442) (lf 126457260597442)) (node (lf 1974385) (lf 1026940570264436826) (lf 1974385) (lf 1974385)) (node (lf 85765799510023) (lf 130849266401302) (lf 85765799510023) (lf 85765799510023))) (node (node (lf 90067113590792198824411146) (lf 1116987273641558060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353737) (lf 1035933474257207360) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056411) (lf 1103478675124649996) (lf 2056411) (lf 2056411)) (node (lf 702645113209454616) (lf 1071965570347876414) (lf 702645113209454616) (lf 702645113209454616)))) (node (node (node (lf 73735) (lf 1116976278525345816) (lf 73735) (lf 73735)) (node (lf 1499191) (lf 1116991671688134708) (lf 1499191) (lf 1499191)) (node (lf 696397) (lf 8634112164368642523208) (lf 696397) (lf 696397)) (node (lf 3195179) (lf 16845832254) (lf 3195179) (lf 3195179))) (node (node (lf 810733705035423876) (lf 981870486714007580) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1597507) (lf 1035927976699134006) (lf 1597507) (lf 1597507)) (node (lf 2040039) (lf 1080983764853276756) (lf 2040039) (lf 2040039)) (node (lf 3318163) (lf 882780299661443080) (lf 3318163) (lf 3318163))) (node (node (lf 10773132750418740527108) (lf 810742499382820908) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101460473106039095304) (lf 126450682986554) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 974899) (lf 1080987064327864416) (lf 974899) (lf 974899)) (node (lf 100060658843659) (lf 828759099599880230) (lf 100060658843659) (lf 100060658843659))) (node (node (lf 1351106279510458380) (lf 8486484153190006341676) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569923) (lf 8486466149786613104704) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563509310) (lf 138001997414422) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 7896017195049270280216))) (node (node (node (lf 614411) (lf 8486529178191163850776) (lf 614411) (lf 614411)) (node (lf 136901614297269) (lf 1080962875072053300) (lf 136901614297269) (lf 136901614297269)) (node (lf 17181712592) (lf 981902372551442508) (lf 17181712592) (lf 17181712592)) (node (lf 3522871) (lf 138002668585022) (lf 3522871) (lf 3522871))) (node (node (lf 1261056275853262856) (lf 9150485866255372320796) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8338874188302428700867) (lf 8486511180285328752694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962059) (lf 1117019159478976596) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457387) (lf 101164465717260) (lf 3457387) (lf 3457387))) (node (node (lf 125906229502117) (lf 981879282807029804) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314768067) (lf 1080987063388209210) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 9150666053121420951658) (lf 1859763) (lf 1859763)) (node (lf 1080969471201902603) (lf 882798991359115306) (lf 1080969471201902603) (lf 1080969471201902603))) (node (node (lf 3154468903) (lf 819754092120686644) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 1008911878103760960) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 16845094938) (lf 3449251) (lf 3449251)) (lf 9150404799263056248856)))) (node (node (node (node (lf 1335429) (lf 8855301930079440338968) (lf 1335429) (lf 1335429)) (node (lf 131954281685164) (lf 8043645206227906461748) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332287332377) (lf 1026930672914759752) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178773) (lf 1130512369261789222) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 6715425576528734748700) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 8412580088802280210486) (lf 12953559213) (lf 12953559213)) (node (lf 55531981545509) (lf 123153758814284) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342661) (lf 138002265997386) (lf 3342661) (lf 3342661))) (node (node (lf 1843353) (lf 85770363371548) (lf 1843353) (lf 1843353)) (node (lf 56630687899719) (lf 981890277923356730) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574767) (lf 9150621006130030886998) (lf 69826572574767) (lf 69826572574767)) (node (lf 3187075) (lf 909808494495481876) (lf 3187075) (lf 3187075))) (node (node (lf 1515687) (lf 8043681230626878980140) (lf 1515687) (lf 1515687)) (node (lf 6375989319) (lf 8043681241621995257920) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 1130514566271811592) (lf 16577781975) (lf 16577781975)) (node (lf 702645108646051864) (lf 108863999901766) (lf 702645108646051864) (lf 702645108646051864)))) (node (node (node (lf 4630814725) (lf 1035911484024651800) (lf 4630814725) (lf 4630814725)) (node (lf 169328347856932) (lf 1035926877187440692) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909905947) (lf 8412679177889687191624) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178789) (lf 138001058758704) (lf 3178789) (lf 3178789))) (node (node (lf 46732801187861) (lf 819740899189112860) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732696719620923899950) (lf 981884780365316150) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 16040911047) (lf 981902372551442516) (lf 16040911047) (lf 16040911047)) (node (lf 3195219) (lf 101164197068808) (lf 3195219) (lf 3195219))) (node (node (lf 11476983971) (lf 1026906485403975708) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 119852807847994) (lf 1646665) (lf 1646665)) (node (lf 1657386792661942320) (lf 9150666044325327929434) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1080949679992307723) (lf 6308954138) (lf 1080949679992307723) (lf 1080949679992307723))) (node (node (lf 129204227498147) (lf 1008900880974118956) (lf 129204227498147) (lf 129204227498147)) (node (lf 16107962577) (lf 105561572606016) (lf 16107962577) (lf 16107962577)) (node (lf 2105589) (lf 1130496974890811412) (lf 2105589) (lf 2105589)) (node (lf 7379472332187444281368) (lf 130849266401342) (lf 7379472332187444281368) (lf 7379472332187444281368)))) (node (node (node (lf 1122313) (lf 8412679151501408124952) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 8412679166894570913844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 9150639012831959007304) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 138002266783818) (lf 3391789) (lf 3391789))) (node (node (lf 10256632912558071889926) (lf 864776895999770652) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5033746499) (lf 100064014532662) (lf 5033746499) (lf 5033746499)) (node (lf 2040037) (lf 1035951066443415636) (lf 2040037) (lf 2040037)) (node (lf 3391845) (lf 666609712141336588) (lf 3391845) (lf 3391845))) (node (node (lf 11611185315) (lf 819749695282135084) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614601) (lf 8456405050) (lf 114912455614601) (lf 114912455614601)) (node (lf 1666396739890462770) (lf 8855491123045232099428) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 105557411708935) (lf 909828290939273254) (lf 105557411708935) (lf 105557411708935))) (node (node (lf 97318390243469) (lf 8855446056262632734764) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933445) (lf 963875881829974080) (lf 5704933445) (lf 5704933445)) (node (lf 17248952545) (lf 138004682096662) (lf 17248952545) (lf 17248952545)) (lf 8855247886883911794712))) (node (node (node (lf 95118293049477) (lf 8634112137980363456536) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 100061195747382) (lf 16711622839) (lf 16711622839)) (node (lf 6778806339) (lf 1053959967663112268) (lf 6778806339) (lf 6778806339)) (node (lf 3473723) (lf 16845094974) (lf 3473723) (lf 3473723))) (node (node (lf 101165338624136) (lf 981870486714155036) (lf 101165338624136) (lf 101165338624136)) (node (lf 55530505150531) (lf 8486529194683838267446) (lf 55530505150531) (lf 55530505150531)) (node (lf 9224444023324234301610) (lf 128651317035092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3441009) (lf 76972122898444) (lf 3441009) (lf 3441009))) (node (node (lf 56628540203047) (lf 1053936877918699564) (lf 56628540203047) (lf 56628540203047)) (node (lf 128657491845314) (lf 1080989262411497530) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007269) (lf 1103463281693196296) (lf 2007269) (lf 2007269)) (node (lf 126450682920971) (lf 936849889374634032) (lf 126450682920971) (lf 126450682920971))) (node (node (lf 7449468967) (lf 819754093865517108) (lf 7449468967) (lf 7449468967)) (node (lf 16510542034) (lf 9150611986836148224064) (lf 16510542034) (lf 16510542034)) (node (lf 3383707) (lf 1130500274499485732) (lf 3383707) (lf 3383707)) (lf 83568521330712)))) (node (node (node (node (lf 1597603) (lf 900803493995544600) (lf 1597603) (lf 1597603)) (node (lf 3557187603) (lf 8855301945472603127860) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 1117002666804346952) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 1130500274902138922) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 7896017197248293535772) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 9150449851752004452406) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 1117018059967332428) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 138002668699728) (lf 3260743) (lf 3260743))) (node (node (lf 15101075613) (lf 8634040082585348653084) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821732469624815622) (lf 1053947873035026490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324303) (lf 9150666042126304673878) (lf 69826438324303) (lf 69826438324303)) (node (lf 3383707) (lf 101166210138134) (lf 3383707) (lf 3383707))) (node (node (lf 1515685) (lf 9150485875051465343020) (lf 1515685) (lf 1515685)) (node (lf 62127843434573) (lf 8855337980866691924032) (lf 62127843434573) (lf 62127843434573)) (node (lf 2039929) (lf 134699301978120) (lf 2039929) (lf 2039929)) (node (lf 702645110390882328) (lf 12348801112) (lf 702645110390882328) (lf 702645110390882328)))) (node (node (node (lf 13221568645) (lf 83571340050456) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740181) (lf 98964502839348) (lf 101716973740181) (lf 101716973740181)) (node (lf 16779010250) (lf 963880279876485192) (lf 16779010250) (lf 16779010250)) (node (lf 3309861) (lf 1103490772168654896) (lf 3309861) (lf 3309861))) (node (node (lf 99516339626131) (lf 8486322014807327686684) (lf 99516339626131) (lf 99516339626131)) (node (lf 175926223028272) (lf 1053942375476985910) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 1053959967663112276) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 101164197281800) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 1080949680932519964) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 128649974612026) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507191877809) (lf 8855464099248444571744) (lf 132507191877809) (lf 132507191877809)) (node (lf 94566456066055) (lf 792723700276658212) (lf 94566456066055) (lf 94566456066055))) (node (node (lf 128654404575394) (lf 1080958476085788716) (lf 128654404575394) (lf 128654404575394)) (node (lf 5839151171) (lf 1026926274868314176) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 137998642167828) (lf 2007229) (lf 2007229)) (node (lf 8486276976612030644248) (lf 8781587035567761784900) (lf 8486276976612030644248) (lf 8486276976612030644248)))) (node (node (node (lf 9740205143286557491204) (lf 9150548914451132366872) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1107986675685277862) (lf 9150566944242804670516) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12913153249393756520526) (lf 119852807913548) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309873) (lf 16443179102) (lf 3309873) (lf 3309873))) (node (node (lf 10256777044238822162438) (lf 8855301932278463594524) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13624713411) (lf 9150548930943806783542) (lf 13624713411) (lf 13624713411)) (node (lf 2040009) (lf 123153758814292) (lf 2040009) (lf 2040009)) (node (lf 3539301) (lf 6493920523659648335884) (lf 3539301) (lf 3539301))) (node (node (lf 125906229436579) (lf 8633895976193365557292) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495625) (lf 117656200593466) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 1080989263351119972) (lf 2007219) (lf 2007219)) (node (lf 5637619723) (lf 1071957877524906022) (lf 5637619723) (lf 5637619723))) (node (node (lf 8707709976289488486564) (lf 9150611975841031946284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 8855419045659984740416) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 138000520839194) (lf 3162371) (lf 3162371)) (lf 7084369463003828371480))) (node (node (node (lf 11544002701) (lf 8855491081263790243864) (lf 11544002701) (lf 11544002701)) (node (lf 16711622837) (lf 1026920777309962294) (lf 16711622837) (lf 16711622837)) (node (lf 7181459523) (lf 1008926169741606988) (lf 7181459523) (lf 7181459523)) (node (lf 3277119) (lf 134703328460868) (lf 3277119) (lf 3277119))) (node (node (lf 10404369013426299748362) (lf 1053928081825824796) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 55531042054213) (lf 1026920779055136822) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726117) (lf 8634058128869695373398) (lf 15906726117) (lf 15906726117)) (node (lf 3359091) (lf 81369766248468) (lf 3359091) (lf 3359091))) (node (node (lf 10847144912193109417990) (lf 7379562415175108132908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5167996997) (lf 1080990361923141690) (lf 5167996997) (lf 5167996997)) (node (lf 8121147495) (lf 1103472077786349576) (lf 8121147495) (lf 8121147495)) (node (lf 117653516222475) (lf 96762929332272) (lf 117653516222475) (lf 117653516222475))) (node (node (lf 62126769446959) (lf 8855256909476329340980) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348821) (lf 9150620994035402981440) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 1103489671851704356) (lf 3260681) (lf 3260681)) (lf 1080947480969297944))))) (node (node (node (node (node (lf 548869) (lf 864774696976515096) (lf 548869) (lf 548869)) (node (lf 11216124826914795126800) (lf 98961684119604) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769431) (lf 9150666030031676768320) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 1130496976098770982) (lf 3326221) (lf 3326221))) (node (node (lf 1140957193) (lf 1116976278928293912) (lf 1140957193) (lf 1140957193)) (node (lf 34638576115755) (lf 100064014319670) (lf 34638576115755) (lf 34638576115755)) (node (lf 15772475619) (lf 1117012562409111628) (lf 15772475619) (lf 15772475619)) (node (lf 3440961) (lf 1130517868967493702) (lf 3440961) (lf 3440961))) (node (node (lf 1946329101) (lf 981870486714220572) (lf 1946329101) (lf 1946329101)) (node (lf 125357748953282) (lf 9150666024534118629430) (lf 125357748953282) (lf 125357748953282)) (node (lf 1080994218402152620) (lf 8855446079352376918102) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3375481) (lf 936849887495585812) (lf 3375481) (lf 3375481))) (node (node (lf 12416508069) (lf 8633941012189639344172) (lf 12416508069) (lf 12416508069)) (node (lf 5436465227) (lf 128651317035066) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 1130500272620437512) (lf 8523800631) (lf 8523800631)) (node (lf 136347495596043) (lf 12348751934) (lf 136347495596043) (lf 136347495596043)))) (node (node (node (lf 2483101701) (lf 8855337958876459368472) (lf 2483101701) (lf 2483101701)) (node (lf 12148170915) (lf 8486403092794760036404) (lf 12148170915) (lf 12148170915)) (node (lf 103972048106303450790821912) (lf 1026930672914825288) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326231) (lf 1130514568553513002) (lf 3326231) (lf 3326231))) (node (node (lf 46732801122323) (lf 8633886960198017777692) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356211759) (lf 8265042165009354391606) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 126452293746764) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 5460866824533992112136) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 8634058096983858167836) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 109956800512058) (lf 127008023060679) (lf 127008023060679)) (node (lf 16108085482) (lf 8855446081551400173658) (lf 16108085482) (lf 16108085482)) (node (lf 83567984181255) (lf 12348751894) (lf 83567984181255) (lf 83567984181255))) (node (node (lf 828759099600830600) (lf 1008900880974053420) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 101553310987325458780586000) (lf 981890277923455040) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130745) (lf 1130493675819008012) (lf 16712130745) (lf 16712130745)) (node (lf 8633778871607937433624) (lf 1071964470836232254) (lf 8633778871607937433624) (lf 8633778871607937433624)))) (node (node (node (lf 13221666949) (lf 1035911484024717336) (lf 13221666949) (lf 13221666949)) (node (lf 9002839869819446395028) (lf 1035926877187506228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794709) (lf 9150593976835685220424) (lf 794709) (lf 794709)) (node (lf 3309863) (lf 138000521216048) (lf 3309863) (lf 3309863))) (node (node (lf 810733705035423890) (lf 900805692213379100) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953526449) (lf 981884780365381686) (lf 12953526449) (lf 12953526449)) (node (lf 1892581) (lf 1026940568519524436) (lf 1892581) (lf 1892581)) (node (lf 3277145) (lf 1071931485487349768) (lf 3277145) (lf 3277145))) (node (node (lf 55528894341157) (lf 810742496564248620) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 119852807913530) (lf 48933166948361) (lf 48933166948361)) (node (lf 141303419117745) (lf 8855491120846208843872) (lf 141303419117745) (lf 141303419117745)) (node (lf 864791188308672519) (lf 1071946878650138660) (lf 864791188308672519) (lf 864791188308672519))) (node (node (lf 24741897609229) (lf 963864886713696300) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 105561572671552) (lf 14698602707) (lf 14698602707)) (node (lf 69826438225983) (lf 16443179030) (lf 69826438225983) (lf 69826438225983)) (node (lf 7379508360984463310872) (lf 1071967769371279434) (lf 7379508360984463310872) (lf 7379508360984463310872)))) (node (node (node (lf 106507) (lf 8634085116382599184408) (lf 106507) (lf 106507)) (node (lf 106115288719541) (lf 1026919679543509044) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338129) (lf 131948912214092) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 134703462531134) (lf 3522869) (lf 3522869))) (node (node (lf 48929945329673) (lf 8043681221830785957916) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235342531) (lf 8855419040162426601526) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 125352782102612) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359083) (lf 828753600296828940) (lf 3359083) (lf 3359083))) (node (node (lf 15369412773) (lf 900814488306401324) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 119855223881786) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 9150666050922397696102) (lf 2056403) (lf 2056403)) (node (lf 963875879145439239) (lf 792726998811541546) (lf 963875879145439239) (lf 963875879145439239))) (node (node (lf 3288719399) (lf 1053936879261270060) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 8634085138372831739968) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 138002265882650) (lf 3293443) (lf 3293443)) (lf 8486322012608304431128)))) (node (node (node (node (lf 548899) (lf 8412580072309605793816) (lf 548899) (lf 548899)) (node (lf 16174686381) (lf 864790089602433076) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882073) (lf 963880277192048712) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260687) (lf 137999849865254) (lf 3260687) (lf 3260687))) (node (node (lf 5435957257) (lf 774704903452196892) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814563866) (lf 7896071254737473241142) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15772442787) (lf 1053965465221333068) (lf 15772442787) (lf 15772442787)) (node (lf 3178821) (lf 1103512763877933126) (lf 3178821) (lf 3178821))) (node (node (lf 1581213) (lf 1053928081825890332) (lf 1581213) (lf 1581213)) (node (lf 125357547602052) (lf 105558217064506) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856929871) (lf 8855464093750886432854) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473785) (lf 81369766543380) (lf 3473785) (lf 3473785))) (node (node (lf 11879637129) (lf 900814488574951468) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 900825483691229248) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 137997836599304) (lf 16712130791) (lf 16712130791)) (node (lf 6346382606463792283672) (lf 107764488273988) (lf 6346382606463792283672) (lf 6346382606463792283672)))) (node (node (node (lf 4630618117) (lf 963853888912982040) (lf 4630618117) (lf 4630618117)) (node (lf 819754100241744018) (lf 981883680853688372) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6107586635) (lf 1117002666804412488) (lf 6107586635) (lf 6107586635)) (node (lf 3244315) (lf 138000118562858) (lf 3244315) (lf 3244315))) (node (node (lf 29138736029701) (lf 819740897981153308) (lf 29138736029701) (lf 29138736029701)) (node (lf 69823216672815) (lf 900819989488533558) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400242012121219110) (lf 1117024657037197388) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211601) (lf 738665111585325064) (lf 3211601) (lf 3211601))) (node (node (lf 3422904355) (lf 8412724189696705167388) (lf 3422904355) (lf 3422904355)) (node (lf 1035945575462789314) (lf 109959619084346) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129856716849) (lf 1035947769519194202) (lf 62129856716849) (lf 62129856716849)) (node (lf 85765799510027) (lf 101166210138138) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 90068884478223274941366282) (lf 94566456328236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429430984) (lf 1053947873035124800) (lf 131956429430984) (lf 131956429430984)) (node (lf 2105595) (lf 137998105034764) (lf 2105595) (lf 2105595)) (node (lf 6641602569237720039448) (lf 111056580591678) (lf 6641602569237720039448) (lf 6641602569237720039448)))) (node (node (node (lf 188423) (lf 83571340115992) (lf 188423) (lf 188423)) (node (lf 30239992635415) (lf 98964502904884) (lf 30239992635415) (lf 30239992635415)) (node (lf 696349) (lf 8855473093253559795784) (lf 696349) (lf 696349)) (node (lf 3244331) (lf 134703329247300) (lf 3244331) (lf 3244331))) (node (node (lf 30238247673875) (lf 1053928081825677340) (lf 30238247673875) (lf 30238247673875)) (node (lf 4765294659) (lf 1053942375477051446) (lf 4765294659) (lf 4765294659)) (node (lf 1892553) (lf 1117012562409111636) (lf 1892553) (lf 1892553)) (node (lf 3342687) (lf 7674737322161552801800) (lf 3342687) (lf 3342687))) (node (node (lf 10773348927599370608674) (lf 819749694074175532) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13490512069) (lf 128649974677562) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 8634112179761805312100) (lf 811091) (lf 811091)) (node (lf 100061195714567) (lf 792724798043455526) (lf 100061195714567) (lf 100061195714567))) (node (node (lf 97318390292645) (lf 8855419034664868462636) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 8634040102376557953088) (lf 14698569875) (lf 14698569875)) (node (lf 17249018097) (lf 138002265882646) (lf 17249018097) (lf 17249018097)) (lf 8412526029114077249560))) (node (node (node (lf 80999653353768227677749252) (lf 8634103130781108699160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953526455) (lf 864791188308705334) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 1008923970718318668) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 16442392638) (lf 3359035) (lf 3359035))) (node (node (lf 1261056275853246472) (lf 900805695837372444) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1613893) (lf 8634085132875273601078) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 126452293746772) (lf 131407411765419) (lf 131407411765419)) (node (lf 3285391) (lf 882782497342472204) (lf 3285391) (lf 3285391))) (node (node (lf 125906229436549) (lf 1008900880973905964) (lf 125906229436549) (lf 125906229436549)) (node (lf 14631395522) (lf 123153758814266) (lf 14631395522) (lf 14631395522)) (node (lf 1728691) (lf 1117021358905032810) (lf 1728691) (lf 1728691)) (node (lf 5637767175) (lf 93464797315114) (lf 5637767175) (lf 5637767175))) (node (node (lf 4228243499) (lf 7084369478396991160372) (lf 4228243499) (lf 4228243499)) (node (lf 103367511405016791359471638) (lf 8486529200181396406336) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3482023) (lf 138004682096666) (lf 3482023) (lf 3482023)) (lf 819738703521300504)))) (node (node (node (node (lf 1597573) (lf 9150449835259330035736) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 8412580087702768582708) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 1035937872303718472) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 1130514568285077542) (lf 3195157) (lf 3195157))) (node (node (lf 5570207763) (lf 7379508363183486566428) (lf 5570207763) (lf 5570207763)) (node (lf 12953559197) (lf 8486367065097252634678) (lf 12953559197) (lf 12953559197)) (node (lf 195719848542276) (lf 1035953265466703948) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162439) (lf 134703731163210) (lf 3162439) (lf 3162439))) (node (node (lf 1843393) (lf 8043744272225569259548) (lf 1843393) (lf 1843393)) (node (lf 56630687948871) (lf 1008911876090232890) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 1035945570495938646) (lf 69826438324327) (lf 69826438324327)) (node (lf 3219847) (lf 81370169409556) (lf 3219847) (lf 3219847))) (node (node (lf 1368201) (lf 8265042159511796252716) (lf 1368201) (lf 1368201)) (node (lf 7449731143) (lf 8265042170506912530496) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 1103496267042521096) (lf 16577781943) (lf 16577781943)) (node (lf 7084252369413516525592) (lf 111063023157322) (lf 7084252369413516525592) (lf 7084252369413516525592)))) (node (node (node (lf 9463472261) (lf 1053925882802569240) (lf 9463472261) (lf 9463472261)) (node (lf 169328347856916) (lf 1053941275965358132) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 8634040106774604464200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 134701986070576) (lf 3195173) (lf 3195173))) (node (node (lf 83418980732527781374738436) (lf 819740899725983772) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732696719070832541742) (lf 1008906378532192310) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 16040911015) (lf 1008923970718318676) (lf 16040911015) (lf 16040911015)) (node (lf 3277139) (lf 882806691161735176) (lf 3277139) (lf 3277139))) (node (node (lf 12013887651) (lf 1035913684658733084) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 123151745384506) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723467824) (lf 1080983765792981082) (lf 202317723467824) (lf 202317723467824)) (node (lf 85770362912779) (lf 130849266401306) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 11544125602) (lf 1026915279752036396) (lf 11544125602) (lf 11544125602)) (node (lf 1728595) (lf 963875879145603136) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 1103478675661520916) (lf 2105581) (lf 2105581)) (node (lf 774702704428941336) (lf 7674737355146901635140) (lf 774702704428941336) (lf 774702704428941336)))) (node (node (node (lf 9739988966106397196292) (lf 8486466127796380549144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11437512784544503578646) (lf 9150548929844295155764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 1053952272424058952) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 134704134553680) (lf 3178801) (lf 3178801))) (node (node (lf 10256777027746147745798) (lf 7896071240443822080028) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5570650179) (lf 8412679167994082541622) (lf 5570650179) (lf 5570650179)) (node (lf 1876169) (lf 1053965465221333076) (lf 1876169) (lf 1876169)) (node (lf 3424613) (lf 666609712409772044) (lf 3424613) (lf 3424613))) (node (node (lf 12148056227) (lf 819749695819005996) (lf 12148056227) (lf 12148056227)) (node (lf 13490512009) (lf 981902372551442490) (lf 13490512009) (lf 13490512009)) (node (lf 2023669) (lf 9150639028225121796196) (lf 2023669) (lf 2023669)) (node (lf 5100748807) (lf 936849888703545382) (lf 5100748807) (lf 5100748807))) (node (node (lf 130304007577741) (lf 9150593961442522431532) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933397) (lf 8265123235300205346880) (lf 5704933397) (lf 5704933397)) (node (lf 17248952513) (lf 137999715434522) (lf 17248952513) (lf 17248952513)) (lf 9150395792063801491480))) (node (node (node (lf 94568470126724) (lf 8855473066865280729112) (lf 94568470126724) (lf 94568470126724)) (node (lf 136901614297241) (lf 963870381587251254) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181492323) (lf 1080981565829988428) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 138004682096702) (lf 3522875) (lf 3522875))) (node (node (lf 50031738724379) (lf 1008892084881031196) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 8634103147273783115830) (lf 55531042021443) (lf 55531042021443)) (node (lf 9224435015574619766954) (lf 1117024657037197396) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3457393) (lf 1071933684510818316) (lf 3457393) (lf 3457393))) (node (node (lf 10846928735012479320070) (lf 1080958476085575724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 1117018059967332410) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007221) (lf 134699301388296) (lf 2007221) (lf 2007221)) (node (lf 136347495530507) (lf 101166881636400) (lf 136347495530507) (lf 136347495530507))) (node (node (lf 7449600047) (lf 7896026217641687826484) (lf 7449600047) (lf 7449600047)) (node (lf 135254360342726) (lf 1026926276613275712) (lf 135254360342726) (lf 135254360342726)) (node (lf 3178761) (lf 134702523777060) (lf 3178761) (lf 3178761)) (lf 963853888912834584)))) (node (node (node (node (lf 106663500726404) (lf 7896107267041817853976) (lf 106663500726404) (lf 106663500726404)) (node (lf 3959873587) (lf 864790092957876276) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 109959619117128) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211543) (lf 138001058709546) (lf 3211543) (lf 3211543))) (node (node (lf 1220629) (lf 8043591149838238384156) (lf 1220629) (lf 1220629)) (node (lf 864795044384964764) (lf 864791192469504054) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 195719848296484) (lf 125352782102604) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293511) (lf 16845095000) (lf 3293511) (lf 3293511))) (node (node (lf 15101075609) (lf 9150548916650155622428) (lf 15101075609) (lf 15101075609)) (node (lf 98531217821735768226848774) (lf 1080969471201902650) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 1080981566769725526) (lf 69826438291503) (lf 69826438291503)) (node (lf 3408255) (lf 91265370996758) (lf 3408255) (lf 3408255))) (node (node (lf 1351817) (lf 900814491930394668) (lf 1351817) (lf 1351817)) (node (lf 53331750395977) (lf 9150485886046581620800) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161176) (lf 137997836861448) (lf 206716307161176) (lf 206716307161176)) (node (lf 7895909108658213191704) (lf 130854232637528) (lf 7895909108658213191704) (lf 7895909108658213191704)))) (node (node (node (lf 10000375941) (lf 963853888913047576) (lf 10000375941) (lf 10000375941)) (node (lf 103916265447573) (lf 963869282075836468) (lf 103916265447573) (lf 103916265447573)) (node (lf 794715) (lf 981894678385999944) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 1130512369932877872) (lf 3162407) (lf 3162407))) (node (node (lf 99516339658901) (lf 8633895967397272535068) (lf 99516339658901) (lf 99516339658901)) (node (lf 21475369022) (lf 1080963973643862070) (lf 21475369022) (lf 21475369022)) (node (lf 9076870067985174806694) (lf 1080981565829988436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 882780298319216648) (lf 3490133) (lf 3490133))) (node (node (lf 29140078338083) (lf 1116978477951549468) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453641) (lf 131948912148538) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177937) (lf 1026943868799320160) (lf 16175177937) (lf 16175177937)) (node (lf 98961147199499) (lf 936849888569327652) (lf 98961147199499) (lf 98961147199499))) (node (node (lf 15704875170) (lf 1116987273641623596) (lf 15704875170) (lf 15704875170)) (node (lf 5839151123) (lf 1035933474257272896) (lf 5839151123) (lf 5839151123)) (node (lf 1941693) (lf 16844537878) (lf 1941693) (lf 1941693)) (node (lf 9150359763266782461976) (lf 1071964470836396100) (lf 9150359763266782461976) (lf 9150359763266782461976)))) (node (node (node (lf 10268778629) (lf 963853891597418520) (lf 10268778629) (lf 10268778629)) (node (lf 135252279746738) (lf 981883683269722164) (lf 135252279746738) (lf 135252279746738)) (node (lf 12913288357932669026390) (lf 123151745450060) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3375413) (lf 16845832286) (lf 3375413) (lf 3375413))) (node (node (lf 1253401) (lf 9150449837458353291292) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 963870384271835190) (lf 14161584323) (lf 14161584323)) (node (lf 1117024664420122824) (lf 1035953265466703956) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3359079) (lf 828743704692031500) (lf 3359079) (lf 3359079))) (node (node (lf 12148121765) (lf 8855256905078282829868) (lf 12148121765) (lf 12148121765)) (node (lf 14027399305) (lf 1008926169741606970) (lf 14027399305) (lf 14027399305)) (node (lf 2056439) (lf 1117018060370149476) (lf 2056439) (lf 2056439)) (node (lf 8456192011) (lf 882796790993633318) (lf 8456192011) (lf 8456192011))) (node (node (lf 8707655931444491223180) (lf 1026915281496997932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704818709) (lf 9150566950839874437184) (lf 5704818709) (lf 5704818709)) (node (lf 3187075) (lf 16845832218) (lf 3187075) (lf 3187075)) (lf 819738700165857304))) (node (node (node (lf 94568470126724) (lf 9150638986443679940632) (lf 94568470126724) (lf 94568470126724)) (node (lf 136901614280857) (lf 1035927976698921014) (lf 136901614280857) (lf 136901614280857)) (node (lf 7181459491) (lf 1026940568519524428) (lf 7181459491) (lf 7181459491)) (node (lf 3309887) (lf 138001863393348) (lf 3309887) (lf 3309887))) (node (node (lf 1286173) (lf 1080949679992700956) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 8855473083357955145782) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726061) (lf 8855419057754612645974) (lf 15906726061) (lf 15906726061)) (node (lf 3391859) (lf 828753600833699860) (lf 3391859) (lf 3391859))) (node (node (lf 12282290339) (lf 864785691555921964) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 1117019159478976570) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 1130493675550572552) (lf 8121147479) (lf 8121147479)) (node (lf 123151745449991) (lf 1071953475719905328) (lf 123151745449991) (lf 123151745449991))) (node (node (lf 62126769446957) (lf 819754096684089396) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 1035933475868033088) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 1103490771363348516) (lf 3293449) (lf 3293449)) (lf 1116976278525132824))))) (node (node (node (node (node (lf 286727) (lf 7896071238244798824472) (lf 286727) (lf 286727)) (node (lf 91882494649641645491191824) (lf 1080962874132086836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348761) (lf 1080969472141819968) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162383) (lf 1130500274633703462) (lf 3162383) (lf 3162383))) (node (node (lf 3288473613) (lf 6641602571436743295004) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 7379562420672666271798) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 119855223881804) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 134703462678598) (lf 3473729) (lf 3473729))) (node (node (lf 10537312397) (lf 1008892084881096732) (lf 10537312397) (lf 10537312397)) (node (lf 109964384813188) (lf 1080963974583681078) (lf 109964384813188) (lf 109964384813188)) (node (lf 1957999) (lf 9150593984532266614870) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 101165002588180) (lf 3408249) (lf 3408249))) (node (node (lf 11208532105) (lf 8855301941074556616748) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 1117024657037197370) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 134702523547656) (lf 7986798679) (lf 7986798679)) (node (lf 8456405003) (lf 130854232637502) (lf 8456405003) (lf 8456405003)))) (node (node (node (lf 4630585349) (lf 9150485864056349065240) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 900818889976905780) (lf 12148170899) (lf 12148170899)) (node (lf 103972048137830297584074776) (lf 1035937872303784008) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3490073) (lf 1130517867088445482) (lf 3490073) (lf 3490073))) (node (node (lf 15944596496389) (lf 8855247889082935050268) (lf 15944596496389) (lf 15944596496389)) (node (lf 69823350956087) (lf 8412616117599299239990) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808365607) (lf 1080992560946430028) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 828743704423596040) (lf 3244363) (lf 3244363))) (node (node (lf 3422855203) (lf 8855419025868775440412) (lf 3422855203) (lf 3422855203)) (node (lf 127008023044291) (lf 1008916274136809530) (lf 127008023044291) (lf 127008023044291)) (node (lf 16108085478) (lf 8634103167064992415834) (lf 16108085478) (lf 16108085478)) (node (lf 83568521052167) (lf 5906087958) (lf 83568521052167) (lf 83568521052167))) (node (node (lf 1400875) (lf 1026915279751970860) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 1008911876090331200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153058410315284664) (lf 1130494775330652172) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 8855139800492854706200) (lf 936857579513495614) (lf 8855139800492854706200) (lf 8855139800492854706200)))) (node (node (node (lf 13221798021) (lf 1053925882802634776) (lf 13221798021) (lf 13221798021)) (node (lf 9002857884217955877012) (lf 1053941275965423668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794701) (lf 1008916276150272072) (lf 794701) (lf 794701)) (node (lf 3326247) (lf 1103512762401538096) (lf 3326247) (lf 3326247))) (node (node (lf 810731505810817156) (lf 85767007715356) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17248559281) (lf 1008906378532257846) (lf 17248559281) (lf 17248559281)) (node (lf 16175128777) (lf 1035947767908483156) (lf 16175128777) (lf 16175128777)) (node (lf 3211615) (lf 7305793433487435923464) (lf 3211615) (lf 3211615))) (node (node (lf 55528357404677) (lf 8486313016404165951532) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933703852041) (lf 123151745450042) (lf 48933703852041) (lf 48933703852041)) (node (lf 9445818464107209818288) (lf 1053965466563592288) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 864791188308672523) (lf 7305793448880598712356) (lf 864791188308672523) (lf 864791188308672523))) (node (node (lf 26941055082509) (lf 8265123224305089069100) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 8265105220901695832128) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640414) (lf 16844832790) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 810731500911099928) (lf 130849266450520) (lf 810731500911099928) (lf 810731500911099928)))) (node (node (node (lf 221195) (lf 9150593950447406153752) (lf 221195) (lf 221195)) (node (lf 12416639157) (lf 8855473082258443518004) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018385) (lf 136347495596108) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 138001997414462) (lf 3359031) (lf 3359031))) (node (node (lf 1261056275853262868) (lf 8265042150715703230492) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 14161633475) (lf 981884782781349942) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545428901930) (lf 1053968763756265556) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391851) (lf 765688908372852748) (lf 3391851) (lf 3391851))) (node (node (lf 15369281669) (lf 94563100737580) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 1026943867054456890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 1080990362862747750) (lf 2056371) (lf 2056371)) (node (lf 963875879145439243) (lf 101166478983210) (lf 963875879145439243) (lf 963875879145439243))) (node (node (lf 4228259887) (lf 1080958477025542188) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 8855446067257749012544) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 138002668584986) (lf 3318163) (lf 3318163)) (lf 8633895965198249279512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486367048604578218008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132504104607917) (lf 864790090139303988) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332425) (lf 981894675969966152) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 1103489671985922086) (lf 3293455) (lf 3293455))) (node (node (lf 5436219409) (lf 8412490002516081475612) (lf 5436219409) (lf 5436219409)) (node (lf 1414162721943142426) (lf 8043645207327418089526) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8634112179769926238370) (lf 1080987063388209228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195205) (lf 1130534361642156102) (lf 3195205) (lf 3195205))) (node (node (lf 1843357) (lf 1080949679992766492) (lf 1843357) (lf 1843357)) (node (lf 125357748953220) (lf 105558753935418) (lf 125357748953220) (lf 125357748953220)) (node (lf 69826572574823) (lf 8634112172065223917654) (lf 69826572574823) (lf 69826572574823)) (node (lf 3506553) (lf 1071938082557116436) (lf 3506553) (lf 3506553))) (node (node (lf 1450151) (lf 900814489111822380) (lf 1450151) (lf 1450151)) (node (lf 6375989323) (lf 900825484228100160) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 1103489669972656136) (lf 16712130775) (lf 16712130775)) (node (lf 6641530511643681980440) (lf 1071964475802632260) (lf 6641530511643681980440) (lf 6641530511643681980440)))) (node (node (node (lf 2483200005) (lf 981868287690899480) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 1008905279020564532) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 109959619182664) (lf 6107586587) (lf 6107586587)) (node (lf 3277083) (lf 1130534359763107882) (lf 3277083) (lf 3277083))) (node (node (lf 46732801155093) (lf 7084369465202851627036) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732417495893935570990) (lf 100061195894838) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 13208400238163494748198) (lf 131949851967564) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244369) (lf 828753600028393480) (lf 3244369) (lf 3244369))) (node (node (lf 6644129827) (lf 8855446047466539712540) (lf 6644129827) (lf 6644129827)) (node (lf 126458200129735) (lf 5637767226) (lf 126458200129735) (lf 126458200129735)) (node (lf 202317723713616) (lf 8855491117547673960538) (lf 202317723713616) (lf 202317723713616)) (node (lf 864776894657298443) (lf 12348751898) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 90068884532267570048622602) (lf 963864884029325356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15034097864) (lf 1080969471202000960) (lf 15034097864) (lf 15034097864)) (node (lf 2056429) (lf 137998105296908) (lf 2056429) (lf 2056429)) (node (lf 6715389545532692463640) (lf 114355115524158) (lf 6715389545532692463640) (lf 6715389545532692463640)))) (node (node (node (lf 319495) (lf 8043744270026546003992) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 8043744285419708792884) (lf 34638307581975) (lf 34638307581975)) (node (lf 630813) (lf 1035937873914544200) (lf 630813) (lf 630813)) (node (lf 3260715) (lf 134703463465030) (lf 3260715) (lf 3260715))) (node (node (lf 47830433718291) (lf 1080949679992553500) (lf 47830433718291) (lf 47830433718291)) (node (lf 5033730115) (lf 1080963973643927606) (lf 5033730115) (lf 5033730115)) (node (lf 16175112393) (lf 119855223881812) (lf 16175112393) (lf 16175112393)) (node (lf 3514795) (lf 891787498916200456) (lf 3514795) (lf 3514795))) (node (node (lf 10773348923200854310916) (lf 7084369473998944649260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514274869385) (lf 131948912214074) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 8855473108646722584676) (lf 811059) (lf 811059)) (node (lf 100061195714571) (lf 882806693175001126) (lf 100061195714571) (lf 100061195714571))) (node (node (lf 97318390292621) (lf 981879285223211052) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369477) (lf 8855401031261475225664) (lf 48933972369477) (lf 48933972369477)) (node (lf 17249018081) (lf 138002668584982) (lf 17249018081) (lf 17249018081)) (lf 8486313005409049673752))) (node (node (node (lf 81000833945388945089052676) (lf 8855464059666025971736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136902151184567) (lf 900819985864540214) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 1026938369496236108) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 16845045822) (lf 3391803) (lf 3391803))) (node (node (lf 10268876937) (lf 85767544733724) (lf 10268876937) (lf 10268876937)) (node (lf 46734143692867) (lf 8855446061760190873654) (lf 46734143692867) (lf 46734143692867)) (node (lf 9224444023324234498250) (lf 1080992560946430036) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3375473) (lf 76971720032268) (lf 3375473) (lf 3375473))) (node (node (lf 1368103) (lf 1026915279751823404) (lf 1368103) (lf 1368103)) (node (lf 15705137346) (lf 1035953265466703930) (lf 15705137346) (lf 15705137346)) (node (lf 9224480056518695862450) (lf 1117024657439916144) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 123151745384455) (lf 1071950177185234986) (lf 123151745384455) (lf 123151745384455))) (node (node (lf 7449468971) (lf 7379517383576880857140) (lf 7449468971) (lf 7449468971)) (node (lf 135254360342726) (lf 8634103152771341254720) (lf 135254360342726) (lf 135254360342726)) (node (lf 3514795) (lf 1130494776941264932) (lf 3514795) (lf 3514795)) (lf 864774695634288664)))) (node (node (node (node (lf 1335443) (lf 864774699795087384) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 8486367063997741006900) (lf 3691421747) (lf 3691421747)) (node (lf 48933972287513) (lf 1053952271081635912) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227925) (lf 137999850127398) (lf 3227925) (lf 3227925))) (node (node (lf 1812127763) (lf 810733699934355484) (lf 1812127763) (lf 1812127763)) (node (lf 12685058221) (lf 8633941017687197483062) (lf 12685058221) (lf 12685058221)) (node (lf 195719848542244) (lf 1053967664244621388) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211591) (lf 138002266046538) (lf 3211591) (lf 3211591))) (node (node (lf 12953297049) (lf 8265105201110486532124) (lf 12953297049) (lf 12953297049)) (node (lf 98530627489893313900199942) (lf 1026926274868150330) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833871) (lf 8855491115348650704982) (lf 61030076833871) (lf 61030076833871)) (node (lf 3416479) (lf 1071938082557329428) (lf 3416479) (lf 3416479))) (node (node (lf 11879620745) (lf 8486403088396713525292) (lf 11879620745) (lf 11879620745)) (node (lf 7449862223) (lf 8412616123096857378880) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 134699301928968) (lf 16577650871) (lf 16577650871)) (node (lf 7379400274593406222360) (lf 114361558040656) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 10000343173) (lf 1080947480969445400) (lf 10000343173) (lf 10000343173)) (node (lf 1387137825643986964) (lf 1080962874132234292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 137453652033738) (lf 8855401035659521736776) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227941) (lf 138000520953904) (lf 3227941) (lf 3227941))) (node (node (lf 83418980840614172431630340) (lf 7896026204447548293148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581121) (lf 1026920777310109750) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1026938369496236116) (lf 16577781959) (lf 16577781959)) (node (lf 3342675) (lf 891813890416492552) (lf 3342675) (lf 3342675))) (node (node (lf 15235113123) (lf 8855491083462813499420) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 125351037075514) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194321) (lf 1117012562812010586) (lf 16175194321) (lf 16175194321)) (node (lf 94561892663303) (lf 828753601907441700) (lf 94561892663303) (lf 94561892663303))) (node (node (lf 128654404575394) (lf 1035922479140995116) (lf 128654404575394) (lf 128654404575394)) (node (lf 5839167571) (lf 981890277923520576) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 134702523645972) (lf 2105533) (lf 2105533)) (node (lf 7895981166252251250712) (lf 891820484265033796) (lf 7895981166252251250712) (lf 7895981166252251250712)))) (node (node (node (lf 79791760533807327459983364) (lf 8634040080386325397528) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11437512780695877238806) (lf 963869284760207412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 1080973870188331080) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 16443179096) (lf 3211569) (lf 3211569))) (node (node (lf 84023517546404981246148614) (lf 8043645193033766928412) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6644392003) (lf 8486466144289054965814) (lf 6644392003) (lf 6644392003)) (node (lf 2040049) (lf 1080987063388209236) (lf 2040049) (lf 2040049)) (node (lf 3457381) (lf 6051198665889813790732) (lf 3457381) (lf 3457381))) (node (node (lf 15369281699) (lf 7896026213243641315372) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 1053959967663112250) (lf 14027399365) (lf 14027399365)) (node (lf 2007267) (lf 1053967665586847844) (lf 2007267) (lf 2007267)) (node (lf 5100748811) (lf 101166210547750) (lf 5100748811) (lf 5100748811))) (node (node (lf 103915460010125) (lf 8486529189186280128556) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973385285) (lf 8486484164185122619456) (lf 5973385285) (lf 5973385285)) (node (lf 17248821441) (lf 137999849668634) (lf 17248821441) (lf 17248821441)) (lf 810731504266543128))) (node (node (node (lf 10470137988) (lf 9150620972045170425880) (lf 10470137988) (lf 10470137988)) (node (lf 12953526453) (lf 981884780365168694) (lf 12953526453) (lf 12953526453)) (node (lf 6913024067) (lf 1117010363385823308) (lf 6913024067) (lf 6913024067)) (node (lf 3162431) (lf 1103490773510832196) (lf 3162431) (lf 3162431))) (node (node (lf 10404224881745549475850) (lf 1026906483658948636) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 46734412161093) (lf 8855464076158700388406) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444022773874507946) (lf 131949851967572) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3482023) (lf 101165002047508) (lf 3482023) (lf 3482023))) (node (node (lf 10847144907794593103878) (lf 1116987273641410604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448843) (lf 125352782102586) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 137997836271624) (lf 2023543) (lf 2023543)) (node (lf 8456339467) (lf 882802288551772208) (lf 8456339467) (lf 8456339467))) (node (node (lf 1450033) (lf 8043600170231632674868) (lf 1450033) (lf 1450033)) (node (lf 16510542022) (lf 8634112159970596012096) (lf 16510542022) (lf 16510542022)) (node (lf 3211529) (lf 138001058660388) (lf 3211529) (lf 3211529)) (lf 1026904284635545624)))) (node (node (node (node (lf 1089541) (lf 8265042148516679974936) (lf 1089541) (lf 1089541)) (node (lf 3691405347) (lf 900818886621462580) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769369) (lf 963880277192114248) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 138000118300714) (lf 3227927) (lf 3227927))) (node (node (lf 15944596496403) (lf 8264952078723155656732) (lf 15944596496403) (lf 15944596496403)) (node (lf 35738356244535) (lf 900819986133090358) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789637) (lf 1053968763756265548) (lf 15369789637) (lf 15369789637)) (node (lf 3342663) (lf 138004682096728) (lf 3342663) (lf 3342663))) (node (node (lf 123158188490904) (lf 963856090620674076) (lf 123158188490904) (lf 123158188490904)) (node (lf 98531217821735768159698950) (lf 1116998268757737530) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090855) (lf 1117010363788755030) (lf 132507192090855) (lf 132507192090855)) (node (lf 3441023) (lf 96762929217558) (lf 3441023) (lf 3441023))) (node (node (lf 1515697) (lf 94563637755948) (lf 1515697) (lf 1515697)) (node (lf 62127843418185) (lf 900825487046672448) (lf 62127843418185) (lf 62127843418185)) (node (lf 25233924214) (lf 1103512759717183496) (lf 25233924214) (lf 25233924214)) (node (lf 8043483061248158040088) (lf 891820483057057854) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 11074117765) (lf 981868287690965016) (lf 11074117765) (lf 11074117765)) (node (lf 103915996881045) (lf 981883680853753908) (lf 103915996881045) (lf 103915996881045)) (node (lf 745557) (lf 8412724213885960978504) (lf 745557) (lf 745557)) (node (lf 3211559) (lf 1130514568956166192) (lf 3211559) (lf 3211559))) (node (node (lf 99516071190661) (lf 8855256896282189807644) (lf 99516071190661) (lf 99516071190661)) (node (lf 175926223028272) (lf 1116992771199696950) (lf 175926223028272) (lf 175926223028272)) (node (lf 16175128805) (lf 1117010363385823316) (lf 16175128805) (lf 16175128805)) (node (lf 3539285) (lf 891787497708175368) (lf 3539285) (lf 3539285))) (node (node (lf 55528357404707) (lf 6715425585324827770924) (lf 55528357404707) (lf 55528357404707)) (node (lf 48933166964745) (lf 136347495530554) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057660081) (lf 8634112177562782056544) (lf 132507057660081) (lf 132507057660081)) (node (lf 98961684070407) (lf 101166076330020) (lf 98961684070407) (lf 98961684070407))) (node (node (lf 1417261) (lf 94566456393772) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 1053947873035190336) (lf 6107586627) (lf 6107586627)) (node (lf 1153058959936815292) (lf 137999849668630) (lf 1153058959936815292) (lf 1153058959936815292)) (node (lf 774702707247513624) (lf 936857580050448454) (lf 774702707247513624) (lf 774702707247513624)))) (node (node (node (lf 13490004101) (lf 8265123213309972791320) (lf 13490004101) (lf 13490004101)) (node (lf 1107986675685277862) (lf 8412724202890844700724) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12913288357932669026382) (lf 125351037141068) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3391797) (lf 134706147819630) (lf 3391797) (lf 3391797))) (node (node (lf 13745439023113) (lf 864776898818342940) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 8265123229802647207990) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 1053967664244621396) (lf 1925227) (lf 1925227)) (node (lf 3408231) (lf 666609714825691148) (lf 3408231) (lf 3408231))) (node (node (lf 11611185285) (lf 9150404810258172526636) (lf 11611185285) (lf 11611185285)) (node (lf 936859236700815496) (lf 1026940568519524410) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023651) (lf 8855491124144743727206) (lf 2023651) (lf 2023651)) (node (lf 105558217064459) (lf 91265371193382) (lf 105558217064459) (lf 105558217064459))) (node (node (lf 8707709974640019669132) (lf 8634112148975479734316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544182333624451366932) (lf 981890280339488832) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195139) (lf 16844832794) (lf 3195139) (lf 3195139)) (lf 819738700702728216))) (node (node (node (lf 385041) (lf 1053925884144992280) (lf 385041) (lf 385041)) (node (lf 12953526425) (lf 1053942375476838454) (lf 12953526425) (lf 12953526425)) (node (lf 15772459235) (lf 1035947767908483148) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 1103512763743715396) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 1116978477548535836) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 9150620988537844842550) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175177957) (lf 981902374967394390) (lf 16175177957) (lf 16175177957)) (node (lf 3473779) (lf 101165002375188) (lf 3473779) (lf 3473779))) (node (node (lf 15503646887) (lf 864785692092792876) (lf 15503646887) (lf 15503646887)) (node (lf 5436448837) (lf 126452293746746) (lf 5436448837) (lf 5436448837)) (node (lf 8121147447) (lf 1103473177297993736) (lf 8121147447) (lf 8121147447)) (node (lf 123151745449995) (lf 882802289893998640) (lf 123151745449995) (lf 123151745449995))) (node (node (lf 62125695672337) (lf 864790088797077556) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882133) (lf 8855491103254022799424) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 134701181026340) (lf 3195149) (lf 3195149)) (lf 83571339903000))))))
set_option maxRecDepth 524288 in
private def p26520 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x435670b8e0d0ace15741318dd70b5616a42b285c521aa38141438a8516422d9408884350ffe38540688ffd07f22d6a86ace171c1a17140fa90851bae019c02585ab0b5206f40dc801b037e0dcc70a843517be382c1628e07011640ca868c04b21a1434e2fc8658803f007c01080771b5937562d4812102523752868c02500a9433e0f681e31c6d433625d8528a10b16ac2d49084a0a7415470e81851be1411e2d585a91cd23ff41b98e6700360b2c1f590530301380e70181851cc1372602585ab0b523ff41b98dcb00360b2c16d81811b92129425ac339063100262d484b50a51000602580010d9619140ba80090006411a000c04b0bfa188c00046498c9205ea865c5ab15ce0a8c53b50c98b8a0aca863c08305661834862c6ed0cf5368e0e78da2a18716ac2d4838f072637347fe8dcaa18338dc1278dc2a097418c3165049801e020c82485de8ca31b2c3284df38b5237cc8258e1aa17f42fc6f641cd8262073285fc2871c5d1a4638186908d3f19fc34f41cf8b52073c0dc45398a72149285ec609010542ee70d82871c6d42e685582c0839b16a40e681baa16f17e430050b5812e034a0d5c069035528662d48b1b21322862859c2a3057542c638e866f8e2e19ba327c6ed0c9d42be3658602a15b074c03a50ab8e121a12452d0a90fa2291c05588a4a15342a405480af121942a642380b30f49378619c8de0a14f194400790a58d961792851c53b0a4940561a883b08cdb405433647098e161c22850c60f01051ae638b86b8a13f086411a509d9c9642560d18d8c9bab06f470f4985856e16a484f909d16ad25ce6ef90951baa16c42d689731bae428c164826d214925ce6ef85b10b5a16a482a90a1214e25cc4f282a3130a09b416450a78b6216bc85350a19bbe16c42d790a1214f076c0c28ddca14316a48508972a14b16ac2d481151b7a37ac1278b0315c6114c5765075809e16a481a817520ea3762851cdd71bbe159c2ae85a91b7a098c127909f14fd42864f282ab12b5427e2d4909f053e0aac601509f8b522c0c1518a96a0330aec80c866ca13b0a9c53f509ba03e08ca2e5c58308aa172a84cc2190465425e2bc859e9bab37540df85a9037237626eacdd5033637726eacdd50382376c84ac19f1bb9424e20c8acca123064c1315027843a0aac14547198e361c64813508f84320a2c846c66d0e361c142cf508b9bb213846f24fe99fd235e2843c5a9210d42161c9838f2109421e29484c90a4936968438da51b51388e2d585a91c4a3ff471150898e061902843c1c7038637c22fcc7030bf1421670a8ffd1c25420e026808320be036a840c71b0cd941862d48bf720c2143c601507fa03e167a83ec3e519f536960e08da49feb00dc7fa5021a042167a2ffc7150bfd41ce7ea86d0a083154c82086d080eb00fc03a505d80d2013c0949073035a18fc38a864a8c93417432045e7810e071c10245dd8c7a19142ee85e70bea1a74324507b8c16020a324c64900b141e63818698a0ef1914365869ca0eb04840de5073825205da838c5ab20df16a41b8506d80d2070c0438006a0d73ff47455069872e38b2000c0550002034a103c2070105419e2ff90658e2a195a831c7030c3d41862d48c0717fe14545fc505f8c3e4176381860a840f183c103865b8bce196a324c0050631001e0f485ab0b52080c8198655000e013402885dd1b82372c3248ffd035a13846e6505b80ce01a46ec502f820e40ba30dc7130c3541660c98e1ca0af1bb431750558b5204ce09981bca0a7129418f5043a08618f2828d033205a3a8a827c7130c79413638a862aa09704c40de46958e261a52824c7150c11188631086ed0c85411e0698055208b186c821c7130be9185638a8614a0831c6c37d503f806a01e281ec5e70c8940ee7fe83f8a0731c74373c7170dcd40de32280830bce183a81ac12902e940ce1018083206319543898606a05f00f403a502d8b5616a41c9838f0deb3a3c7fe8e988bdb17b437a4fd98af217cc2e4466b8af23f622f8c5f10cd540ae80b85f38be61c62814c57b0b39409e2bc85caa01b403433650258432408e2d09021846a407e383865f8e2e197a80ec575203917ce2f987050b414076111824284df16442b885d104de169a80dc5790b4140662f98680a02f16142e550158be61a0415e5013857a0954333c6810cc31c6c33345eb8cc20af42f58684a0231c6438d865ca01f085c11a49d181a20952313c9d1088a26d22f7c5ef0c4d403638d87048d831c6c360500b8e161982804c20105810f061dc83c10602003c34687130bb5401e2e3852f200b1c6438d86eea00716141538252a003004400c83069de33bc40e38f7e9fff0b841b64ffd85c20dca7fdc57504ee0a441204ff98c7a1c4c32a46778e2619da7fbc2930b7d3fd607780629fe71a6c7f8c6ed0c413fbe19584b1096e15ba7f6c55f0ad20fca1d4c38507512d5e2d48b8487ef15741f98b5687e30fdc2b083f09fd711a42df4fe99b2610d46ce4b578b522d5a7f3c2db06d93f9616c832a82b705b40ad801c9fc70a542df4fe1826606d27efc59f092e3f7638386d38e2e1b4a7edc56d0ac209c40bf825e9fb3167c2e48fd78e0a3f5638d87189fa73f4c66b83ff1a093f4e202841119793f462bf85a09f9f07f429a4fcd843a0a7c1444fcb826606020e4c1fd03913f261cf83a31921) (q (ReplayFast.packedGroup 6 0x40b404186070e26195470181b98382080a097c01f20aa0acc82d804b0b5616a416b812f1bda42fc6e98ea3012e40b404186090c161c54381862b0d3203ec21a8e991ffa0dcc74782cb05b60fac18b83391d0104be025801f20aa0acc16b905b0b5616a409781cf09c206bc041860b0e061a640dc82b51bd637947fe83731b7a378c16582db07d6378418b41b9835e171428a804b0b5616a474b8ffd06e63a2c16582db037106be2d585a9072e06ba15ac2870b562d9400f905520b6012c04186090c16183438a87030dda18ac34c867b056a092c1b48097088603da1b4c01f1b9237320e7d05b0b5615742d485651bb241a40418dc11c5a1824305860d012e171438a87030dda18ac30f86c9039e38947118ffd07d60fe406d829f16b5073e2e28097086a03e4224845e825f416c2d585a912e62614125812f20d237047168097210617141f58d31086a388a097c5ab0b520a1c5ab85c10b8a0da4097864b0e2a182404181af872a073a097c5a9036206bc097812503fa2e0426b84d117063f7c5b843698b5616a42188b6085af415482d81ed9bbe39d470f8e7303da371c04180970c121c5431586a505ae138421a80f9089e0da216bc1ed0106182c38186990b5616a473490471ffa092c73383eb21050b163038082857341c473442b3a19e079c70f4251a06208220f6c5ab0b520e3c1c98e691ffa399a0e7d06b1d2d06e625a8e7c824310d471f407589c22d8200fc01f009616a46de8dbf1ba2019c03a90c3024237040de801b0372374c0f981cf039a022c0428da31b85073e2ae8565094a12a46e583f3066106e600f8dbd1ba216a40908dc11b7e06e4861807500ce012c2948525094a04a40e681e5041a370a0e6d03702ed048600f8dd1218636fc03a8dbd00ce012c2d481eb0242374c2948525094a05dc32286cb0c1e020c094c08b011a370c29d8dce8243007c6e88dbd0b5616a48388dcd086a138469885c51b8d01d62d48121025206f46e0401f8ace15740f6801f00ea093c13182d704a20734042824f039e025c12781f1009616a415c8287056605ec0ba84a50242048c29481bd1be637c47178da90b8a42b40868a9c856716ac32286410d961c0c311867901b60acc22a84571b4e045456f41cd849e0b5c04b806703e2012c0e781cd024605d432286410d961c0c30786230cf2020c06d84590565073e72e8e45058a369c0e78a6c84a307b400f8075049e159c2ae826305ae07c4025808b04a218c4751806703e216a431e8e2d050e2a1428d8a7e8c7b16ac2d481bd0372006c0df837320660e4474b4631809607c4127808b04a20b5c03382b90c6217141cb90c68c6316a482890bf037e06e2128c5a90a521494252852b04a205ea16bc1f10b5237ac83a863d0c821c4c38186550cf20acc2e28ded0a4a14ac29c8ddb011608220e6c2b9050e37cc0e682c51b4e2a7407a8453115e043c54841cd9c3a07346fb42b98b5637bc53b40759bbe07b46ea8e73003e012c6eb8e4b00ea0b5c73a85392182022c15c45398b5214e216bce4b1bbe019c6ea839705ae067c86042d783e6012c04580830c0e182c38987030caa190410481770a561424252906080eb377c0338dd5009616a408682c52182022c0f282b91cea0e5c81981bf0372387c83681c11b5a01d46fc42b983ca16a42948525094a14ac0bb82519ff2082200fcdaf1bbe36bc73981ed0b52375c00f81e503d607cc6dd90c0803f375404b8067009616ac2d482511cd602341c480830c0e182430587130e2a1c0c2fa85df0c5619040bb84a50a5239d42548e671ffa39a421a80f901fa007c165800506560ccc02c401f8096007c00742519bae09441268dd5012e012c16b81770c8a1b2c34e86311cd20e3c21a82b88c6316ac2d48ffd06e6399c16583eb07260c7a16bc55d0b52159425285291cea12a4733835107e60cba15cc0670096183c2f28631010603e404580fd003e0ae4007868305aa0b5c37ec7170dfa154a6ebcdd50096375c0ba86450d96188c85a80e31cdd375e2d481e503d607cc71b8dbb9c3e39d40dc820d0a4936be0f6804b0b62159c2ae85af0b5207c41278263219626146eb8deb00ce36bc722808b0002037c6dd851b150a0a1c07a8e2d118206f40dc81070262078228dcde902f61914365860f0106146c8438ea29bd316a46f44daf849e07c402585a9039e2a146d786cb0c8a05ec6f4c4a50a2a14a47514daf8096188c85a80e31d39073e03381f1009616a414380f51c5a06f40dc81cf024206fc6d78175010a008403690af0c89375e12790cb0aba15947038de90546375a6f4ce0507ca37a2702c55d0aca3812703d0cb0aba15946f782a301ea23040878af108a238161f98adc9bdf15742b28a851baf115c1f98a7483db16ac2b3855d0b5215946eb82631c1a385c0f68207086a38547fe83731c260fe400d83eb037a38141438a75054e2d6a103c5ab21960a7c1538b6483db385c8428e0d0ace15741318dd700ce012c2d585a921aa3864292852b03da38140de81b9003606fc1b98e15086a369c1078e070116079c1034da78b562a3c5ef82ab162507b670b8e0d1bae16ac2ae85a90aca0a1c0f68b21162610d422b8e1520762c420f6ce0d03da16a486a8e190a4a14ac70b9085021a369c70382c51c15369e6eb80670096022c10381bf038607046d380751bdd) (ReplayFast.packedGroup 6 0x7320c1c04f03050f062bf908e877f0efc1e041eb80a21772004c387001105d60f5905c80b3012c02c40558096015202dc04b00b5015e025805681ef019c07b4071809e05d2032c06500e106b603481ac81f3019c07c40fb80ce03ea18dc05106350c66028831880db0194036431780a20c5a18fc051063d0c76028831c82f3013c0bc417b809e05ea06dc04d01b5035602680d481af013406b40d9809a03621b3c06b06cd01be032806e8ca71c2c370464f8e161a82325c70b0cd1192638586d48c8b1c5c32945a78e06169a31bc7030c6d185e3818616858b1c4c162455d8e261572320c68b0d1118f634586748c771a2c33246358d9e1af2318c6f70dd518be37b86e28c571bdc35146298dee1b5a2f0c71b0bc1187e38d86e48c331c6c36e43c38cfe0f0a308c67f0d99183e33f86b08c1b19fc349460b8d9618ea2efc6ed0bbd182637686c88c0f1bb436245db8e2a176a2b2c7150ac917a638a868e8bcb1c5431a45538e02154a2f1c6ff0aa5178637d855287871adc1e145df8d6a0f0a2edc6b30785003e2f4800e8b83179400745ad8bc6003a2d3c5e1001d15962ef800e8abb176c007412f809e04ba29dc09701a7013406942458aea0912123c575048d13c62d484f0887316ac21c44f58b5213d221dc5ab087510de2d58436894715cc25144f38b5213ca27bc5a909ed13be2d484ee848715d412142498aea0922120c575048114e62b885a68a370b841944007800e366225ac0071b19117e083807688b3122c00e43f9807a01da1fbc29303b50e9e832864a86e700d403b42d78c9e18ba15fc6cb0cf90ad633f86a883731c4c314419180ca021c0e3802b00d9063600790a50c89062e0038d88830b001c0dc81851af206446ee41858372001c15a81b9032a0634143818b0372415400382bf05ae06146c442d7800e36142d885ab0b5e35f40ed82d6857f001c7f4418d8372415482c418b83720634003818b1b110ad66c681911c95094619283f4837306e46ee8007034635e20dcc1b904a10ace003909484a3001c84e4083810614b412841b9800e0afc1598007037236740d18e5c8373159c2ae843504c606e2159c5ad056616c41649087034609b415a42d7838225aa0bbc04f02ed0afe6c981a31ca50ae6306808285670acc2b3855d04c614e40d082b5800e16ac6c08d771b423fa46ce824f05690ace00382b2856b171457342b383423632158c6ed0c3109d629683a6840f1a542fa41ed857e1a2434586f91f9d06e61038da683630d5c1d841af89561bf436f41838c92020a097c1eb206904a634b81218e2a1a92088c08320be035203ac0830c0e182c38987030bea1a6403a831680ff16ac2d4837280eb001402c4001849e000200fc5f90c990026025833d0631001e2d48007011602340048ddb1bce41c485181ae8013001c046808b003e16ac2d4807f20e204440048129024239cc74b8ea3050e01d2090c129022241c42d585a9025e2d845b281210b8a07b2090c1110b5604bc00f80070116023403f80091ba604845aa83e51d3d04be094801f000e022c046807f0012044483885ab0aba16a42b282871b8e39d473484e107e641f47374129803e001c045808d00fe002408890550b56387c6e08e2d1c5e17140908cff07ca38a2090c55d0aca0fca004c5a90a4a002471e853b1d090446003808d00fe41c4045801f20aa15742b282b305620b5c1438121056a044474b85c507e63a4c1f28b5a822301fc00f80070116023409082b520aa0ac4159828705ae159c2ae85a90aca10d42708e9d07ee038c3fc811102262c6c5b48985080a097413a8b82824316a4292800902423a1203fc01f20aa16ac2ae85a90aca0c441fc812900fe04bc0d8828716c22d540dc84e120e2060a0dccea307d6374a0d8c5650aba0c441fc85ab0b5239cc6e38e7507d641c40f68cfa825f15942ae831107f216ac70f8dc11c5a38bc1f585c519fd01fe09480070116007c82a812f05720a1c8388183086a01fc72241839d323a5c2e281b880ff007c82a8007025e0ae414382d7012e04a403f905b05a610d475184e10362060c70042b99ce610d415c42d7a0e20b5a097ce2d086a41c471241298aca157418883f9000e0234045801f20aa16ac2d485250252116409784b50a7642ec22f8e44896b16ac7358e9b050e117e1f58b54825f001c04585a90a4a04bc090c53b1c8a41c4090412f800e16a404685ab1d3610d409744599c3614ec71341b18096009409290a703610da6308808285af374421a8dcc856b3a8c21a85ab0b521bd2159c5ab0b52399c7398ffd086a39a2158ce23086a38b20f6c4e11cd1073e04186070e2617d402c4007803e063c00341b98aca157418883f90b562d945ad843507d637320d7c01f20aa25cc8458dec825f0dc474840098b524332003c007003e064c7194007803e002400f905520b6012c15981ed025e007c82a82b3039e001c1c881ae800f007c82a82b3025e073c82d804b0106181c3898655000e17147168e5d030a06e47004007803e415482d82b30096020c30686ed0cf604bc15880071b820a1c6de4007803e415482d82b30096020c30686ed0cf604bc15886070e2619542fa81cf0b6216bc0038e1d20a6061401281db040601546d280df205e36ca003c01f20aa416c14389730352001a0e7c01f20aa416c0258e2f1d46))) (q (q (ReplayFast.packedGroup 6 0xac0324dc3804a370a344c0890d11419e1c2906696ab0a645aa427d853209f284ac2a7202d1b9627d86e4a11f173c6e54e13817a384a845c4c909b20caa0f5c4a903d5421e0338069036d421636785a08a470b3418d431989da148a0f5c31903d523ce21f88f2a1070ffc1db83ec91e7113422588f29ba33744798507d81661f1420a87d4a0eb1e6c3cb84150f51160e2c3857d0b0635a2836d06b087e112c417506b907e110c3cd4c4b8c42313c2848c548c43143c2858c4a81b3188406c5069824607c4038488f9116223c17e888c8913122400e45f38af217ca833c2cf06ea0d9a832c4b30655394e14b8e529fef0a6c2e98ff69b0b008c6c250618a1e172438f864b0ca6094c2a784ac96cb11bc5c1850f16c91ab62f2863e8bd30d041c0802d01120e1c16686ad1c8a1a5c83c85e90d5e0c0420983a48d5b0d041c0802d0112100420383010d5a0e9282fc401080e103466c505d80760d6c0314e1f8af611bc70f859ea0b711bc770cee10b3d38f62548e3c8be717cc2e35059835619446e450558c16053a829c3eb01a941460fe82c0a08f0bec1fe8fb6a08b04242df4065838e019281dc70d0b4540de22d86118c22189281ac12300e140c60d48fcca05f143c255502d8a1e0a9c6df502ba0563adc1a28f88a0570cfc19b8eb4a027051411c900b9bba12727fec1a71f993fe638c90968caf179432b4ff78a0216fa7f4d07f201d14f629e83b09ddf1c1c32f900e9dc31784382400183e20002751c65f04713a7e19c8f8a9d3b387c2d14e9b8af2171a74cc2d306cd3a5e32f82329d2711bc24a4de59bca168a748c14509393a3e27c836e9d173a1475b45eb8bd6427a18cc00d00060c62742c33d06863e2235ec6bd00dd3a0628185be8cff085c33f4e7d8e162e0a739d0d3040939be2f483009cd7160428790069cd30aec733c6410e45397632f82349ca7140c0b587038e0609020e6c1e5039907ae0f581769c8b0b3419b83169c7f048c71ec1f302ed19a61d286690d5d38de01a80628d230e141ba836706021a443534e33886a03ea06dc09701b538be1e38e2d85d215ba714c6dd0b45389e5a7844b167913ae27582e906dd38966658e238896320a3e6c7cd1c461e8405789089c4702a405988428f9b1f3445080ab1485387e38386d30929387623884751929386e2cb856e9c33175c7fb47178b221afe13985388d770bec35d83df0a9a154424d8ddd04691aee35d86bf0c5218ec38b4e1785f6385623884949c2709a46bb4e0d85f21252703c59707dd3816285878188e21e042714e038a1211d42714e01854e0af203ec04100f937e60fb85309bef3abc7a783391ea1192632486f29be711c424b870b8e161b6a6f8c15d049137be1cf852e9bdb0b4c8244deb9faa17226f4c1452131379e28385c89bcb1c1c32f909e9bc7106405790229bc315fc7ef4ddf892e377631486629bb71c1c2cf4dd9842e02a411a42518b2609426ebc2ab0cd52746383865f2131162e2c589d086cb11c40d4836509d1375631886729ba711c424b4dcf8afe373a6e8cf0d01fe3bba2f8c5f104a9373e12a85a10be317c43884dcd8afe087414f90129b97163c29c41378c961a1415e40d3a08a034a09ac135026e15ba6e4c06903c642822a2c2d90a890e3e035838f0589371e0f8907a9b87048c0a54dc1817e09226dfc5810b9136f67c683431f2d36ee2a183b09b6700e403147198e321c126d7c49d1b5b3f742cf4da9889632c26d3c471093536962208c62990b112c6424da38d9e13926d0c5311b3b17b43864d998dba3f426c9cacd087e2b8a6c6cee101c63b4a6c4c36d09ed03de04b80f68cf700c433d4d85811601526c0c5650bed04460268110874f078c10183a7035535f60f18125038206b26bcd067040935de1118299048509ae2c8826b0a7134c6805868499f70aac8154b8388de125a5b2c4ad16af186436845e38bc614c213ec27d16ab02f4121498582ba0902065c3c5087103160658011018925ce28585c892d713e42df47f985c20caa3c0c4950ee71924374471b8b9a16fa38bc237061f153c24d4305860a0054187471580821c4e16d83068e1718ec11947038ad6128a146c2a305191c060b582468dff175c23546fb8ba616fa37cc217054e095237bc22304891bd614882428ddb19c4805909e8dd7165c12e46e588fe13ba371c59707e51ab62f486ac8dc31c1c2d046df8baa16fa240c48309020072273c06b00d2139a36ed0ab05791b5e3b9844b0f0106de10c828e826304c40db46d580d601a436446cf8e121ba2366c20b05911b2e38485a08d9311c427446c5808201da35ec5ff0d2d0c6618c86b7840e016235ac48509dd1ace1e284368d1f13ec34746b1808201e222cc48d08b11aa617282e30add1a9614c82408d47182c2e042c785be0c1a161c2c7058616fa0eac1d500f11a8611182408a8b0d34195453fa16e01ba097d03d025d074e2a2853f0b7d00fe01f81d300f11a6606180cb01320902349c2cd062d178e2f685e28d1f11fc27a468b84320a22344c38100dd19fe119865f0d060aea2a0c5410a7a16fa33ec2d9060d19ee1ed80b48cf302d433ac2b10b5919a62fc805883bb13f40ed41d983ba16f40ec466585b20d3418545dd85b20c2a00fc01f00b1117e32082bc85bf0b7c16e856e84c300f422f425984b2158c13041cd809e) (ReplayFast.packedGroup 6 0x152e2a58496a3a3164c2b78489890e1222684c3ff1a111c662bc8718a07740ec24b51cf83ce023c81946cb8b961b2c38f51cd880a10444d7470b8e16369a8e5c15502c600728e4c445088e31a26f5cdeb19a141662228c5ea07718a481d46e183c641621c8c57f0dc10d9e1c88366a38f16747ee8dd2a38b10641ff8850a387111c415519b85fa0bec60c4deb88963222377cdeb0ddd4456153850b2229182615c860908b51aee05786ba9cd307f47344d419a82466c6a551c18a16430a8dfc217015e08d28dec44519e546c60a291b0a3770bec6344cfd88a6115467e49b1887a11144d8484f88a6115442750c3a18646e623884e49be7085c0a28df283db07f40f651b7a35a0aea8dac2bd236734c411a4c5f888e317a8d8c2171cf9469e564884301a232da282c5050b7d46968d28c1f080e206a618d1a71862100440f50d58afa43528add15b19a946be20e8c2ca35b17b434351ab84f22d528d4c3c70add1a5e28591668c2b185434b51a787fa105c42851a58806107441e407980f2010408551a38a16439a8d0c1fd0a61467e30c86ee9927324c66d519d8896323a8cdc5091a85466622284471451465e520844b145d32468c98c90a32b142c860d0c11d35464e222844718cd324666c844b192146462238c62a2d3142c8b4518fa2ca3674814407980f2042a8c6c50b0a5d44f6009801b060d31ee63d913ca317302c2238c22a307460c8bd51898822105420c881e9b47368c2cf4adf887e111456f51878afe15ec56551858b0a17228c1c413082e3112830c58520c1460610b857f04a545f68be8bb8a2ff15ec534517d88362e3a8bdc867104e103c42550d588ea142488f50afa2fa42bc86a917aa2fb46048bf917ca30332d466c8409184545fe1ff8415186145f662283fd1a0d45ee65f8403185945e62bc857f0af62c028bbc4750a121392527ca4f14ba114452b4a4f88aa114c5275175883e101420d881ca2e745cc2068421186145ce40f840910a145c62bf857d151945be0fe82baa2db142c74d516b9cd217228b4c1fd22cf368484b51658a1e14ba8b1c1c10a61271e4e3844113494586189902ea00f0e8c2c0850f08aa401a8afc1450af2457a33fc1fd028a19fa80fd01f0471457e84b915d9fbe1c1c2a78e969d2305146d78e910a97152c3854d239a46456e223843d1901348e691844119194566223843d18f92f568ac8ba708822f528acc43d088e2e92690cc89088234828abcfdd0b3945560228308a02f086c11a4d3d8b2615ba496c2a721de118c15e8e67202d23de4968447089223da496cc89089e24b244fcd3d088e327244bc897145e113c44f4897888e112444b4a319462113c45050398a2a440c81c8dbea2a72b1421e8ac6a2a31104477514f955e1104562514da29a10f42218906a29b330c2248904a27f44fc667514b88822e822a3c50703ee151a8a4ccc7088231828a3cccf088231a28a2ccc50882317a8a1c2a70cfd36b66d68e14a2831104633513da27a110421e8c5ca27f10f466d513d98b6111c66150bba176440a89dca3f088228a25eec43f17b924862268920a27310fc2258c7ca26f02bc7515135887e11146914921887e11144904a2d887e28b2899c43f0896321a370c2170dfa1b82516c44b145931ee21f844b088a31ea649c44b192544c605587d6a25f113c4cf512d9452113c44c48ff889623fa47dc44b11f51aee20b86baa257113444551298896113444b5127889628c2892c44b1465448e2258a3aa23f0c4c204911f0b41448630c8704a23f1c3431784aaa23b051488dc46f0af63f7a88cc2170b12178288bc4750a2a433288ace6921cd444e2ca825e9c0f0f147034797815e1e5a888c1452137426c7e84ddf9bbe4412887c44f18bd443622588f6a21715ec2cf510988e242c2883c145220b085c1194e2d85ce38b2680c3ff08223402881c4750a2a138a47ac8f5220223bc2238906a20311242278c5c91eb112c222844d11e943fe488844f18cd43f65d0844f11a543ee10681da891f07dc0ed42e985d2123a1b7c2e106dd43e628a8dbea1ef117c39150f582c2076a48bc3ff122d426e10b909aa1e7427c11a821714f531461498c509d473a8c2d0501fa03e168a365c5790d9543c613682589b330a7c6cc50ef854e3662876c019002a031a11bc0af042e08da875c5710b9e16fa874c3c7003942e685c85a0a1cf161415385c8a1cb175c23583990a5d3b8623a857b1dc1438e1519097201a1a2a870d09f203e425a842c57b210a380a860d0c10e3d310e20884151885437e2878fd8a1bb1b9c378852ea1b7160428785c6a1b333bc2878ce6989b142c28a8c4c9a83142c28a8d40a1af142c28a8ce89967114c22a8cb28f5702cc05787aaa15b104c85650d5880a106c60f4ea39d461c1a869c3c90add13a623884e91c2d36f6855859e8ee736f475d471b8ae21c6a274c77309d1433e2848cec8e331c642d050cd862612aa628c20b03c118863108c50a1973f5485f50c78a163f62777ceef1fa1430e31887210b9143063849096a17f143c6df50bb8d9e40a285bc40f0822312285ac2fb1b5d42c62bc8fdea15f103c20883fb187142b620783fb1039429e202883ca14b0aac81390a3a162172284eca670a2a29aa334c08d0cd133ee2c28cfaa05f16048174691859e1a426e3c04f1b8d420e2be908280cb)) (q (ReplayFast.packedGroup 6 0xa22953c50b09c94a962278064a547026c21c46a184ce1a82689c51f0d6921de6898877080233aa950cbfd16320aac54a41eb872a07aa80ccfcd053e4062733ce671c0136766ce8534a53f025c06a43a7812e03e209ac13503690086010805685bf0d8421b401180220b7a145c21d0515020e0f48082861304940e083a685bf0064184422d8036006411682dea53b01a40f181c120654a6e0918176a5331834302529785c20cc294ac0cd08b549b627d926ca52701340278256a0cf14bc83391e0a2bb38dc0d243f78a020fda72ec0af1cb9152e8ae85490a9545768ae859e9ce7022c7398058a52311144cf46cb880a1b2a947c9d5003a02e4121528d8ad210e24e1c56d0ac60fca363d1fd1385116e22d80f9209a1b1a945c50f1bad4a261cf82f90c9314bc3248494a50f2d9c1558ae8a50b1c7439086e70bda380c1bb8532a50745f48b352818a1e2e0c3248530a39f0e248e7527f82de096a93ec62f0e4149de1489276a4f70dac21b5073a17e41cc5c1527984ca407293bc2650d4149d604783892065496e23886290c62496c24b50dda1ba138a5f0cbe1088a2eea13ac08f04e949ce16780330b59073e02581cea4e30f9491c4e4587263912169c38d05a60c5a937c077002a0db2936c47f09e149869308682a4d73d5c1278f84a4d3022c02c42a185420aea933ce67196549960b984aca4c319bc93052638166403a930c219051517ce25485f29b3b36742cf4fdd97063f748144d819b02016292fc21d053e094a92ec6d30dce2e0c92dd1b90276069c0ed517d83ee0b220c6c123031a41a25b2c58116c9453614c917ca2031134880492192424532032c08700c949661a88dbaa0fb02ac83e52578686009c02b427d93aa09f292ac0452002030a929c03700c5261614b8984a4a32b342258abaa49f0a5c2df524d808a0c1a925c6dd0b3d492610c90238152408a45ec8bd089e2aea8d9d1b31965491e7838ebb01be3c920dec1bd03bd434e151916a845708ac86950638c5a418c06d4f399e722e942258bb6a48b0a8c50052318ad6157c12e51f782fa04e23ecc2a30fb1472621b8c7aa317462c222844b182146a6617843f1879452e28f81bc818f01140634d15a46230221e3c3c705d5160e2cb91a882db160c68a415b82da056a7b2c44b14993cee8fb83ff082a2e4279cc43f22953ba61b881849dcf25a422589669dc7070415d4c9383821a2a5eecbdd178507168e48c928387070c7b28ee9038a3cea0e1c1c30382071c77341c39dc6070c79c5243854e0a8c4a65241888a111c5d0523f853e27f270dc3c51c351a260168688a47b0b6c00e523ba45a2c9c20a8b46a45b104491652398122035291bc20f03c101fe03f8184a46b0b9c1b644338cde1bf4219828a82b70a640ad52338ff20fba913d22713d11be62c286f8a4632e2c14f8b0899670a8c15e45f18af217c480d415b82b627549184a83950632ca918c0bb048548be1518a6e970b0a7c5c25175964206a46015173a2ea45ca916c41b164948ae5e182a316a148a67ba8f3f03823d9a913cd6d03522e2a869c59721a548960da84f4a35f02ec00e5183932a10444c749d5844a089c00e422b845208aa4cdc99b13aa103c4de422b8456007240fc81f1036107c611481f8832104440f4cb3963e0aac54d4851996621428bdd18322f646bc66c52239766111c5f551f39f3217147c14815a3e6205212fc59704bd46965a99099149945f605e824894eb0a8c1538a7497d345f45ce8bc3081e2fa28bed17d082a10445ca485f85460a223ffc29f0ffd214665a84571985213e427885f08ae2142856d0ad23494886430845110b9487e58782ab15152a0e15382a315054876325871ea437026404d856ea43308ac12d521793a2425a908c2a3217d0e761ce9210a42b0f3421c4d158af634528bfc59f212e45fa909c2a30cd527fe4f682ab13fd484617b840f1f714836908920d082e0ff442e5211998221342058c2e902b20545e151f3a3e60ffc8f98419100d483e220882aa41b30ec2008828a3f747ec1ff841910ad47d62068848a3e72ed42068804a3e347d48f951efa3e247bc20b840118712f4667a88810802346a40acbd108022052901c5792405482e2859209854e19aa903c6d31c2948163e484211441480e1eb8daca403480420a84190f6548064c784210f69208e90084150832208a900cc290842211a8ffc415084220f28fed1fd07fe10643db51fd935e10343da51fb9976103442351f9a3f210541ff8990a3f326bc204898e986b47e420a83ff186947e66148409197547de5c78409176947d68fa885707fa208a8fac417080230d28f9ccbb108e102c61451f1997e212c2058c2ca3df209c1fe885a938726f44e184010f79402e8058232932726342208992a3db11c470651eb8af215fc58351e98b9e1c5a8f3c213034947960be825ea3c70b6419651e188e2138a8efd1790b39477621f844b1565476e0688f24a3ab426c5575147854e0aea717c3c71c5e0baa89dc50b1b42406a866c2fd23a9291e2258a46945b28b489d4f498a124332778cef11e9136962258cac9903320421f8da4990332042258cc8a26744cc8a351d98312097a8ebc1fd22d5172673385c8a2830a9c87b90e6990b321421f9140990b321466651d585f6306a563c405196d2ad6563844b1569474e2228447155d) (ReplayFast.packedGroup 6 0x148c221843f1191148e465844d1689118e14b815d03b50fbe15185c91965028e10d80a304690e86151926119650c6e17e8e14861f1f043ef80b30f210bce25e84dc859b1b4c1878e9681af024406b42cb8afe41fc882425f8a9e08ca103c6950d8500361ec800c8103081c169400d801a15cc2b8857501021f2451e8a4b1486108451084d9099a2934524825f14890206040800d2386020420f8571232602020c6c3a118cd0206040800d0ae233644208421103e133466980ad0142442c383857319a23174237857119b215ec3be877f1c3e3f7c1798231028216b437e84410bbd0206040800d031a0b2c42685711096425c38886410236201465987f285970204006809d01c203941658e371ae90b2e2dd810a831b00342b9857109b2063441e8843109621242668845109a097e237809f212d063605080ad257a06342668cb8831b00342b88cbf0ae632dc95991fd22161c44320818d03ee082c1608814831b15cc65b8571197e442c383866f22360504118813b1c3e11bc2bd800d256647f43bd87790b7616e40ed81a718b20bcc0078b43036e1bf421783c282f7149c27840a785a21574007868d07861104180409f8e1a18bc2aa8559014d020600685730aaa15d42ac87cd010205ec16580e104be4b0c210809f0152238c26684d91216244c487846f22161c3431780a7a05e0c441f7409fa586092c2ba85730f9a1d0444c873f1442029c04f84cd1b8a29141368a4d22fe15ec2378a0f0e0e1c3438886d30c5e190415e84d91492143c5c1902f1c3e12b4166818c859700342ba85730f9a15c418d84630f920f6c1654463801a0c6c059846308922102231c463099a13242d98493876211aa231c00d063602cc39487272586028c05885750ae61f34422857b08de167c38386d31706387c11881410dfa110c16883c3001d0c7e706882a863715d42b987cd0ae21e6c3d490750f1e0f6c1e884cd0f4611bc2bd859f20b61c1c11886d3093105ee00685750ae61f342b8817b07a2097c18d80b30f5241d43c8857f042e133482d87a2863b410424a431b84be0f6c2ba85730f9a15c43c782cba0fa15d42b887d5099a387c3e7425f8ae215d420c80af015622a20bdc00d0aea097c0bd87c901c203946e281a30aea27cc6c58a4d0556281212fc79b01c203946e288b50346362c48982ab119105ee00680a90257113c41540818aea346c48e8419120602a451e400d801a09fc2dd85b301020684164408184fe0274079400d801a118c02e8081258e15cc18582db03460b2c966857109ba06740ca81a1094a37d47048e311c9e394409181e5071a05dc83b831e810300340d18463259a0204726834107623952040c00d0102068c7264081801a118c96680dd0ae6156c2b8857507b6307c6168a21184a152c0a084930462068c26e819503421294704825f1c622a840f2857f02ee167c31f86430e0e181c37e8423087a025416885da801b03746bf92cd08c64b4c6ca92cf010204ac02d85fb0c0e17d4827869504e215cc2dd85710b7215d426e81930336067c252800d02f60f6c6168a21171e309455084230afe167c95987070e22263c3378641256a48b20bdc4a51cee383c6fd84b306364a6a095c345068e39e2040c4631afe365496792cd01ba15cc2b8808102560d1426e84b90966066c0cf84a51c1e39fc6fd8e391c7e410c6c2412b81ba35fc966846325a6016c2fd86070bea413c0408d95259e15cc2b884dd097212cc0cd819f094a04ac70783db084611841d6412b8ae615c418d817702f604ac0918dfb07b630b46f08c24863707cc0f28e468103118c6bf8d95259e4b3496980dd0ae615c452a805b0bea1a5482784dd0326066c0cf84a5001a38446fe8e3b024607940bb400d8a460c7418d8e0f010200340bb4d9588c6365496452d5867e0c1473b52c98ae6367e1828e4c9b2b02746bf92cd08c64b4c06e85730ae215d41ed8345185a28845c78c2500b64b242fa84dd1542152c34a904f094a4b2c0a08523054a393c0bb84b91c1135fe23192d525ae361c6c783db1af64b342b9857109ba129406e8193033e35fc6c181e5024605dc32186470c0e1a7c96c8d9f06820ec46ca4d9f8ae615c426e84b31b3e360c61584230a5a11841d68d94a5b3363c6c88a550a454b5e23192cea5ab066c6c352d38ae6008c01892c4a5a30f64668486988c20eca231d2bd08c51af604482d306f21af2231c3d902264b342b8886925a232fc2668cb922161c147ea8cc108c6436a968c3d91969495e0469256923b15c42ba891ca59b044c96652cf8ae60c1252aca551cee393419f81a31b1d295619b83451c9e068c6c8491d94aa15c465f80b312394b362aa85710ab213641f990aea59715fc92552c984e203ca2eec03b0bb94b1e2b985dca58b0c146c752c38ae215d4525884b01522442960c911015e22a295fc44718c1317e62f8cd0a57b15542ac83f2a44310644294d1b8aea1f2e3e5879d016620f2434c5711fa6346a427c84f244221a2041c08f01054aee10c81a9051d4ae627e848509e1368e23a85091b454ade14086cca56b0a7c7e682bb091f069c24752b3828a152a868c08b21a147168e28840845708ac00e5235878a48d24c1c98b130642fc4c352b18116078c09280250382080c32b814aa55f16ac2df52ad888223c2955ce17082a455a954c2ab043a)))) (q (q (ReplayFast.packedGroup 6 0x23765e1844d11b949c6489844b120149262268a4c8fab1f5496080ab0152292a3eac84b0f5202cc3ea523f854e0a8c4f55237a47e2822912c3c507e547be49e844d19f124be223844f125d432614f828aa06f2cbc2088b34927324e42268cf29f6f09cc6e54fb5977a14545df4009872e00223c9cfb5119202bc3c94fb5816602a43f94edb831e04cc0ec4ecf8af24922728c44d1185391e7238e508b970aac2e54add8afe15e456e4ecd8b024b3a752c1f11d493b2e14992b684eb0e2c13a4e99871a3a6229dc3870a75176e13c85da8043021401043f7841e0fda764c0e124e139161f18e4482db166c0b646478a02191a689c4f91a2506f614981bc9c7b13e49124e1b8afa447a6bcc5ab1c3505b62bc816c8c8f0a4c91b402b903a47ba004d0372471001600480051dd500260918e3d209e17d40158ed71d7606440d08f74800b048c71e90890cb207cc09d816f000a3dd40d2808f0a5a3b6c81f4005895238fc82785f50012001476b8d78801312a471f86470d3e00246bcc1a11d7507d60fa90c880db021c6bc806c9d8f3b1c765833f06760cdc7644ec79d9e3b1c1a283411d993b1e7da83471d8d3b3e7678fb69d173a2c7c8441f996642ac20f52e7853e4b82073c0d101cd4b9614d85c8a5c7173c29c52e1843a162a6d0cda10b3d4b7e287866a9f7f0cd47df52dd82fe43c296dc50f0b021bba96cc0cf20913a062b98e80a3b710348ed4a47a4be05d47e64a35948e28d27dfc46f09553b3e7678fbea5af051473e52d39a6e03d449e52a5a54a359428a8d6aa54b142c2878d60a51f35a46b785091ad9064631f85ff254a0642134c269251e02fc80e52cf88ea145425651ff9982106442e50ad88de436c65ad27d205d30c629384ee8ddf1bbc29746498a1e192240ec81d081247fa40ec81d081a106460f481d90360ffc40e4841a15a30c46118841081632d24bdc26f12f54b364c7844b13194b2612092c78ac614e2865d0cb0da1199e3338252a587143c8b34ed389f63b4a950c21d0df94a660168301253201ba12fc1450da6197c12f84969bcf11b42a48de709e14a6e80d9279a4f21c4220fc41f203549e63208cb293a3274480d519b9932112c670500ba33630ac17c8c648aa711bc2c38552861708648054017808a43b418540138026005c0615261943e0bf45104489818202ec24448a39146498405580b30f9d498642280a91489493e28591b8a48f29d45da5243853e0aac5cf522f86a20eba366c06b0d9948b60d49176a1d3026c8744dd589ca375414451c5890205ac81351c38ba625aa8dbca75151946ce13c914ca3270a7c965496b8b5225aa808d1052022439a8c4c29713aa091a7edc2fd0929010e1489277008649e274ec22304d202fc1224cff844609a43754c3d8afa15ec2bf857919fe2b9c6968c3d10c23f6c3714c3da36615e42bd8d2d099a15e48c48d2b0a9230f48c98e9c81cf168c07385ef0e1d46ce2bc8419199d464e17d8ccea31315e42bd84c51a591c0614b8700a2ff46dc298517b852e057435051318896303a854c44b1841429e2258c7ea0bf417c05580af114d417e48780a9149128fe82f8905015228fa82fc0ab015e2272209d05f0826106420f8cb48fa342a43e84d358b6a16f41644413a0be341c82f8413197d11462288d1c9a4b349467e8d349d53429c433884b07f6216a753d2471d4e3bdc0728ea89d4f038c0708ea6a14f471420890a69d9f3b2c1a18ece8c9311bc3245095850e10dc1b09038a047085c811507d852e089c05d8700a0ef15d492750698a1214ba813c50309450b5e283926c835b4aa481381ad05ae03e282dc2ab043a034420685f0a08306a49544df989fa4ae40ed85071bf11ffe2388390858b0e2416246df852a1b7a3ecc7d90ffe0a9c15587eea07b010491e500d880a10445da4edf804e0d0c2944edd86a2146a76dc1bf04093b660f190409daf0cf42944ed58c1617f2769c47f09453b4616c8ed09d4b093c0384d8d871607d483d46238c1e0e9229dc3350d2500067528edf1da6363476e8ed9049e14ec311903d1dba3b64127800120d2022c76b81991db514ee769853b1da93a968068ea4a09714b4102504380760c1a294c08d00b113b62768528a08307041024edd83263b72806c1a31db903de06d904b01ed3b461a690649d973b44765833d1f713b4619a83391da1207e8bd881f2312108420d88409d2f010c0614bdf97be110c46f4e7f8a020834231479f8f3610fc3cf4e7997760a8c5a44e67a5422dfc14f8b009ca32bec5fa829f16ed391e7238a9305562c5a723c2a7054629ea708d2a1054e0a8c53e4d159a2a253c4b182ab131534569218961053e25e23ffc7d90ffe205a3ecc7d90fd92a0e5418d149c1f3f4457d4ded95221eb61558b148f1b1eac42646398c721e3444680af110d1e3605480ab128918e63da878d01661eb2158c2b10c71378602280c891471e8c48580af11451f663ec87da8f571eac89888aa94f30a8c1538a789b2b0a9c9174d7f95a62d4c14f8bc496b72d6c56e829f17a5346e60f844b1819311e2258a9e94ab30bc48ec44b1839232e623844718391f0654f844f11611dfe226844f18c11df60fe90188e7f3f448068fcc8e53023c18447279cce425238dc21923651b361c68dec8d870a4c36645db82ba45322e4c5010e35156e8ab8e148a47) (q (ReplayFast.packedGroup 6 0x36c2258419060a206405e83d907ae3c2a1f8c3f10236462a1f8cef301b63c5452a901b218e3f6486f87070e0a1c44283866f0cc2190454f844b15423b8c6148c2707e24aa254fc579171a2a7c954914724be07f40ba4f358b3e425c2bf8aac9dc730bc6158b8f131e36560fe914681b7036c54380db24862c2a06dc0db053e36545564aa39e6a1ad2470cee311c1239621886c891c3239422088e0916322c42218aa291cf239c22784491821239e473844711c12c9e462844f1645296652c8b269f8b2e342238b949f8707f46d047979eda1e5a7dbc013048d3eb609d8b829edf238c2278c0a9edb02cc05587c49ed30bf440c4f49887e44c279ac51b09793aa62268ea89e6715d414c896a8bd702a42f54f318276374a795c25f0de13c5660c8c2a9e270f4c9504f0d853e0af260dc44b18353bee6128c138896304a61fd0b7187d3be60d384f09deb08646d683dd20413bce591844b16493b8e2278443181d3b3e7678c0f087e302a767c44121513aa622588e09ca31bc48d04c1988963062624cc2d219a3122719c3cb24f60072203d051235a4682143c407050d0b5e0d382d69be313f42df4ddb818246ba6e8c4751e91039e20680e682d705ac0f04da39f263d5c2548f9c9aef02bc8124d3b81524082666c5092341323e0fd8bde837306e41b6842901f131161bb878098730a7c7718fcc97bf15ec2848da0974b022c85c4b13a4d63c9227ac5d309e92b761f38f5695b711bc189849516ae40ba27ac50120ed0bce0c482f2826b04d427a4a59888e2c8a076d0b9011603b2527c509104f209c29749c1a39a27041ff89b290c3293c4308a58871716cc23540838716020a547d2350a3529de6a48c4319ad29861a7867d807619f252ec50b1961160e2be8adc8457160c115441388263aa21e6c5ab0ade0f2e1e683cb0039296e7ce852d1ee928fe2278c6493ef167c38386e71b420704272493d8af6142488589292236368438683090bda023c297492f8da61b9c70a837b1c0524a62bd8da291ff34ec68684551ab5230e14b8df0915b35046a248ab87fe47d2454c92f11fa112464740d9849e0364752489d87ca4a7a44ccc1518c20bec64a486194c2115c528482786ea138a3e8cfd11fae439a367d0290d9e45da3d5c41508222652333c66721fd1e9e82f87a701661f4a3cfc44f18d11e362278c588ccf113447f46118c22199c3f583ff0fc1199e200841915b518463ef8ac3081a2b42203c3e122e631142038826800b3e7479f8f971f2600147ab45bba54a4a3a094ce9902520b4a246c2671aed0e8687b90be850f45cc42d8c39083a341a0ebc13b213103fe2378e0c81f706cc24691f681ef199c15e40f5853e19b486440db9b2a2cb2004c00901960a6c490400981960f8414d829708c2036c14381d701ee03fc14f80fb074203d43c6866f051600242dd83d9120916ee14f878d0cde0a2c215872681eb0e8407a83d9122503d61f080f50afe0a7c2dd8dda81eb03d4270d249115503d614f84610f1a19bc145800907b22262004c57f01ea28fc1f78727001237321d0c4e1074233e4059893c87430e84393879f085624a207dc0f7050e03fc14f821d03ae032c14d829701f6138411a865d21020a2c38d92d281f703dc143919301fd03de14382970c220a6c06580db01f603dc3e887ab10c20f6445a486181662b1407a83a08fa31c6c3d5478d8d060af22ddc21d0cbe19bc11a828b01ea1e320ebc5bb0b6216dc0eb47ab93ee110c44947a9985e1134476479f81ea33340598a5a8f270a8c3c7c2bd2156425a3c6cccf01662972354d2e9089a4b3a327c7ab0f1a244c0548a4c8c23165c4e190910dd5170e3e4844d0f1d138652d8443115112ee425844d0f51117621f892887e3069c95c41d783ae11aa195c019002a0322143c2930536032c131d2b70886113c5d241d78b1e0fc44e186a906a2132c19540db8226036a0e8ce51161d03fe065829b0a45011e02384a10cc903ee53b8443115903de57384431181037e8008de081b70a5c14d80c501b6037c06583e1052616ec2d885b708d603dc22e806701f63c9c6e8804d012e4a7c93781d103ae1b147f88fad1ed23d0c7d1812524e503ee2d885bb0526036c2db846b05360a5c06580df01ee11747f689c307e203142de87d90496165c131858301f60a1c7e38f1501fe3bcc93781d11f8613bc7b684e10fa10a1e06583e10536171478b8f2b01fe024406b8ef50c3a49bc0e8904d1f8a3dbc1438e3288bb3fb44e183f11e663cc42e287d91e6a165c131858301f712ec19583ab0a4d03de06280f71e663cc477d85c30b8a02a4055845d07de283a07bc5b707e203141f080f701ea28fc78682a305562a3c7db8ece81ef11747868ef901ee025c58980fb054e418a22ec0a90156281207bcf15086a3ffc78940db81be118406583e105360a5c14980f70c9e02a40628bdf1df63c3477c8f150a460a7c07a80db0c221172327c861087e213207bc0df01960a5c2218a5c81bf032c14d8297113a16dc14982970536032c974879f08d60fc41f080c501ee4adc188839919660a8c38d86851e4e02bc32780df06a20d2c47140f791861e4c77c8f0d1df60a9c07b52e9925610fc48952cf8886333a960c4431999227644e843f113145468a889049d9f3b3c95bc8d7087e234a767c44d100a283c5878ecf1785) (ReplayFast.packedGroup 6 0x297c3c4878b1a72426c77785a1005e0f540528707072219bc23e847b0b5a157482b8633029e2d9c07c92ba90c7111452f8de310c543a63e88ce483e31984068858b04ae048c0f881770c7e159423d83bb0bc13fee93982771ff61bd40b190e8a5ff112c5d48c9d0fa3142c3e851918896325a66ad19119a94bf66798b53178a40c44df4a699056103462c4a17946a285c8d18a68a5f7211410b86d70afe215484d8eef0b4200bc38387050cc24a4c65c80a101a2162c12b812303e205dc31f856508f60eec37e52f98896378c41952f788960f7c1db8c70a3ff47fc56752f599de33dc4dd9041169d4bce6a98d4f1ab64bc628a87d0a5df11145f3509da13a28d2976c3df08960edc63a52eba1de33da974cacf08321fa246dc8bf126e224446d9031119d490e9218bc4a5a70ffc48c48ab915632f420c8858a2a323cc8a8844f0886316a47dd2d311f62432969c44d089e318a8a8c8f322a147de8fb8a3e94a310441ff8a50a59f33841ff8d0c9263337c2268930a57f15f42bf8ad8a35b142c6a84f2190e21f8c153880c9d673c840718eb2a28b079473951398afe15ec5794e67818a1f347834e119c22399a831d139228934065a48b3788962cda3bfd0630efd2b1e6808ac6936b2b2466f89b520622eea5b9c57b16e546665de8419101d350e67684111a85465e8d68afa8dbf13fc2b986de9a1346648cb4bc7978e111468452b79582112c5694bd3953a2f4c59092e1102d474e6bf844b15822ecc14f8b40a2eb2a2c2258a88931745d44c54ab5a3a62ad2952d27102c605546ed528f95da111456650e9a1d20fd2939c56d07e949c614c86a5049203044ea4ddb8532376c4ea8242a4df49c4935c44d0f3d497e87e844d089623423c8c7df089a1e42924c44d1009490e4bf8b0f20822efa7dbc2251f6d22ce4598fd7955e113c45a48b3889a112c4594c839942112c6744b738afa15fc56b4b399fae242a4d4c9a91756467459c4a0788962ae2493c44d117523f650388fd0882249a503c44f0886320a4a4ca351292286c8ce8a0693b3354c57b89d916e646745f8523582ca46ca460cac1089e2302910cab708822b8290dc98117de410458b4f359e6a2d9a51fca3f121d483e153897297cf35145f38aef13a646745b551ff88962af28fbc44d089623f23c6c4090f1a240a8fac2a7218547362048415196d46be7238f84a35b2fd46ab89dd16ee46760d4873ea303443c5645131908632dc82d8b48a25b27e43f18ac9225302bc8794de38afe085c6f15111954e1054564510f88962ada53dca93253629ea5b8cd9916e122e6564844d1171443621084151085271e14d8e80936326c44e34187a432061c07950ffa436030a87dc44b18e143362258cae9fc7175c7f14e0782ca1a821b7c6b306de381a7a4c849089620da6bbc11b1aed334e7a48cd299af335c222919c9c4710fc711416b8a0605aa53bc41b14ed1bee14c86faa01b110c2278c7e99b7287c2278894992f10441ff8c6c99272d0c2028b46978f336c2028cc0922f40345e383ff1771241e48b8906926b24d467649d1a0361c4432087070cde0a8c4e88c932165269e64a89a7192e145423a84e503522cda64ccc99244232da61fcc3f2173443c48450b78896329242ac8551972103442250ab889620ca854cbbd2123112c5d5485588320ffc42a5063889a3f5e22588f88eff1dfc4854935889a24d27e3ccdd089632527b7cc2708963052519ca33089629127a4c445257d3cd62228b4899a7322c2258cd29dff0114186426597c611145de425d8446099412e4c338f9a051431c4ac7958e3342612cc3307fe30925aec43f088a2d723e2c419082a1f12771cecf241e20fa767c4151e913a76894912c9bd7448c52648df978a113446f4b97972e3392095c12b0f35373e8ff83ff081a213263cccc1089631e26bbc0c51e0d335e66b844718c934f65248d31889628da67dcbc1088a2f9a64cc40d07fe210a61fc44d2219308e84c8d31216530862258c98983f112c4184c1788962ea25cbc44b19392e5682c8dea97270a8c7ec4a9f97de25cc5fa4a2382c63a72474d0e91a79206660b844f11d11ca6394852e88a7306c066cea9019a462a0bac3610d65033608d8c2d01b605d452a8ef3019a20645118be9172a33ec36584531722032c5c94a239446308c3658c1f0e4e114c0658c2094474a6c208881f153e288c5cb865f0cde441c84c92a9132a04ec0d38501053643ea54fd29b017a2a7a5cbc7071e692a7e13c8a9e903330945cb8c3f2535033677980db185a2954230821d01fa046440c8801171e106482d8fd119f63f646e78707072e033421f866f08b60a2a40cc81910361c9c82d84610afe302c1f78dcd01ea11041cb929490334a6c20c844b1031311e20c8d76985b311c5504c138a1624760d490c28a2744ec0e0924e87e309dc461417582ea306a1e0c1a71bcd05d67548ef307e203f40ba8c2f184a2a846158a210556425c1e0854b22be43846eb8ff90e0e10ac0a080930a26142c33781ac82eb3bcc1f88c13188e3b3c48e821d02ea15e422583d92042287a0bac2ab0af2406c22587070e0a19bc33092a908720ed4950846f08e2287c888817523010fc61f88c1b983630b21f8c3f11d533aa47b74a9f87b23bfa1f8c3f1153e30a608d8117103d2a7e06d8a9f15424b2c5c74a9f87e2))) (q (q (ReplayFast.packedGroup 6 0x172c2a68fa31ec63854127850515751f8671190ef159d1ab67938f191e3e3c7475581e702461ab46e147b79f723dfc2968fbc8a4b15ac2b1852509791ab635681768f4b0bec17c882a8b97168c2a6870505f60be43308ba118b22cbc41592e7155d072e26281ca8acf297c8fb41cb8992072a2a6d1a708962adc63780d110610c7e411910d082a1084238831e8a0b112c17c8e151599096e17d82f9165d072e282825b1c26072c8fb450584b6141408e81cb19ad144e2cd8a768a0b096c0e58505257e15342b3859d0e0e19bc289844d0232236a2b3d2bf259e159c95f83ff07ae36b468b454d9fa61532282c1cb0b3647ac26684530ace10fc20a85048acf42343d2425b84b6072c8f587b711561674383866f0fc21e94222844d0b96159a3f0d1eb11561674383866f0f4a27643f08a9915024a6c58347e18b3a1c1433087e110ca2e046cc8bfe90cb16743828857043a43bc58e485788e236b4429c3d30bc11f864418c071a3a4b9c5c447b7839647ac2cd87b70fc21334229843d0b3a1c1c33787a5089a172e08d85ca8fc309dc2c98adf11511ede0e591eb0b3e1c1c33787a5087e1edc282c0cb0a091ede20c83d710f636b443747a5a5ea2b3a2e5c8cf126e22fc44890411275160e01981f08acf274c6a28aef1a9641045b5454d97ce1114289cbc1159e33bc4dd919d169d14166978bdb15ca2d8c8ce89cc887b105421088488397072c12dc595044605fc133825a851f0a3c61d83ff185d10c619384bc883f16ac1e291d085231054210884c839713342cd84530862072c1488309823a045c47a42918522160c20f83090a0a160c436915b05f642d4226813b236623346cc88d8883f102420a851315850a462c18291051e167438386d3023a227c47a84e905933cc48d942918b060a3c8cb89e515a64aac581428f8812105466041cb8862133420f85830b36114c2b3859d0e0a19840e582c9052209dc2eb811b051e22f4486844d12361e9482d88cc8593160c2b3859d0e221904184895b0ace0c242c1859d0e0e1ae4369886d22b60bec85a843f092a04ec5ae854d07be02741648299048e15b421c42c98b0634820e5c5830ace2a7c13b811b1272072c56992ab15f5072e14885830b3a1c1c3378645087a072a147d17d2275072e2eb89dd16ee08740d4828f02360b2449981f70206072a2b3c409084221743fa87e10f6e214c42b821d055606a428584711ba9107e21884cd0b36114c8b985830b3a1c1433087070dce1b4c2b3841f056e172c94788e52276493c70b91c7038225522e5c5cb121a11146818b6920b62192486cd95108d172e39490c72262111494345678b06167438386d3153e09dc44f84e91c2e10f456944e9a37a351a21ec5830b3a1c1c3698e171982476c426441f8b06167438886410e0a3f54184843d15da1f9c54b841f14fd10f621e8be5179a172c58d443d9b3224b45c2896c886313342cd8453087a10c408e890d09d215e42b383090a0b22f45668af5236604ec85a4309a0361c1c3738579218e142c89d8e471a2a46e40ff91c703fa06a418444e9823a465c28289e509d22c0a486c11d082a14142bc8513222229cc4aa8acd15160a8c60945138af2144c5df89b91b7a2e12289c5790a16144c9048b0f12fe487c48e45139c8e19aa282cb5319e626fc56981a90efa04745e24431887a13342cd84530a0a29ec14882770862406c08d87070da61b9c48688bd111222e42898dd2921b046c2eb82b712621ca4486844d087e032c492490d921a110c0658cc892634a0c2858930886310c45698b0315f613a65428961087e06a4573817509d110c62bf859d0e0e1b4c33786e716c210c408d89388863385c5a989bf043a06a4364828f06c210c43598cce96c3339421f80cb1a5529ee54f901b0e0e1c44369864116c229ec5b8895b94fe47f44ad4b719c2e2d9e89a895496c32a7c2b3d01b0e0e21b42b3915b087e032c5aecbd91b322d82436d01b0e0a3f542bc8e4710da431c5b84a9fa32e27945698b030fda0bec54f49e58afe167438387110ace19044f28b851805159e33786d31c2e4562282c4150842480488688230fbe1fcc42681a90afe0aac8e0443d8aea10f447a82992356159c08b859b0a0910f62c988f5087a09dc56fd2a500360c9c7fd443d91ea0a64266859b103e114c2ba85d9176e10f24d8c163008a0922472cac9088a2ba221ecb5d15be26c42bf859d0e0e1c44369866f0dce190421e8d231c2e23948288b0e887b2f8439f843c96bf0c9c939443d96ce10f45af45058bb214128feca9722d307f48594b8583fa0aec8a38b84a2b72d346cc8bbea2b34bf43e89242a2a70a8c8635135951645a45694bb78b561412472c21d206206a414788e5176d3bbe4bf8969135e4b9c3da4b5d93623bbc89a81a916b93bbe8ad81a9168a10f45a34adf95be454a394c57f0b3a1c342f687070dce471c23890c70a1644ec95382ab0e5136565a68cbb05564b823cad2490f2934e628591a091b3236470a855b0da2420492183ff089a2352690c59f0e2219046d688d91a423664466844d169934866e78d9523f92a7e70a8dad0c5215e43868ad30832168a52fc8b311f6497c905926e91132554226888891b323642268bbe90db391c54f478ba43a25ca3c4d1591a41157605081f088fb21b440691a310e111ee2bf843f088a) (ReplayFast.packedGroup 6 0x39e1018fd10e1a17b438386e70da6099409c80e709b214a41db84d5215608bc7e887070afe11d477092a10442087c3fb8fd10e1a17b438386e70afe471c2ad86d508960bd417f855d0ff633343d8455d837e052c39286a28a5321144248475199a24a45ef87b5034e07dc231882b0a06293c70a884284af112c226879881cf136412b8265066613541018fd10e0a198409c852901ce22ea294c203027203ac97980e78afe156c1ee80e684af080c13281390666136426a8fd10e1a17b4382866125ce157412b85288abb0a5c4b48b4f199a2d2a294cfd10e0a19849738b4b0afe03ac7708ce1042a471c09d8247013a039a12bcfd10e0a19842bf8551077a4a4c12b86d719ba471c2c1855a84af15fc0688fd10e0a19842a8825707760ef438785ef01d605c43c18ce1113e471c0128ba51045099613283b70aba133426a85290f9e1ffc435452988ea14a232bc8750fa6085c770455d89b2099410184cd1fa21c1c32f91bf066634c407591248a530e441dfc44b0f8d099626682031fa21c3431787070dce197c2bf833309b2099442288490f9211d446685091c062f7c882900f072212b42558201024600bc1de86cc84cb3f4438286610afe099407586d70aba2912075c0d11fa21c1433092e70e1e17bc38685ed0c5e15fc23a88cd199a24a42849069095a05c40d5864d01ce03ac2fc80230a5109960688a490df233da101d1710b3a1c1c369826504062a2c5438e17152613145438a8d22e21674386862f152a161c2688a988407166c8b8859d0e0e0994369820302720a0c26280cd077e476c5da8e1717910efe4028e171019080e8b8859d0e0e099438685ed0c5e1b4c32b8b91176a2f2c70b847517920efc117816509a22f3c8348509040612ac79f833d03463ab232bd1710b3a099438286c10e1a18bc32b8805101e20041db824d88ea3b8418984af049a420a32bd1710b3a1c1413286c10e1a18bc06886570d5e0edc841909122e21674383847506264a8458546af977a2f042c38b8e8caf1344068859d0e0a1b0438386d30cae420c3578b991c2e2fb2357c3130199195e5dd8bbd171e11c488f8515178909968ba84cd066645c42ce870d0bda18bc38386e709b209942308657176a2f2c5e784750a12380c5ef906909560e14169808f20f21abc22583a48caf13648b884d52152167438384750a2e195c5dd83b725422c5a32bc59d0e1a18bc23a8509095a013c2f6906917be023c4948315253a471a28bcbc108962eba1dfc8071bc62842101c475119a24a42848bdf20d204944fb808f0406195c0a6426589b20ccc8b8859d0e1a18bc38386e709aa099423a8517176a1d9c5e48765179e112c8e3855b127a24a42848e030066049495084ab077e04a228bc47509aa45c42ce870d0bda18bc38386d30a2e476c0d18cfb0a1241a425583990622240c1af451788ea2014409880d076e145a37dc5750df5241e5da844b1745240e1768e1517c123a62ce870d0bda1c1c3738af3156e2bdc46dc5091c060ddc29748d988ea4462467c8cf089e110c63548cfa55a245228bd2a112790c5623a8517062a12aa466c4750a32499245fc1d9155522f62ce870d0bda46842858b008abb1c1c32f8705220a157480748bb90d6342c9738b6e916f076c0f08fcb22b921ce687887325ce2de2454c44f1511229645f88b70b0e22ea44fce29049e03aa0ecc475125214245ef81a7095a07dc0ec816f22b9224657b8af315ea161c56a48838a123efc83440cd8b36033243dc5d11d9521de284928490db013496c407580a201d2411c04b1b011b3602886cc8feb15fc81141f390aa21da0f5c1f303d51416282899a8b0f161c6e8415b82b649c23f0c59b05063c9418282771f1907c608781f08f572efc72e88108ee747b49558a288e633fdc4a19031140511f623e886e8abb00bc330821725261572178c2f108e612520f8c4cd027203142cd8283094a3c1c26287cd114a114c23880c50b360a0c78385a320761c1c38286d30dce385c36a86ad03e2040479741f1846200bc3cd8903116a1cc4050857d03e11ab63e489f323b628f22e5ca6513f2298c3e88a148a4b28dc50689f10fa228ea282d1830f56106c4d94489920e104420289028863011434c43f187e2106420a880087e320142108b8e8397072c1ff84190fe9072e3f9840d168504e626481cb0272176c1f8811d11e90fc60e5917b0272176c2b3427785f60be413b8aae878f0be463142779056034462c4139839645ec262859b099a114c09c815d04ee0fc41058431099a0a5c2628305078e1a62218c03d006e3b6c0d2441f8b2615ac21889d4827312240e58139130a45ec2b184c90ace2d7c95243c791861334060841f078d12262cd84cd0056072c26283050272261446184c922f6114c2b380c1083e0f1c0d0852524b21dca20fc4cd099212e40ca83b11d8d0f1e0ae8063034904e60e584c5099245ec266815d032614142cd8453027210840658ee28273159c182859b08a60a5c2ba85a30e0e1b4c37383c7048e030405d841f22663ce43f084891dd223a409c81a70b961ab443692208d5b0bec17c924f18c5172e7d18e47054e38546c943c78ace0c142b5823b01960a5c1b8810b00e6462419383c68a0b064c0cf81a3039613148bd84cd02ba12940df859b08a6166c0158305045e168c38386d30d5a)) (q (ReplayFast.packedGroup 6 0xedc9508b1a815b001c92880070b461c143308707146a085c3d580710cbe46fc050c44b106901c64238cbb25ce2d32003c2030142001c056813900e203b426880e905a503b603880ad02722dcc2ce870d0c5e1c1c37380070142140c268813d05a604fc56c80ed15ad04fe2258ab908ea386c2c38515160d04f65548aab01db2f7c8bb81f7019f069c2314071815a04e45b9859d0e1a18bc38386d3000e028409e80ed019a09945b9859d0e0a1b04386862f0e0e1b4c3ef874d0e9e2b0c5648acb12aa471c23882f11c360c4c0a3813f0a3212bc038863f0aca0ef406783ec827b2dcc066889125560b4a076c2970da6140410680ed04ca14045648acb24b604b628a8ad281db2aa4553925d0a2a2ab2056c0070b36028410182830b461c342f680ad098a13445b982d302f204b417f813d13f61fa40769136827b168c386862f0b0e22f44ac40ed876e168c38785ef0e0a1b04386862f0e0e1ae44fd87e90ea22bf44ae80af08ea0c5470d8313027a050c07683df0a32420c177886c85ff2aa44a88ccd155505e62628b7309a212442d1870d0c5e0584281817915b2076456b41798b461c343178b7305fe3cfc0df82d302f222dc14d844d114905e60d0818f1d763d5c0128123029e18cc8278179206a11d428c8e1a85ff22fc55442d395422b0c56590d5159d07c616980cd1c2e44b2056c00703e20b4c2d187070da602840668e17015a2b52169c9f315920936959895483e3168c38386d30142001c0f880cd049a099670b910e849b2b0c5648acf0afa160a0f8c59b0506395c72c84c90a0208345b981f105fe0a6c7fb88b70276471c47241f18b461c1c3698aa1159203ae8f68aae800f02841018fd10e1a17b4003826503e204e416980eb089609341e18c74849b3f4438286c10e1a18bc4d483b70afe0932075cfd10e1a17b4075844b1832333460a40eb932e1ecc4c880eb13310b4e0f8847b027209940038203014215342bf8fd10e0e1ae4386862f0c161c44320829702ca19bc28192b50346067c0c982d308962cc406888370b0e20ca305c29702ca0924729809d05da4bb40ec92f68a9b3f443888641052e0594383866f0a064ad42258b2288f711ec0f8c1f1098a09940038fd10e0e197c22585250a53085c80792f907aa3b820f8c265000e15fc05080cd2556166c26e81f110c50996268826508f704e40038fd10e0a1b042bf80a1019a4aac7e3844b0a9a31bc189908284cb001c10180a109a2166c2bf828305fe03f472b8e591fa21c1c337865f060a09947c6844b07ba403c39842ff818a399c78392ab04ef3db43cb889484cb15fc8c592ab08f5001e1018fd10e0a198438685ed0e0e1b9c369859b014209dc09c800704ca14a406891db25ce066c0d1819f032613741698b4b1fa21c1433092e70e1a17b42bf869d169d0b4e11781bf0a06118c0d38f191e3e3c74755812303ca370c04586330c6e413c32c817712520812003c4d1000e080c7e887070cde028416989b516910b4e2bf82d30ab5001e13b813901420a5c0ae8501041a39fc0f081a71c6e001c17f84f511e90bfe14b850103c238dc0038fd10e0e1b9c37d8cd308ea139428a81c484ef166c14182771fa21c1c33782ff0c151a7623a8ccd0a12263c88f89ae8c17456430542ff8142166c14182770c163f44386862f0afe0bfc262816103b24bec522460b9092476c65e42ff8b36028414180cd0fc20bfa13bc59b0142080c1418fd10e0a1984386862f0e0e1b9c2bf852b0992134417f91c708e2156c36a803304ee031478388a30d5a233410b814125660e44619929305a2025410685c11eea196c10285e7174a3bac71b8eba84ef15fc2cd828305fe156c13b82d285ff210c8ed8cb685a73f4438286610e0e19bc2cd84531dde40c412d42778b360a0c1828f8d1cae39647fb918b1e4a09dc8d342318ee62882096cad915ae33344ab40e996e6167438685ed08962af44a98ccd1571028611884d90c16080c09c80a1066613545b9859d0e1a17b43178707045e0b4c1db844508961d2c55e8e1d156e2ae4647892920d21bf42ad82f505fe0c54096866907ba1f7438886410e1e17bc804886d01d10b4e5b9859d0e1a17b4317870705a62b52305c231027202843054623889e2aba305cacb08ea2dcc2ce870d0bda1c1c37384d9159e13545648aaf149e156a118c0a104622b0c2258ab08463182c05080e709aa182c26c820301420ccc26683b70afa168c38785ef0e1a17b431787070dce23a48e384710ab61b5422582f505fe1bf44f88abd0e922ae411881270436111418a906901da188c007460b8afa028426c8acf0b06135456445838b461c1c373855b155e0dec8f0850b15a5039e22587dc815b0edc2be85a30e0e443c238844b0dfa27c410c8a708143039c050883d089620b2050c2031fa21c1c36986e70e1a17b407380a102721364132833309aa02b21e1cc71199a2682056c22f1fa21c342f6862f0e0e15fc05682d38dce471c238855b08960bfc63a8c71199a24a42848e03024a12ac169814b8296182c34e4265997a32e423a8ccd12522f7c4d781a703ee118c62c8503149e385465b40ad889631ba050c0e71fa21c1c32f826501ce3f44383865f147a441480780ad01420f0c26a8cb687871dec3bc857f08e2156c0a0839105a2003c62c8441078509968df844b1455) (ReplayFast.packedGroup 6 0x320209fc4c9027d03a61d189a48143028409c815b01d204a63bf92f124dd03a60ad925e8143056c0508129062a03a4262857f0b3a1c147ea870d0bda1c1c32f82d30fa20bbc49a844d05fe333444343158b36056c050800702c21314004813f0acd09963d3905f1091056e050857f000e03a42ce870d0bda056c1328139062a0ee43e882ef087e032c4e78ccd1a590ee605080e902b6099409c831507724bc46cc8b7a87732e248ce89e6862b059414c857f0b3a1c44320870d0bda1c1c337850309aa4ad41dc87d1062a0f0e2258b40877343bc5c4431599da30bc2848def18d109960ad80e901420994262857f0b3a1c147ea870d0bda1c1c32f82d30fa20bbc17f8a17199a252a17fc217201e46fc1ea8ee110f10bbe4df8ccd19d90b4e177900f05a646fc1ea865685a733dc9788ce884cb166c141815b0afe03a42ce87110c821c147ea870d0c5e1c1c32f80a1000e058428184c50012135445b81f705a614a42bf826505df42748738a6a85a715fc8a38ced03b233da132c1d9142d056e2bf80e90b3a1c1c33780a1000e0f84094813902b60b4c230924305de099421f870d0bda18bc38386e70afe11d428490850d9e233483484ab095a14c4273898b011e0e1402886090be50bbe4c38c0720822c72169c57f0b3a1c1c337924325de11149118be325162c52119c97f17822ef49168b0e82b7059414c857f0b3a1c147ea870d0bda18bc38386e7037e140c11982d3033e1c0c0ad82db0d663ce2169d07d09aa140c14c816b08c601cc0d391c50e2a10fc3598bdb22ee2f5a119c57f178a2f043b08763177a44ec8b688cd24ea41a20f7c56324e5051e1d19068825303a40508007025213142bf859d0e0a3f5438685ed0e0e1b9c32f8233028e1acc1b081ef1c0609965fe8e11218d08ce5e2897f17821d845078bbd227645b40ff821704661b3c83483892539080e2908f9c828f10fc50991bf101104a62cd82830afe03a42ce870d0c5e028400381610a06131400484d5116e07dc094814703df204c50d8c471639051e0ec913b17f904a65e081d9177903a626880a1828e04a4050857f01d21674383866f040607bc09c82d325e640c43e88b7683df15fc2ce87070cbe172c0f791bf0fa221ba101c57f0b3a1c1c337826481d3051c09480a10afe001c1f0847101d23f4409e91c70ab61c1c386862f0bda080c09c83d325420bbc17f87d1199a2dfa17fc57f10ca2e22177c971029625d2101cfd10e0e15fc2ad813d08e225243e883d3254228220bcc1a90d9d04a60a380a10afe04a409c81790b3a1c1c337820304c90b4e4eb92f113b9099690d8bf482f305e40504231888a2e9a094c0a10afe1674383865f02f204a487781ef94ca46fc43841798afe167438386d31c2e1364066414783de04e40bc81470142080e2258c9d25e232520f7c179000e002405081ef25fe466a0f7c59b099204fc09d82cb224d05e60a38007014205e409c813d0afe156c8e3844b255611c47e8870d001206fc1f081ef041a140426c925b183a145444c41ef83de32943e88ca083df3f4438685ed0c5e15fc9788caf029700cc284892920d212ac092814b0a7505e609e857f08964aac50f84d90a4904f67e887050afe04f20a3c0a101d2051c09c8bed0afe16743828fd517ea14547238dbe828f15fc2ce87070cbe04a640691bf142903a60748139000e02842bf83e10252112c9558b8c82530ccc26c84710afe167422587070e1a18bc5d78bab127a142484284ab25420ee409440e981d2028209fc28300e31364038413d842e215a074c57f0896283440180af204a2c32050c0a1027203a409f813c828749ac489413f9fa21c1c337813f25e24bf209fc9b720622d2a09ec57f0b3a1c1c337924281d3028409c80e9027a04fc0a18cdd25e233920a1cfd10e1a17b431787070da60a5c2bf855b23da31844418c65041a140492d851518d104fe61392f1185d04f6050813901d204f426c90e919c104f67e8870d0bda1c1c37381390afe11c42ad84d925d61f446348a4f19d903a62bf8bbb177a11c42ce87070e1a1b4c37385ed1c2a2e848f68b8f09b2293c5e040a18afe001c2ce87070e22197c32080a101d204f47008ce4827b15fc2ce87050cc21c1c373866f0cbe1b4c1f08e151ba603b44a29031140903b688380ac81d32eec4bf9107141d029e3dc90310fed028600380a1014e03a4065906281d30f842bf859d0e0e1b4c6e98e15037e1c1433086e70cde197c11880ad80661b54238857f042e403c0a0839125260b4404a85c10b5a19442ef842d085e478436490c903de06aa053c0a10b360a0c8d783330afe167438286610e0e1b9c32f86d307c211c436a8e151ba6029c26c8a490fa22932053c0330afe085c807814107224a4c04a80a6814315fc2ce87070da62eec5d091ed171e13645e08729178901c61068501116d001e038800724a101c60038071027a32ea038c007015a04e45b9859d0e0a01c47ea80ed027e02845b9859d0e0a1b0433080d125ce420c26a80e9165504fe2258bac81db2efc67384d119de40b467940e9862621ca038c007015a04e45b9859d01d201c4076813d889631ca076c007015a04e45b9859d01d201c40508007015a04e45b9859d01d201c4382866125ce112c59d407196e61674382866100e103a63838b73177e2fdc5e68bef08de))))) (q (q (q (ReplayFast.packedGroup 6 0x52c00380dd01fa0bd46848cd7029e131466942f59a120a6c09e850305620b2c09d82c9898a335c66982c9091e1b3a177c44b1349053e2bf859f0e0e197c807870d0bda1c1423a8ccd22320f540a742c999a62f7c66b414f829e25a2158c4d1027908362238b2e829f0b2c2bf859f0e0e197c807802f042e1c14330866f233a0a7c864873f04aa025c092814f056202d209ec007027a0834152ce9d0232294451e8405148108362bf859f0e0e197c06e800f158e046485c926325a506ae8e68c24827b052c003820d1d3a037461f80ad8afe167c383865f201e0b2c01787050cc2085c94987110c821b9c33784710ab61b540768df3028204f41c8844f0146110c05683bb1e1a38a42d382a50c9a1a9c0d591b906ce1b22128d1271485083610682218232001a106c1f1112e07c40a5800701ba23dc88080ec83e32e5407e814b000e037468480ed8afe471c2ad80330b3e1c1c37386d508e21c14330866f0cbe085c8078141072204f494980ed07760ef433c41799e6a467431341758a1637ba05fc2970a02230c0ae820d017e01dc0f0414ba4be001c08c80e6825b48d400340e7a4822ee42258ba6814f15fc2ce87070da60b22003c007014e039c84987e681cf029c073881110fe04ae15392ca81cf001c20c80a7177e464c5a640a7814e04ac07387de8257001c20c80a70b361844065914e814f07c4095857f000e05e42cf87070e0a19bc7ea80a7025a052c818844b0fe1052e90087bf21ce145426187ba825b1ed481887f2814f001c09581f102f215fc2cf87070cde1b4c09683d71c2a029a096c12b03e205e42bf859f0e22190438386e70da61ed44218dad1ba604b4415413f83fa22aa096c37b0d92070415d91471afd04ae003859b025a04fc0a5812b02e9087e21e882482eb135483a414b827e04b4095857f0b3e1c1c36987a10f3611c47ed879882571134095413f82ea04fc0038419084204b42bf859f0e0a3f5487e813909a213546138c2b205a30ba09fc007083210842bf859f0e22190409f814b1c0230ba0a5c007027e15fc2cf87110c8210642068175025a052c700879e8297167c38685ed0c5e08bc0df890908e236b47ef813909b2242c0a5890e827f001c20c859b07e2205409f8bba82eb04b4003821f0b8615fc2cf87070cbe085c807800f0f9a05d42279263105505d62cd90750f36130c1e88ee10f45003e2bf859f0e0e197c80782cb005e1c14330821725261b9c23886d51b5a05040ba844d0dfa028c227844305a216b400785df0c1a1024180421f825a001c10f84190afe167c3888641044238045264221883215fc2cf87050cc21c1c32f82172042376407086f91225087e20c857f141e234c10b8d3a825b15fc00381790b3e1c147ea81f1025a134412884d5082a20949078828825b15fc2cf87070da6001c096831f019904b60f881790afe167c3828fd5000e04b426c825108fa15fc2cf87070dce08bc23886d51b5a3f7c17e803305ea0f3c37e8221043e1572128c84d241e21220f8c1790afe167c3828fd5000e108420c81f109a21354615920f185d07c62bf8179000e464c20c84210b3e1c147ea859b08a62d4c15390e712e614545a784c7169505e6003817907e220142bf81f109aa20320f8cdad05fa200a0bcc59b000e20541f88419027e13545dd413f8afe167c3838bc508e22c3c9508dd7076a09447da412d8afe001c096859f0e0a3f5409f81790f921f143eb82a721ce25cc28a87d3098e1f3a0bcc007025a04fc2bf859f0e22190438286610e0e19bc32f829b01fa085c882900f252604ec0ba81790a064ad41ec87f282f30f644214175805e167c38386e708e21b546d681410dfa025416886750cf504fe2bf812d0b3e1c1433087070cbe001c20c9193140a106480780e10df237345a9412d8b360a0c003812d0f861fbc40283f10822202c40b87d921c2375c9018e491c960f44285880d1fee130c32b412d800e10640df857f07e21d8c3b084d917822f142cf850b0e1a459c860866b0bda0bba050c5ab09e9001e050800724a103ae45488ae800f028445980a101d604e4003812d23be1c1c38687050dce17b47ea8175027e10bc0bc922d03fa0ee20bcc9611a2a431a09fc13f150105d64a78a99152a05e4536412d800e03ac09c80a1025904fe57e8b07054643e2096c1bf23be1c342f687051faa04b409f844b157a29c455c9211158104fe5678acb14e64844569412d8e8a1d1c54c82ff1539001e26880a1000e03ac18a813f027204b4225843f02ea1ba43849029157105d64a98ab714e22acc0d481750d9104b64aa8acb159229cc2d181a90e0e1b9c09691b8827f15d47fb85ab1dd103ae05080eb027e07c41f689fd13f6454c4f543ed8b461c342f683ed16ce10bc0ec87af13a21fb2217c94d1a722a121f6c7e91502076456741f193da1f6c54580af1bca29b20ecc0af1bc904fe26880a101d6168c38386d309b2197c0f840eb8b360a0c05080070012168c386862f027e03ac0b08503098a135445b81f723fe45e40ec83b9a2762c02075c007014204fc2d187070cbe166c141912d0b461c1c36991ff0772033470b80ea87734adc28584cd04050c560508ab4827f168c38386d30012166c268813f0276374c8c042ff8a1644ec863916d05df473c29742d399aa112c0adc4451919028605080070196) (q (ReplayFast.packedGroup 6 0x487c15182a714e50e460b18dc0864b001c2dd8d6917f6439c57f431f86d6077e1e58436832f0bdc17d8c9a827f0be417d8c6680ff3b4c27d923d0269017e03f84db0a7604fc4c2815d1186136420e842f007a017c333800709fa077c0f08197034e07dc18f88150c2240640e5431f8f22095c92f8d990fe5017e03f84db027e057420e805f0a7619e423441978ad6158c93983251862032c1b6413f8a7618fc47a813f0aea470a09fc53b00fe0c7c0b2813f0fb204ec26685de827f0c7c29d83910cf214ec23481970cce3e147b886c7027e20521c8c31f02ca04ec29d807f07220fb42ef44699d663e121f6ce471506446c708431f8a7601fc7db841d00be090e109855a80ff092429d88f500fe26140ae86370cf23e144e1802a80ff23d403f82430ac64b8c29d807f0486158c75387d909ea00ac7c2407f8a7610bc03f84d302ca090418f84d10ada158c2628ed30c4e001c29083f5150616ec0158fb280ff10bc009853b11ea455403f908f0b9e132c26b86370a720cb48e5855f036a149c9518d8908d23e1490691f111c20fb47d283451d8911a63ec80db06ce483420b840b248d0ee67638ea880ff10bc47a8575077211a403f853d0b7d13d6912906c8773114c2178ec7211614ec27a857509ba084c25884b70772058c87f4679a4be474c15388b28ceb11bc24a80ff05f6096c557829f174119662908657800e193654185bb1f0d18fe00386668c6f173c96444b99f5e3b0c19e8fa88773114c0d284dd09720ee2313c9c30659133e2678ec28c43163c1fa460d81b63e12305cec306723ea2304cd5d0a1635522f9c50f1a7d05ee0da817a8bdf04ec2efcc3f23ee1dfc839926e8b97106453445c3833a0d7a2c9c48b09ed161e28491ac87770eec7cd45839b5233e22b3cd671706356a2aecda519e9156e0d284cd0301153641c844b109505a6938815902d2376a29dc10d083514a666882f71911149617c82fb133d14663598c7a8a270be417d8c5c89eb16ac2d48ee8849f3c8c7c1824f1ea9139e43782fb1091133e7d783431f45100e267840306720d0c7d344cf9f423af419e8f9e89873f9c61844afa40226f420b87bc849336cc12444119d8e462a0c8c1911c7d100e75f83351d8104e609c859c87a305fc208428788060a1a18ac3d10629100e8b98402891f3d5c0718f1a88fb0cbc815836688f713f4628445d8baa25aa1cecfc9195a33d41ce8d4888af3b546e1445188b213c2124cff5049110c661a8d1919e20ff4629442f80320054061441d8d32092220dc11511e904e6386862f02711046111911287a3312c1e8440d8a161bba1dcce8b07723a7c75c4403881a1074201885a881b219c2058d06877b0eb476343bb87760ef2202c56b05d50fb628590d70a2a0ff4688436786ce3e321e8cc4d18ad0f3e0d489bc87930f24226845c87934b0448843bd9a0a352c22b8d24877733f42288d2487733a1419a8eb487230c942c9927307ea090412183c91d2d080e2dd820286cf3aec19c8f92863b0bec1db831c863f10c412443158c423152180c59123b10a9662182a48593165c91242a58a2630aa110c3ff082a112c767836f181907c6835842111c1056e2d58e80829f44842cf413991c204e40f8815b0442053c88b844312010886635844311e107c6220844f1256245488b892282b7403447c4147828e161c636414f990e303c88b8c7e829744bc446413d889625fa09cc57d187a110c95640bf8af615e46a1400f85be440a003c007001e02fc08c88b2825b47748a740ed8276152a05fc00f156902b615590be801f02b400788fa815b001c08c80ad001e056c22580ad99aa003e00780bf019604ac899400fa4be088400740a783ee43d2007c00f014e15fc073859f0e0e19bc076812d089602b44d2412d936640c45a340ed8afe167c383866f0822111c4cf80ada06240da007c8f5000e176c00380bf014e15fc06e80e70b3e1c1c382865f001e02b4076844b145e13148078c8b07a22362076c5030afe167c38886410e0e19bc004859b1482317416584410276330c95a812d247502b600380dd014e02fc007859b083610442238c0b025a31ea007c57f0b3e1c1c32f80ad1a12003c968900e815b34240079058814f23d407680e7000e02b491a80a6815b001c07e80e701ba02b42688cd70fa20712076c8f5000e176c68480bf001207c426882cb0276140c16440ad81da112c2228d09015a3222076cd0901da317a096c503001215cc2d585bf099e176205fc007017e046409684d10acd04a64708409119d02fe05f81290afe052c2cf87070cde27048189191192504b605f8129027a15fc0a5859f0e0e001c09c8119029e1b4c226812c829f15fc2cf87070cde30fc6d6814f089e267c8188b2e829f223c81888c8827315fc56384711fbe04ec8d988f4817f02fc0a78566825b0ffc09688f0817f04f400385db017d04b618d8918825304b409e814b027204a205fc279017d04b6110812c82f30a6447a412d91ea05e4096813c82f304f40a58007054a23d4053c0a702f10a9647a814f800e176c09ec13d029e0a9400342b1964a10245a1413d8562159c09e814f056215fc2cf87070cbe403c26783d90f1a3aa2158c14f027a001c08c82b085ff32f42048c2a8563166c26a90ae829f053c158856685eb0d5c235414f844223d4158813d0922) (ReplayFast.packedGroup 6 0x2a6c4c49041163d05e600389e9171635bc6048b09244e1df2024c007009205e46ac89db15f235745f98e6921cd0c8e21b915085d72f0c2258bb084b731dc2258cbe849322ac5e84245899a00f600d827b007a13720c8c4fd08c500f600d81a30079017e52e8ca8807b00f4087805e82f32fcc57c82a71ab901263048d58807b006c0c9819b0a7609ec13c803d08a619e41828249096212cc25b8049000e04fc7858fa31d7a3e9407281788093114c33c8305049212d40c8804909fa1ad4551823b81963ffa024c3050cf20c8c20f807b009106462ba82470ade16f454786b4807b006c0c9819b033e09e413d853b007905e643e88810a16221201ec23d047612942ba8fb7064e114c33c84b5049212c425984b721fe15bc01e8179027e3d047d28f5d1eee0644776417988a60c9c33c8249000e2a3c27782eb09ed017e00d827b09ba006c0d1801b033e14ec13d8279075a207c18284531d8e12cc26783ed1c8e112c17d83210f6e32ba00dc01b022605e200dc05f09b2006c02f84d10609006e02f84d900be134426b801a8487206c7b48820803714ec00d82430532114c1228f8108a6096c122c3ed1c8e0bec1224327885e4552122ce1115061f647238e9322f210848ab42438992017a109c03b00c5017e10984db064e017c29d801b0532084c26a8327048604ec33c85de84870c9c12281790426006c2db824306ba11aa121c01b02f2084c14b82990a76044c0098242864f1334109424580360a5c2de824484fb001c4f480071ada2e2c60490311611084e00d821305323aa2122c2450ad608940bd424984fa0c9c30542138a76006c1098371053219e40b285ee8427084c124839189a60c1213ecf9f1d7a0cfc7d142498426006c2db827d02f2084c1b8853b00360a647fa908f0cf20ec4124421386e214ec1c8865900360a5c2de830508fe084c12282250179084e182801b052e14ec1ce868f04263f847fa81a4873b011438943918a76006c14c863f06e20b7426e4327868a0cdc75f4323860a114c193832286e3006c262853b02f2132c14c8113060a114c19386791f010c9e12d8e4705f60fb2191c02b1f45096e09f8c3f0f4a0be412d82fb08420c8c8c98ba086472afc7148a8886430c8415582a716190c8653882a315110b9e5ba81a913b505e60bc801a85cb0d843c0427da58e0912124c32f080502f6262817a80ff0eac2e9846a80bf148429d86568037017c087801a80e32f045e190df1779006e02f92a500be02f4038853b00fe006c26b869c8037005400c801b09f206d42284071899201c20c6c46f09562d5c24b4169829a11144568d410be613a20a8ccf1079e2d420a6c46921ae436205ec05f029a0b64172816900fe14ec13e81510642136c1a88249000e2a0c2dd8fa51f623ecc0c683db082602f4787418599ba33942878ce082a3017c03f814d02d209f429d82e7030a134c171831102a2071466b8cd305a611d4817927d217d054672380db1c2219d4368861f02a20712173c2e50dca13bc26e85b51b960cba13ec2e505b214ec1918327099613141d690af08a609240038a83073a3eba124c01b07790546169800f18f5053629d841d000e01fc0a684db099a19320a6c41d00fe017c0a8818509a60c1402f83ad029a0924352819d082109262b68404830b14ec0038a8309ba16ec91a881f1f6505462658487098a06120a6c39109b60922001c14d00060542124c3ad00fe0e44265805f05b6107429d827d0bb6092417388411d8e036c18a8fb285cf032c1b8427d875a0e4402f82db05ce107400d81bb04fa462c201819d229a156a13ec05f0a76345406d8ec70342067481f827d03850e461c8841d803601fc245853d077b13bc2c982eb89fa06d20c2c305030909f68a68621108106161d684c508a6061425e81951d8d06162b181850d4901fe02f92a500be01fc0b4801b05ca09f417584d7072314ec34e42eb9a2638f4038c15d0bb601c216ec1651da509f603f84b30a4d05a617092a480ff01fc26b807f09a6107402f816907222d542b6856b09b60c14175827c82d301fc26d816884832db45f5829f15e105a603f84d3060a09241d6841080ff017c0b4807e830b0eb418285c282d3453405e819d01e501fe03f898502ba08940b48e7f229601c20b4c07f130a15ac2b6841d00be0614124835b05d605a20c2c53b0bb2061412084eb0bb2271c18242419ca61a641de407f80fe136426883050c22114a03fc6990a7610740c2881f075a1834124853b0aea3b1c25c8305200226c424f8307227a0b745418165000e09042b1807e883b1abc02f841d229a48d495282db0b860ebc26c8698877b0ef422944eba0ee13f42668520883b017c95282db09d614ec2ba86270d4a059431b841d0a3e1abe26b84cb0a4d147e2cc85c30d3a147c26683ac8d470fb40e28ab5088a0a9c3d644f589ea2d6a20ec57509d6017c95286270a76107435145c38b86114c356c19d1d8d1a8e29e869d800e324231bc015003638b41e6906e883b0b6c838841c8c4f18dc3134699899a149a31bc05f254a133426c853d0a41189e02f92a50ac649cc16d853b10821834308c55b0a6e0eb22adc2491d8d14f61b58c7a89eb46dc1558a75162111a667b90cf19e510762c78e2e832f0dac175418d99b2063467a405f80be044c47a413f827e065c67143ed9afe))) (q (q (ReplayFast.packedGroup 6 0x629d801b000600f400385a909f2025c37d80cf051615d40808103238608f403d8000819f15e484640978df6074201ec53b0d4600f2038c24114f237b201ec01b04f6324400d827b000609e401e84d9103d00f647a803d003609e429d80fd22f2168438387050cc21b743378071174e2fac58a880b1522110438c8fd920b6087414583970be2025c22d407180e2032c5ea407197a61b2c2238ba2809309ec333403d8992000e00d827b0a7600f40248007000630145828d6f0b0a2e1c26285bb07dd000e01e84d50a76006c13d8049000e2a0c01e80710b76000c5c58d6d02f22c246b4821d08ea140c6ea819f019d000e29d803d02ca006c13d8049000e2a0c03885bb0a423d140c88299092208bc0ae81bf20fa000c0cf8193034618cc2f2816b1efa3d84762904f0bee01cc0f29035004a47142c283070dde0b6476b8faa82bb001c5418185074205720c8c049003609ec29d863e830b001c6008a9b064e142c2c290a282bb001c57f832513c20a9c734413588962b42041c01b04f647ba038c4c50079012601e853b003609ec262804900e235946028b051ade2e1c2c08cb307de1a0c283866f1ffa49b2038c0490a7601c45c48c0723262c1a038c53b003600f426291790092135416e8fe5033e0bb413c807108c61e3a038c59f0e0a1984386862b17362fe454c8b1d0ed2204c3b58dd705560874210825309520d240418f78809314ec01e84d5098a0b747f2801b0346064c0cf827b00922a0c0388b8b18122c2410e818513d206440d3866d051101c629d801b04f6012401e84d5098a0b740d18193033e01c4541847f09f63f940ae8299026a06141d089e0830b07f40f682bb1e9a3ac47bc8687011a0cf42f681eb234105760388a8308fe13ec7f2815d052e04d20aec15d03fa07b47a68eb11ef2023419e88eb03d6114a0aec9e10a1e101a038ca83173a2fec28790bf0e4217b46f78bb0809314ec01e84d5098a0b7423f84fb0036067c13c804900e2057414c813522f2167c3888641030a07f48e982ba830b167c382866112f21efc4b089bf25ce10fc4e280cb139d0576024853b007a13148bc859f0e22190433c82bc80e3012429d801b04f600f426291790b3e1c4432087051faa1c342f687070cde067c26a82dd04f201c414c815d030a05ac38a86e50a0e19ac06d8def0641061668a818505ae19aa0c2cd15217e25c47e6895882bb07f48d090b3228e143c53e4071a2f2167c38886411fca4954038802b02ba07bc380415d82ba4802038c071052e1b140b54071a2f2167c388864100e205760fe8679057501c668a8e288093012429d8bc508962eca024c53b003600f4262917902ca167c3828fd50e1a17b4383866f09aa0b7423f84fb033e09e42ba8049073a0a6412383f10ada158c112822700e204d60b58715186101c623f84fb0b5201c409a903d0386069c0ae90bf22ca036c1cf83208093006c01e84c505ba135413c804524aa02ec89e804882bb2c649548a9480e334544c1404988fe13ec91e8c30807b14ec00d827b048a01c400385bb150600f46b58d651ab230145828d6f170e11d481c85811b7e430c38e866f254243241da842d212a34ca01ec53b003609ec0388007150609142dd8521007a0ccc1178049037e05747a28185082230220c2c2450a7601c4003801b04f616ec5418521007a01240ae8f45037e0ccc11781850823067c0c981a31efa3d847628201004a115c02c418584f614ec1178c0117f62fcc2c090c3033e068c7be92b11d8901260038a830b7601240bc81850822107c4f08d6103522bfc6b0858523e9101e234840712bd11a615383a088a7113420389bc883f2df44bb850f217e107680291a0830b2fec5f98a9b13122c7c28790bf20e6087438e87210cde17b48b1828880e3091429d801b04f606140ae8071080a160c54184fd052e15742c090bf0e3a1c8c3378641083a107c95a8ad108962afa20ec6d317e611bc20e8e92883f1b4c5ba8b5108de3f6c59f4071830a13f414b815d048a14ec8bc80710b3e1c1c38287110da619bc3208453083e0f0c95a92b6883f2fd45e2841f08de214c74943c387862d4a229cbfd16fe4ad45804071848a45e429d801b08a601c428784030cd501c629d801b04f609e41228e110f1e01c2229c53b0a2e167c388864108a5118e15182a71501114e6598279169e1fec540841921dd061600d827b048a14ec0c28583150610142ae84118b0242fc287871d0e4217b43698531082211bc749841d03fa25dc4de8f1312bd10765e18a9b1e262c7a208c9db23422fca202cceb0896328a0c2c01b04f6091429d827922f206142cf87070e0a1c44369866f0c82101420e91d3082110762b389e71712301c61c8b06882319bc208911b08de387c20e83d30bc2107c15d81fd12c24a844bc441f9642087454e441d96a626fc5698c39178910465fa916f13b910165fe89e31ace38448b74185830a100e1f6844b064106168bc859f0e0a3f54383866b080642fc0c2911b08de387c202844b07a62cf49508abc880b1c4432087070cde2d3c5e08acf187226ea0c2cc210309100e641859f0e22190403882bb03fa1eec4ac840312e101c68cc909100e1100e4db84191b310f3e1ce926e877b1dfc28791f6873b45e42cf87051faa1dfc8fb925f205a22ca1b8cce30896326a193c0071802) (ReplayFast.packedGroup 6 0x55409880b909b21534175825b04061b1c5e881f3080207f45a88c6719e233e443b9210817302e409c8c8481730c140b1802b1ed6054407580b90db218d41ef83b704b5030600982990142003c00d8223091a1a840608155254a0c0418f8c8482cb0c4c0c64163827e3122009c0a10036058c050801b0d4216dc135801282c7003c11183010ccd03ae1738d54818705e400e40b98936369c2378d608027199c007c00f22f60002007c00f02ca00041338e070b7a004c25182230d4a4a348a840498af61dfa009c00f02ca000413386f71c0e16c411186a50aea004c05c84d5008a0b1c89e8561247a0c8a009c00f02ca000413386f7044613543529254801f004c26485750002088c06180eb027605540078139009104a611081f0801f03ac0b181550276030c00080130b3604a470981870ba6003c01583ab08d5003e0b6819720c605b42ce87070dce065c7e38b9703da112c0078cde832f167438386d3238e2e0c64f844b19cd061e0b6859b08262e548e382d2825305b406180eb0276166c0948187005623ec8e38c3e8253030c0758013014215d426c819d11ea174c09485ab01e608fc2a0846a81d7000405082230dd603aa09ccd7905d21aca075c01309b2030c00080a104461a942cd812901d600ac0cb8361087504a6094816d027223ea075c0a10002088c352801309b203ac75484150f1903ae00080a11446088c35280c30aea065c1b084370ac215a4075419791f61dfc85d926e827b04f44be418789b2004a061c0a10002030c12c41798796065a061c1890002030c11180a10dd5030e0e880010446028435286f7002613e421781791dfe030c01b81ef066213641dc40c38142000437b82230d4a07440bc842f0d42004c27c80c3030e0db429b84f2830f16dc0c341ef8a6e48c427840c38002028437b82230d4a074495180c283a30284009800104461bdc35286a1144602e42db84f902f2114429b818788d623d20bccfe104b1004e0008223014205e400940bba4fe2d92024d06322360612009c53b0002028405d8013044a088c3754013800233fc29d80011c2601240e8853b0002004c70980491242061c350419185fe0ffc20a8c36830f16dc47e8187073211aa0c3c16d24de148c13188fb05461032024c0490276000467f8e130a7602ec0898186809300040098a231c2614ec2cd80bb014206441e5843706c2497c61f926f11f61dfc8fb8e05220640e41eb86e705461bc40244187978e2b1c48b84891fa627040fe9281089e325c63040138b5202ec0008223014214ec2ba8187044a004c0aa81630456122c952822703de004e29d80010176061c112822301421bdc35086a5002616f40bd85690dc5089e29d80bb030e032c112c59b1b9e072c40a86c7115607cc908850f083907be29d81d1827607ba0c3c1d10276061c0008e130a7607be29182630d520a8c2ef41d18002288c050859b0a761bdc35080b90b7a11640c8817a830f000405081d102aa061c11f8a23063e09a20c3c155144640742de818702aa0f2c93d91ca830f061c2af817a83a3000429d8a23044602842cd85750dee02e422c80eb0ac210dc1b5801d032305f426e806123cd03ae8f283cc8177000411180a102f2000411180a101d61a9409d81910a760004075848d0446028435281550182074405d81ef203640a46a841ef8e0e1c3438286e70bda3f540f7822517e22c5c4c08bed245a2fba112c2251a9a2dbc8a98d4e844b08946a9800f8796003a112d2110a1e46844b741ef9aa2356c5bb89dd245a355a0f6c9a7172d02ee07580010446028405d86a483a314ec09d80bb03a216748e387070e221b4c3208b831ac6357c5bc89df22d22fda05dc155091a030405d8e3283a3152481d4191830a3f748314185a29210fc85340eb8002088c05080eb02f305fc889416b88de12b2024c04903a22d4c5a5815d8a1e4682075c53b01d504d667b814d17262d3a081c233177d03d60a691a112d226dc90889be81d7168c3828fd50e1a17b4937925f23ee1dfc2879211234201260248968819f08c45d040a184ce000204bc049010723242278b2e8093113422588c6807b2c542228b0e8007112c5a340018006134429d8001000600f400d827b1506001c27c85a90df619e2000c03d0006006c13d80970002140405080eb0791000604b8003007a174c29d801b04f209ec0008b8b110a357458489e901063ccc913827d1ada32c433886730c9618c497086c906ca347c1b086b31a6d000600d827b012e000455f827b0269000601e804901fa033c0008461020608742c282bd01ea1c9c1f7868508560e5c32592e1252a0952081c01b04f6025c59f844b16a103ae15986fa8093006c04b8048819f000404b803d0006006c13c827b0aea1ff43de87eb019e0a648e1887d0cda4102067c01b04f209ec25d809780060004264809725962c0436e910a812f1e3c000c03d0006006c13d853b0002025c0508bdc812f00f400180cf0b5213e437d8096819f14ec00d827b00022fcc4c48a9b163e08746048003180211c40d48dd50a2a13245fd4097800214ec00d827b11b9000601e80030a76001c2d484f90df6237c29d8003007a00040508f388003000c01e853b000e16a427c86fb01d614ec00d8003007a09e400385a909f21bec04b8795019e416c145800111aa032c46b842b1ff1)) (q (ReplayFast.packedGroup 6 0x48c581bb0d5a3b1c81f81a1038a335c669800f03661924778833b1e8d06ee28d832d05c647220d9cd09028a003a09cc49111320bf409c40fb82a603ea0d2c1b3030d065e2d48df0831b0bec17c8ba0830f4854719400f801e0bbc4d9417b821a052a0b6d2b312d1056e3b8876f06d1052e0008049013f04ec2a58e9c8093012404f4097899a004a024c00124de025c0a580491d3a497c47d90970e2219042bc816d118e3bd447740978296012474e925f2566025c27e926f212e1c44320815b02db11346598b2e82b7425c3828fd50af2231c477821921c205b41ea85e08297052c227844b02b505b687182a30781056e93787931191052e024925e828f069c42f4049809223d209cc2f9184d04ce237916082631f1490240cd9062210c17b882081431e94121409f80f230fa024c079187e0124066809f0141033613685d70d85028602492771d39012608e8048813f4acc04bc14b089644aa024c079013e012461f80011d3a152c0a08149116623ec2bf821708e2167c7f491511b5a1c1c386870508521b9c37e85ed0cc21b5404a82d12526169c35390670a1649ba024c079187e027c0a892b300020124459857f0b3e3fa4383870d0c7219bc2f682931bf2069c04b92a924dd027e05091f6809304e4099811d000201e404f8e9d0092166c2cf87070e1a1b9c2f69151085203343bf88fb066641a47018c3f0a96052470f83d70d21027e09c81330262047400080790b5213f474e809f22721f3483f90f2813f027c2bd857f124e461a04fc59f0efe22cc9378e1908de4a2c04f81ca827302848f58133023a000413292e91fd2292420c87d28267047400080a122f21674383865f027204cc03c8c3f23ee387c9378257231e0dfc415413980f230fc050800122f21674383865f23ee49bc74e877f1166463c70f91bf0fea0dfc477413391461f3c80787e48263047409840cd819600aa050d1510992033426c811d0b56140470c85550142489440e40cd89920332098c00100f249bc61f8579026204ca094c589119902868bc859d0e0e197c06683f71f960844323837309b2069413f8501052606fc295800100f202840628305027204a43278d731b6a36e46d88027017e46ec8a24139819a0fdc0d391790b3a1c1c33788b32552025a099c63911123fa474e4131a2be3a72094c871126629946ec8afa819b136403c80cd000230fc74e877f2566149470f40eb8afe2b4a074c50b104d037e2878dee819f26b422589be817f0bf417c8c2e817b0bf424e40838a2614a203cc4c5003b13542cd808300f2007426880bd0bb202fc14d815b18f502fe05f80eb0b461c3466b81690896462c2f680e9019d02fe2cd8505054a2fa409480bf1f8502f62cd801d09a216a403c80830bb2271c05e4083821e007203ec2b107fe112c598401d80fa01e400e816d09a2167c3828fd524de497c8fb877f2422020a03ec01d00f213440b6859f0e0a3f5492f926f23ee1dfc225844d2422231a00ec4d1003a01f409885031da611fc06584c280fb01e406f81330272135403e413991ea13fc03c80010ae6454414e80c08267037c00e813186de4542094c14d082a0c5203ec59b02da01f479d843123f20a3c0c8850b1f85037e26a80bd88fe3b4c27d84d102f501f60b6859d0e1a17b492f91f71d5249bc3bf9165077a0e7c8d0888b089a052a03cc4d500f2166c61488f5003a01e405e811d0b3600ac1b7812880f3106c26880bd00f207dc08d807c818f433467b407d99ae0b4c89d81c480f3131405e801d01be0a5403c850303b6078413681171c6e04cc0d2407980fa02f426880790b461c1c38686e70c5e17b466b82d32316334c46d814680f304c469a807d003a165c03c84a30ad248cc28c407981be045c0009001018e0a5403c413184da007206fc8f500fb046c00e807d04da34d203ed15100fa4a34251407d823601f4281813080fb134405e807d0002037c89e8521037604740e186391e2e0ef493740bd8272061c63d8ed309aa400489e80bd08f601cc7194187827223d20aaca690b960ffc416413989f616a42b98fe31da602f4105813185261b140f0401d803a061c55a401d830e31ec26a81390262007490a800702aa409c281913d037a40f403981de803b063409c8187003a166c098829b09a217640ad401d8b3604c409c8ed30b5200042b980cb09aa11ec262913d2002007209cc18d0002061c05e8131098a001c2d586df0afe167c383870d0cbe1b9c2f68d09220a335c1698cd317be24a409c81c1001d04e65ef892911b604e20c6cc7b030f043c098401d80e61664116801c82f744f40bd41558a06120c2408073037904c647a81550262140c2b98293014245420aac4d102a905e601d8359060d055647a91f7017a04c493788fb0a16425c38685ed21c905460008e9c827307044d240bd89a213ec23f84d51da644f405e413589ea036c1898e108263131426883ce81d314bc8d080e8820712cc7ff86e481eb087c21e8419185503ae2d187051faa1c342f687070dce040c07a81348183174c95740b9852230bc20c88288143175c957401b82c63e32009c4851545003e22392908003028400783d10001003e00982990142006c11186a106020304050801b001e02e41b78c84817315d429d800f0182028400d917b0446004c14c8e071c26123404e86a10276) (ReplayFast.packedGroup 6 0x3e78d80211e9e3d5c00a800f1e5a00dc00c8eaf004e03ec2fa861b113a3d6200cc00f028e030c03080391ea200640a940378136026400c80391ea2382470583331fdd003e0108f4f1eae051c01b8345001e3aba01bcf591e5a3d5c0a38015113a3fc42fd8045028e0054072400f806e003a01cc3111e3608247ab80211e9e0cdc00a83e70d26043434d40219eae051c00a80811ea21b1477280211ea6057c7578169007100860108f5505b60d5c92640459d5e03bc061402181023d440ad8f57067601140a3800308c200540af8eaf04c23b94010830d0bf6181c2508049084e05a61f38f1a82bf056c0a380c300c249320adc14700020caa072c02101c902060ad81470101056e16c834d02a7026c04c8e091c163fba0a3c10f000500b60168f5482533d6c0f48f4a821b3fc494f8f2c820f0084042853e81f73abc00a805a81ab1a5430d831700160352072c3f91dc902060008de080cb495c1ba82cf1cde17da031c207084900e619f8038807b0cfc1f380398102008200ac015091e3aba00ac0151eaa037401e8efd06ba494a00ac063002a0dcc01c4063802a041c77e803d9e3603847ab4039802a00e41308efc802b00547a780dd091e41747574039807a3aba016ceaf068e3d5a00acee5011203741c0802d06660cd41a18f511d5e067403181a11e6e00547a581c700ca41943018f5b0cb607a4825402d9dca00e47578381005a039476f86690bee17fc224868880733b94094801500723cdc1c0810d03423d2c03286050c1e09d47ad906501f504a677280dd00c604361aa80fb9eae17a47a840e587123d62064c3812531030e00080c4807b03947ab400f80020322001c00f007a166c0008d090186000c9598707172a197c073c1d700f100f60be810d007a2e52041c50b0512375431e85490e4625ca01ecc91001e051401e86630c522e0c2658cd2807b000c6f4800f807a003c43d8c9102f6020a01ec03d01ce32440018793038902fe26680be8187324484b81c4810708a45ca403d801e31ec120803c8007051c0018b34807b335c07d82d30996334c23a8083156a00040e281690852054c8c584d5172a030c01e86290c5e18c42f68e93205e04a483390690a62236c1c382b508ca023c0ad403d8b0a1c844b982ab054e00f20a9c333099603ec2908169010600041698ab51a12071466983ad0b0a085c23a8153078a134c5ca81c307461acc28982e482a7334c2698333172a0c140dd92891f760e8c62e831d18d903ee04184d3099623d407d807302be054c0c3407389fa0a6c0f081dd00e6069207dc00103ee10e41da8b9519ae2ad468481c519a6161410b850f08de178a061cb9519ae2ad468481c519a6161410b846f1cd6436c38e87230da61bf43208e9307a60dfc7008ba0810700042c8827309a6020c09d84cb172a335c68481c519a602ec10a8e7c8107132c47a8083038a335c2698b9501f6334c287846f0b02090c122902f02d60c440b780c303ee14c406586f10da63a4c0dd84db2315030e07d84fd04e6164414d81e100e6486422c80c2848b143c27e829b0ca61bcc29881f7242a38cc03981e08487136c182408399ae020c2698b9481070b4c0e2850b0486132c0e2849104e6148426d830523160eb47c791f30746020a121c27309b6132c8c58491060a071466985211cd642b419a8f8e8483003c47a92e50b5631ea11fc2771036238c0548a2083db15cc0f6423d86e6046471b423386660cba118c1370b1508b610b82a7236908ae11082ca8453058403c422784be3942112c53306ee138a110c13b00f108462c2878b04a508362cf90970af6313a105d245141507d6028806b071a41ea0f8c1e5206906d60bd800682fb00046844147888a083209cc54f028e379a069c3b70aa501b60a282190e15007609d82ca803712cc197401784b2006c2cd9173032a063c7ba818902fe137400e80170a02047c14d81e1020e034a00bc01b0b3645cc0ca8ebb03123cfc012818f1eea022c0bf84dd0a5605f410f806d002e43b4196836700b217f432d8ed91fc23d9a036c0fd1d763cfc0128f751e0e082c0f881b51ece48a40f18e7300da0d9c3588eea803704e426b8287060a006a09cc13902fe13742c8801d032a063c0c4811f053607d429c85b5020e07820fac84101a63dd209cc17f02722e52085c5b702150076136801d04b104362698c90803b08440fa84d502fe07d4269826d00563c1c00e84d3021a1f5200ec189003907d608a81f4843f062402441f584da07d412c420b84163e6a0fac19504da09640c7826d03ea136c2098f7501a6084608680c481a73c9475d824b1d4e3c1c6c2809101a5082e4278861015e214489f41f5822a07d2104cf5107263d620fac26f041209b41438e371dd64b7426e852b04223dd404381f5009a3c92104c26f050e09b475d804b25ba137429582111eea022c0facf75056e092c7c281e704120cbc7cd86550cb63e4c33b838f072607d47ca8dc91f3a13b47b3420384ca193c28788a283e34a5c19682e3086d07be2c892e283db16a427d8fe283b724cc0ed8a6483bf143c6ab41db816633920e8c4710a164a2207dc22901f505960a28164838711bc16f90dc83830bec51441b383663a4a0ded0cb1d2506ce36c863507bd04e60d9900b0272462c0ddc2fb05f2144c634900718b106ce1d68491060a)))) (q (q (ReplayFast.packedGroup 6 0x26e04c826f1165026608d80028123134c4fc4037800234f2014c0030052046400180290b3647ec0aa8dcf006e326426888ab0a16046c40a9213039500de6e790970e1a17b438386e70af2166c01591fb08e236b41bd80e92206092426388548053024401488190812246c2278c72805302440148471051e00dc85840298122000c14781ab09a20644285859b005619ac08e80288123024426a8c3e8123012447d926f02764422046cdd3146902260008a448103097c3419050802f136c13984d3002d01f614d819680f7000414140778fe2112c3f9407188c2000a022c045217d01be155918480d71f3419982f905f6028447780a91451019630c84aa8073173c01c4063866612ba02fc5cf0925015e1518138808f3bec0238c2c80ab112c5c7404789a6000c60d80470f52306c84b87070cbe011c03c813b242e08e446280b31649011e2688229008e13142688f1500aa0832023c2291e2a0a542eb81ed04da011c262831525050156383865f01ce2cb4585896503fa4b0c2628b28809b088490b40479e2a2cb44ce8c55098a06a44948c4e808b11bc287871d0e3e1c8436986530bda3a4c81783350a5d01062c4850f054e475a01fc59f0e0e1c3432285ed007b072416b91a0807721bc20b8ce08073174403840378276012201ac50f0266467c2974031847e228c18987ca805b112c41f40299e760a3c151807c8047121477c401f815602a44f94019877e1f2200ac57b029e12b2007c08b1afa009400f400b8b9a372a004c00b003200241a68f4e8013003c77e8f5707b600540168eaf00123d4c005801900460ccc03283511ea900660168eaf00323d3c01480191e9e00b40078efd002a3d5c1ed80f3103500a61a28f56803300c40148f5500123d4c00582d9005a3abc7ab83471eb2119c00c8c10806300a47aa800b1da23d6c16c80091ea60ca42a286b3211e0064023830500f2040c25f805f195900a60168029076100b60058a6100160d540078efd1e9e00247a9802d1eaa0dd47ab83db0682302a016c00b06a619f478d802d1eae3d3c0ce8f37006a003c77e8091009a00247a982cf006201ac01c85650c3a00da01cc0091ea60b3c1be800f1dfa0f6c018803b0606024400a8141016e00e4309403b801e3bf434680398c3600de7648f58805b002c1a9802d02320eba016c00f1dfa3d5c7a783db00160d4c0048f53002a38dc772837d1055002e00580091ea63d44016861d02423a647ac84351e5900b67a88f1b001e00e477e400b801e3bf478d809100123d4c7a8838d002a00b47a7837d1dca00dc6fb800b1eb100de0078efd012200247a9838d002a0dcc07e8f57066e0f9c33d80d50c2500b678d803b1eaa3d4401f8ee5007a3abc0168087006d00b601e8eaf1eae0f9c1ac800f1dfa02440048f53071a01ac00a8111005a0ec201ec0091ea6005401e8f56807f3c6c01d8f5500123d4c7a8838d001e3bf400a8e091c1600fc7a580411d5e008c0458f57067e0f9c02b80d50be90106362810906b208f42a083ac807f1b14084804103aa074c7f583b2807700247a9837906ea3b947a786c501fa3cb40078efd012200247a9803b0c3a413407c84351eb100ee0078efd1ea200e600a8add247100d61b98ee4805b150c29b81288017414c1f586250d3e1a4a004c00b1dca002401a802d007201bc7a74039807203f401682e11e5a003c77e80931eae005433d81b90c2500e60058ee506e60022016c00b1dca002401a80771eb23d5c7a8800f1dfa3cb4049800b1dca005407e803901363d3a004cf591e5a002c7728f5706c238247058eaf005a00ec0458f551e96002401f8f51067e015407e8109008a074c434405587c6003c77e80150d8a01247a783db00c6391201dceaf011a00b2005c361001601547ac400b80f600ec005407b80f63d3c040800a80f73d447ab8f1b001e3bf47ac8ec91fe63912005c00f1dfa0414005403b86a600ea02aceaf010a00b201dc23b0a3500267048e0b06a23ffc170851b07620ebc2e98e8f01824114004807a806f06847a5402d9eae3d4c0078efd1d5e008c00a802d1eaa0d1c02b85f50c363b2478d402d801e3bf47578023002a00b41d7833300ae17d434a83571eae3d3c722922f1ea100b62308f57001e3bf47578023002a01542fa85fb0d2a181c0168f4f068a0f6c72284231ea20f8476e402d836200a675780211e6e005429585430a6e3d2c7ad808b03d243442fe865b0bce00dc102402189420d5c182400b801e3bf400580911e35002e0058f55001e3bf401480151eae0084016803b01863aba037c34f0e2500ee0058099004100b619d802d1ea100867ab800b1eaa02240078efd005200547a9837900de180430286170c1e02d40648eaf00420cec2078f51075206847688f4b0a5a3d6a010c00b002a003c77e80291eaa3d5c7a9837901923abc01d808900de18143078385074a0fec35e8f5105b20082064c347020d002e7aa8f4f00160d047ab400b9eaa3d3c00a800f1dfa3d5c34486010c2e02241ed867b0016032204cc35b0131030e1c1810681371c5402082db09aa0c3204cc2db208500b619982db0ff200b47aa83b1097e0c12016c3990666410c016408185b605e2022c00f1dfa024c1c9801507c6116c2148fe71e9e00e672286150cf500de77281bf0d6100861a7830680330de418380411dc9) (q (ReplayFast.packedGroup 6 0x80428582a30b0a08748d190c304221c7409286e7125e03541b191e0829f055428180550002289c0298a0b14020a8c2de81150b5e172477d8f1520e6053a0aac055022a00045008941144e135c02980550002282c15181151e2a07f415d86811faa48440a7c4cb14490206269811480ab045402a805f89a63bea02ac1150272017c02a899d00a602045cf405580a601545c681150272015402f814f1319054e9339210829f089c02a850f022a132c60a4055822a04e402a844700be0454225814f04e6132c0a9815502b7143c1134155822a07bc6204153822a07bc4ca414f80be263c0fe814522862a8202ac05300a9017e02f8002828f16442da86be80bf16f408a85af0b92017c08a413989ae3c5208ac003022a295460d809d0f263bca099c16700f104a623c847720aa02ca090c13b00e504462548008821b441484c8a70820f0a9c22f40d3a1f632e204ec14724bd01361c4809c806f01345de84cb01a62eec4bf8bc3256600da069c04d098a2ef2026c04d01a62f0a07fc1a721e902d604783890169027608382ae809b2c3c5e2809d177600040268a0e81a702742698bba813b2f1404e810d178200545e180ff09b62e3a00ac50f08de092c08480152586446c335870d03e218bc2f69089205e45941c3808f01a503fe237810d1782143c088409d82422ef407f8bbb013a2e3c0868bc1174206341cf8649178903fe00e84d31785007604e8b8f02422ef454585890b3e1c1c3698ba101fe2eec0008079003a283a090c09d171e132c5e1812117760634094897f1d2200da094c10d178204845dd809d171e132c5e18a8b0afe2e841cf8d9d03ee06346d7813b0296001c0398f38824300dc2658bc304562a2a088d2891741027626a84db17862eec5e2809d099a2ef204ec10d17822a2c2bf859f0e0a3f5438685ed0ec2459486d90bf25860e2404782ad0002027488e8a0e821b13645c784d7178613445dd84c9177a063470f4109a12e04242cf857d18f1042684b82c92265041e15f80b4820b2d2403ac16d140900ee01d8074820700ec16240fb80763632079c03b209103a601d81ce81cb00ec93a40d580760732069c03b1b8d034601d85ac819300ec2b240c580760ae2061c03b217902de01d907a816b00ec85040b380761702055c03b0b4d02a601d8182813b00ec819406b80d6395a018ce370316411497280308137498417c81c080e305146ef406b801a36da034c4b309b9019e2c290a4807700040348067212e1d0c2d1875d00760f643c340698e0e000433780690eb6421c3a040698cde112c39e90870ead019e0338069089e1dda034c067028e1cd2033c14700e2026c0a38067013a1cb2033c0a900ce01a4146863d0e46484436b84cb00d502a60a380a90e6611343c140a989ae01aa04ec44f0ead026e397844f0ebd0246057822c80e30044035c78508961dd201dc6ed210d00de0008a0e806b00045144031903e395a008c2810021007e6ee8e9280370c3c00f88b5015e224a008c4d70002004413780310122006c008826f006227f403585d11b9627d400184db13de02a401a4031802200c418480188063004403584cb0ba2372c26d803714ae00c451340378ba2372c265806b0036136c01b803b0062000c008811b19b500ee035850f08de00442e88dcb1a364a24515403789b6004403585d10996372c2698a531df600c60688313081608cc794401b806e0046184801b09ae174426d84d3002208bc03580311b9609bc04d884100e2483408d80c51e023c5401d84e705f6102c055409b845e00c46bb801b09ae174429c85611b9610e41dd407195b21fa42008ace8023135c038801b045e01ac01885d10996372c26d84d323c63bec68683130022026c788809d11fe3f0204ec11b1bc1026e2e88dcb1a1a0ff467040718922090a00dc01b09b60e4200dc26f0036026c0388af10236230204dc4d300d6006c01885d11b9609bc26d809d0136346c361895715860bec809409b84de17446e5806b0036136c04e809b00e22a9408d87c0813b011c56a900715d2046c45c409b80d6143c00d85d10a7215dc1378adb02ca0bec36189548037136c26585d11b96006c23e80538006046c754401b8062006c029809a803700c42e88dcb00363fd47808f071e060cdc68d83e71ded014e2698217006208d4035850f0ba2372c331863b0c56014c77d8d1b01a630ba029c06b0ba2065400484a90a1e141c0d080531b960274184920c813b296c1a5409b9fea3c22035c0030996046c3bf40318006047401885d10a72158c04e86f509960264451403189ae17446e5806b09b600c404d8cc109a602ae65e8d1b196e01141558b4281530e6437f406b8006174426984db09ae14e42b1809d0dea046c08e8265047e1f340358adb0c9d00c604e8031015202cc05780ab0006046c04d82170ba214e42b186f50aee136c26988ed03b611bc18e40ab8ba2372c48f811710b902a600180310ba214e42b1809d0dea046c2704031806202a4001811b0ba214e42b1809d0dea135c26d84d3016a02ac08e8018816b229c44a88a105f62b6a018c0a9076e000c08d809b0ba214e42b1809d0dea15dc2658dcb042e02cc05784d709b6134c08e87a1040600c423781ae8153000c08d85d11b9602a405980af023a1e72054c0030236174429c8563013a1bd46e5844d1135) (ReplayFast.packedGroup 6 0x3e000800f005e14ec2cd805f060a016c20a82fb0059016e017800f00c2425c3828fd50e0e19bc369853b00aa001c033805b155e13f4706805714e5019e030812b00a90186007805f0a7601540a580070172168c38387110cde19040308ad3149a4acc2a589bf027613f414d92b516a5018632f844b158220ec8df8a3a80bf003c00181190295016e12689f280ab14ec04e402d80f63e32007c02d004a003c45c402d8a7600bc886802d008b0004128402d808a01540168ac921de027202ac7e321de2032022cafb10e2378c6724033983e210a016c02d0e0e197c894402da036383a015c43f002301540088f39000228b4001802d023200aa016c05b00d200b429584d10066017c662402d80b601a40968045005a016c899809100aa1304662404580b601a4022913300c2332c66380411589018602d8069025a017e01680912265016e022802d00aa051402d805f00ce1aec0304067808a44cc665815b198d01160018067008a272402a913300be272c02d89cd00c2143c23792891345017e2658054808b019c02f804509b60152022c00d005e01ac02a85cf005601f426b802f226601141538ae5156607445714045805e015489984cb1c4a01140c2406b801a01542e7802b00fa44cc6938ae118fa1614153806b0a0234a4285839f0ddd01ae00680550b9e00ac03e829b1dd243aa016c02d105d01a602f878900cf134c02a406189b600ba02fd1e900a9016e26b805580aa3ce464291330f26016a011d0970e0e19bc6eb80232551016e599844b168901660f6800280ab000c08d802a80a30e7c017404b85f600ba019cae109a22b92011c507004500ae4798c5b089e2412010c59504b9003e000814b009204ec1658a30801b0034007806100a200842aa85710ab2068c1aa84cd032a397c72783f5022207ca007c04b005e01442b9800f1c9e0cdc6cf400f801a0084015802f00a215cc2aa85710b7200cc726819500aa003c1974055801a0f84077806a80570144006857100560f847fa806a80a300340d18e568097068c0064021801a068c0108002806700342b985dc80430e2c006835d076214dc72a8e57006600847274033801a3b441aa8e4d004f0d0401740218676004e26c802e801f004c014813e801b15cc0068027005e0084013800f0aaa15641f984c9065d009e0288032801b00cc00785550ab2366c6ba8d9707e60f94025800d004e35ca028c00f0756000a025c57108260eac015403b8226000a007c00f00670e2c001402781e2361a012c119000500860108026801f003c26690150ae600bc0128d97004f3a1c19c83051cf5009601785730042364419b92c4804300bc2b9834525a9003e00185b3004201542b9857109ba0d4419982f5004a014401380331bfe390c74481e700aa390c04580590bf203a40fa83951d2a3a8418c8521001e38aa019c055006638e473b8e7b0116079c1c983e30075009e02a8e35004e022c35b403380aa00cc7208e870116079c1c980e88067012c02a803300b217d434a8e451c7637f40f3805b071e3a3474183190a423884007c4df001d00ce02a808b006638ec13083e3001a36d2028c0551b06363c6c58d971b22366c0f383e300a20e4c722800d20f202dc6b9808704c235c202dc39701d100ce02a808b010a36aa013ce631cca39b47228e70804b00946c780331af500860cd802700423932013cd87004e0624004805b06a200bc1a28e5680b70154718808b1cbe15cc2ab85550ae20bcc727833303d5009e02a805b1c62361c7278027067249a42fa8e570d2a391472d405b8ae615c41a8806880ab015402d8573060a067c726805b005e017c92c819f0686395202fc19f1c9e067c02d802f067a395402d8dba804b009c0128dfa80b7017c06e8333033e01840c781991b0e00246fa8123004a016c2fa904f1c923a946e2405fa57a07dc2b881a1033e13642668d871cae017c12481f30a9a4b0c6e7405f81c6371202ac19f0342361a023c0470a2a14246ad40539a9a161c6a7404783be354a017c02f09960452017cf6f005e011c8d48053022a16ac46590eb05361ea2023c055005e2cb4017899d0002289c10c824b25ae011a02ac02f155a26740178001144e04548d8805e805f00bc02a81150002250426b8f1510f6282c10583a0805f045426b808101aa0aac10b824b00aa16042528f150a1e02b4033871d0e3e197c33786e70c96441484f868b2526094c12a802f0202024c0928173000602ec21483a7035a18b423a8e0301560b5495040bb91c202ec4c940d580aa4b340408b2702723c54287824b094a296405dc29b00a604542b885cf00fa43ac290887b01b639d2040c08102723c52040c055022a02044a8897b00aa02040a989648103143c29584a500a604542b8808101760a6c03e85bf0a4239d47308273022a21ec06d40bb80a604542b888e7017629bc45881530b56386454340bb8e2e0452040c1150ba2173c52c81531f89015604081391e2a015408a804725ae051410a821914de164413980ba8103000409c8f150a1e01542c0811513de2804040826f141502060fe90d280ab03540408efb000204548d880548273135c08a40d5822a010409c40558022282a029c05500a616f42d7811502aa172427e85031e2a3bec0008a0b1402289c51a8a1f029e051c4f780d52229051e0a3811481ab))) (q (q (ReplayFast.packedGroup 6 0x4e010844b005a004c0bd801500421134463802b001e0a6c27e859b00c200c608785d8805b008408487070da6004c00a817b005a12541e9800f092e112c382870d0bda1b9c0df8b410af217840938b3b167a1d540408b0c805b112c2388b3a802b003c00a85a909fa00b401e8002805b0084018926f0896000c08c883b0832076401640318006010c087925e802b00840098015006a112c01881090e0e15e43828fd50dce215c0218baf12e60a149274043a4f2042201ac021006a112c655403582121c1c36980210cbe385418d83dd213e00b60008a3a802b008400a81090e0e1b4c01a81090e0e1b4c0168cab027602f200ac01300420424383865f0da60124016813b2132023405e800f02b2010c11181090e0e1b4c09d849708da329c00a8c9f0b2a0164015404982121c1c36980359ba604ec016c0990091008600981090e1a17b438386e7001e06fc0168c650eda31a4597802118c61a5c8ca918d0a16493c0f1921301c90086010850700cd0086016801318ca31a400a8c61001e2cbc08487070cde4ae40d380210d1600d2010c02d002631945978c69002a318408487070cbe0a8c04e80990092008409d806880cf003c016801318ca2cbc634876d02121c147ea870d0bda06fc909866b1d3614bc8b381e701c900b6007814b0026042438685ed0e0e1b9c0df807508820044001811b013a01dc2a5813b00ce0504016875916a602045a68073001e13f40bf859502121c342f681f70a62032c2838096805b042438886410296003c001811b013a01dc2a5813b088200442d580750f2601f427e802d00e501f608487070da633cc05f8e1480ef052c08480030236027400087110c8229346598a0480eb052c04c809d00ea2d2c3c98cec80eb052c00781090e0e004c22080110e1a17b43698e1f17060dfc09d8067002a41a429a8cf303ee01ca033cb4f0f2633da009c00102121c1c36980670276374c009800f0cbe000c2e98075013a01dc00691a50f262d3203bc09f00cd01d608487070da6019c09d80bd00ea03b451d407582121c1c009806702761b4c6e98003017a01dc2e9800f0a021c147ea866f01da28d4501805700ea12641d5809a80ef197c0078a19089a017c46840678026019c008843f013a11046348793165d019e007804905361404033800280632cec5d687931955004e018801280d328a484c8b2e8063003c1498333006204ec034800102121c1c369808d059a0bec03b40318baa083c1498501009207841368117023600c203bc6d31ba60f1c166402d83ee00b4160809c80eb042438886412166151c909400f82f601dc959800f00e901de09e800f00ea01fc08487110c82003c03b89e72012003c000807f02121c1c388864100ee25e432f909f010e1b4c045854b0292050439d89e7012602ac38685ed01e60af4052807d0a5e0e6c4d6407d801e00040a581090e0e197c4bc909f010e1cec2a5814902821b4c04580b30ca2034482b89e70cde03f42868d7d036e03e421f807c814b14c407d8534812707ec150408b88e612541ee807c810f029403e407780fe042438886410582003c03f81090e0e197c3828fd50a961e4c0a089750e6e00544b8817f0af20524369824b040207ec04585c70a2202a42668009005e09c4178807701e6021c80b408b80fe04243888641057a003c001846100fe0424383865f0a961e4c4ba81fb040200544b8817f0e6e05040a4870d0bda1b4c12585c50a5e040c1c486ab0152030c004827100ee021c11a854f04361254064837f05e20e92043c0af12d1020634b9195231a493c10083890dc101fe03f8d15249501fe2bc857f12c1003e03f8ee7001e042403f8087013901fe03f825f0101021e93c80ce801f1244007407f89221c1c084800f801e01fc0014081800202045068a030f2628ea040cf65013a1e4c2258a0480eb020408487110c82000469e80850896293404e807522d22512042c943141a280c8b48a3a8103124400780011a7a020420192df099a28ca040ca1d00f627f203ec9bf2566293203dc12b0afe0f0c14f924a80df142c15d916b0d061a1c2a486e70bda0892035cec706be00ba006c00d00f901a6006845c80cf00340604061801a4aba02fc00d1fed016600683cc807b003470c402d801a0b0a00dc05f02760004017801b0842105409882cb0fbd006e01e805f005a0004007802f00c204ec033813b0b461c1c32f801b00b215e4034913723a901a609d909b0fb901665608c69046e20ea00dc13b0b461c342f6806302ea112c80f909b00360164566406385964ada030c00100c2448c030802d000234f42d1870d0bda00bc031806b1bde01a44f8406b8a1e4492034c001005a34f42d187051faa1c342f6802f1bde01bc5014063898a003a030c02d000234f42d1870d0bda003c0178a4d1452037c2628a44807b017c007816100c6017c09d802d000201a404e80630b461c342f687070cbe1914003805f02760004007803d00c226fc3df894b237e2582030c0630b461c1c322870d0bda001c02f813b001e00f43828fd5000200bc0358955127e018405787ae80d70b2c81684c5128d018e2cd802d000e017c09d800f005e03d414883f100c615e401f40699a7a019e8f5909b1d462b3c05787e880c308e480f863b08421c4484b87ec80bf01e4007405ba12e03ac2cf402d89a2) (ReplayFast.packedGroup 6 0x1a026c53b1e41012629d8e46808f14ec1f64045a11e001a021cdcb000d01062e78006807f1694003403d8b1e001a01ac53b120d00ce29d8ba8806314ec5f8402d8a762032015c53b143900a629d80070b9e0274567802912aa3cac7e740299fae0034566850b011e2aba012c53b247e27fa007c53b013a0a9c4f9400b800e136c00384cb1f2e002c75c80771f160e44003400b804a0cbc00380250ff200a46e5800b0b6a017426986650a4e3e2c7cc800f1fda13ba007c00f00960532012cf971f2201ec75c8195033a3cf41278f9700f63ae40d08f73001200a40f886431fe200940778f231e0a0f9c06b40299f2e00a40038015005600b475c8e37065e372c7fa810a805b00547cb80771fca3e2a015c53b000e3e5c08f85cf211e14e42c6832f00533e4403d80731d72084c7c54025800e3c8c7cb80e11e0a136c0454011a4d6008c31180070022135c8fb40118a76001c00880230002134c26b84db0996009404e877f054e019c816850f0082418438e871f2022013c32f8653201e028c81780b108de04a2012c53b013a27cc5248a451486019c816846f1969008e00391e900050046227844318b2001c2c7801107e5008626d8006803b134c003401b81a62bac22a8b00802b132c003401389ae001e29d803f00360004022801301120074003802300620032009c007004600ac022801d006a00b400a8033001a010c2ec40078056001c009802d002a010c00140138896001e0098049000e142c0478034802700ac0228007005200940098035004200f410c829b0a0601bc0fb80ff010500a6003850b00560114225802d002a00cc014821905460a6c281885f034e029c8bf40458056001c0fe8059010e45a46118687028a17b40228048800f007400340438e3602bc08c8046803b000c00e80430042013401f4043803a000401284d10092010c0a2830b0025007600080530056010c04086630cba18a47ea9081010a1344024844b007e10fc030805f003a00cc0a2806d0936008c27c80568103021401f84d1009242640a2843f00c2017c040404389b21344021404d806a000c220806100bd00a6014863d0e460132047c471011e14bc86e86f106f6481a047c37f188901660008058811b085c2c280f681173c8c7cb80e31fea3ae2022c4c502ba0112044c44b0041006e00e844b0035021e009808588960052040c44b0065016e02d80cc805f0cd4017407f867600ba03ec33d005d01ee19f802e80f30d0c0174077868a00ba03ac417005d01ce19b802e80d30d1c0174067862600ba031c40f005d00461e2801080c316ac008405b89220282026d211009901660128053889600b201bc02f09ea04d41f690471c8d00ae014844b006d008e011844b005501362628044800f001c2ae4049800e0dc2023c0070a99011600384048087001c0b1403f800e199a01ec007245500de0038bc2806b001c6334033800e26aa016c007147100ae0038ca88053001c5d84025800e292a011c00719e1008600389bc803b001c658401b800e33e200ac007167d004e0038b50801f011c0294007801e08a4003400f803a003c019800f172e00542bc8013188e006a009c021001e004a00ec0070452007200dc00f1a01004e5dd8e790f1d001e0018013000e006c21f80230021006e01290970e0e197c0038013002a006c03c813b0896043200dc025000e004c268824b0052006c226844b1676389c15b90970e0a3f5438685ed0af21a5c8ca8973231a079c1c482af011e046c862872b018900a61258025000e004c268844b003600a44b38e27212e1c342f6815d03fa1a5c2628b788053425c3828fd50e1a17b42bc89630ea62c6c58e8697232a25cc8c681f903fe013200dc025212e1c1c32f801b00250096009802500f204ec0318014804b001c2258b4100260424383865f0037039c00a400780260004003801b02121c1c32f82212349006e00980790276001c00a82cb15a5001e003809d0026009426a811d00350096003809d0236087c8784007802613440128013098a05349098b4f0cd60aa486090970e1a17b431787070dce0adc003824b0af246846d0852f0e7226dc4dc80b508ea3b3409784e4804b004c268801300f204ec00a8579242e25a401f8b4e8027004c007802117763394000879302090076012801c8043026400e4013803a000c08d80210026003c59b40138f26004a010c00f182d00760078c3e802b05440008deb0006000400e82290042251400a8d3d005228d434b81fd02360272014c001002a34f400e8229004225140f6803703fa4b0c2628088804300ac001801d002a000469e8023004200a408d83c50dc6001a011c133030e055c03c4021a0361c4432082290002046c2258084803b00040078250802b003c268804480272e5c007c0150026052c00781b5000616a402f817b003a47ac6578baf0b3e1c443208cb31679007600a801302f600745448bb3001e06d427e8b0d2516008c5d5401d802a004c0a5800f036a13f414d84df037e0074560857f0b3e1c1c38287110da619bc33086411682291c7d692b4803b425c3888641002a004c0838cb314e100562258015002605ec1f6801302f6007402d87070e0a1c443378fd50c82110415d801103ee008403d8ad28043052c00781b509fa15e402b81211fbd0056009817b08960074539812b16a5)) (q (ReplayFast.packedGroup 5 0x1240064007800e005459c80038046004c00191ff00aa004c00180c7002e4502001c00900260084252800b002e000c00e803b060a016c2938fbc8007002c00b8013004200740118005001e015400191410035003e0058009000a02bc010801d0046112c007803301222ada007c04b0031002e00480130042012400e8005172e008c007846f0022002a007c04b001e02bc00cc1b30aa2007a007c03b005100260098021004600ec002800900ea003c00c802500963a4c36d863b0fda0f648074025803a00ec43840198042002403a801d004600ec00c802d009a0e8200cc0170b02012c2378e930c921b4403f8064801f00ec7a440098026012400e8023094a01540048ce1147e2b3c23780711376003467b814d2281002600e802300123394237800f002301c4569400f803a33940098049001712940a189bf001a31a4679814d011d002602a8021003a008c0048469159100260238008800b00846f58005002a28cc01d8023003a004c00c807514862924007802b037900260de802725b5001602a80230026005400880251ef60014004894703fa299a004cdeb0046009402a801721ee36fa002cdeb004600940048f5f00163d0c09180111ef607940028ec3002a004c0df8dc30c66413c0bb80170a4e3eca015c021013500a6225883a80372abc56480510051005e01180170a1e004c8ff4017802e000428780131a79005e2c08217005611bc00b8055054e04dc37c8727057a1a0c37e83b507d20fcc00d401f87aa0f4c00f82348057143c015801d002600c2015c50f005e00ac01e82a7042e160409b9003094e0af434186fd076a0fca017c2170a1e004c00e803b054e08c4437402b80260074686401b806a160428e850f054e46c400d817108de085c28a82bd0e4e1a0c32f866f0dfa08d404a801300762d6442c84330bd606b200dc2a7011900160d18004802f00fc0024011833e0012005c19b000900260c98004800f113400840058042004c1d8800701ba008400a800b002e06740ca800900363cfc7928123000a0cbc1f080d91f09001600a80130a4e001200dc0150042002c00e802700fe000c022832f060a3e2200bc0171d7601e403e8f8d1fca3e4a00bc02700d201fc75a8fe51d6d001e00380450005001e010801500260004197802b005e149c4208007002e06045898f9b1b46006a017c02b008211aa015c02100260ec200bd13d002d009601292370055005e035801d034600bc00b8037008600e47c6402f809e3ea47d7802f1f45013e0278fa700e63e82027c02700fe3e7a024c041000500e601c8063008d00de023804b0091005e29d8036800f005c00340398072) (ReplayFast.packedGroup 2 0x42000400e80150016001c0018ced00aa008c5659141002601540018ced15960a9c66e800519d2053433f8009136d002e011803b000a0154001800b001a21ac0488af2801b000c503830500aa002c153804b0076000c7d180752155002e00190b68013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26520 : (runProg 6 (evenMask 217) (s26520,get4 s26520 0) p26520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h79 h80 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s26520 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1202,(R Z5328 u93 93),Z1202,Z1202⟩,⟨Z2246,Z5648,Z2246,Z2246⟩,⟨Z3375,(R Z6392 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z316 7),Z4901,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1438 84),(R Z5428 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2541 121),(R Z5728 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,Z6628,Z3614,Z3614⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z5011 u102 102) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1734,(R Z5502 u127 127),Z1734,Z1734⟩,⟨(R u126 Z2813 126),Z5796,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3841,(R Z7129 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5241,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1937,(R Z5581 u93 93),Z1937,Z1937⟩,⟨(R u57 Z3029 57),Z5980,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4571 u106 106),(R (R Z7733 u28 28) u95 95),(R Z4571 u106 106),(R Z4571 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4843,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1251 57),(R Z5353 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2262,(R Z5664 u106 106),Z2262,Z2262⟩,⟨Z3427,Z6466,Z3427,Z3427⟩⟩,⟨⟨Z443,Z4946,Z443,Z443⟩,⟨Z1555,(R Z5444 u106 106),Z1555,Z1555⟩,⟨(R u116 Z2602 116),(R Z5744 u102 102),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3654,(R Z6706 u111 111),Z3654,Z3654⟩⟩,⟨⟨Z811,Z5029,Z811,Z811⟩,⟨Z1793,(R (R Z5520 u93 93) u127 127),Z1793,Z1793⟩,⟨(R (R Z2872 u103 103) u127 127),Z5817,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z3884,(R (R (R Z7248 u28 28) u75 75) u95 95),Z3884,Z3884⟩⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5259 u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2044,(R (R Z5598 u102 102) u106 106),Z2044,Z2044⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6028,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4745,(R Z7771 u95 95),Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4861 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1336,(R Z5375 u106 106),Z1336,Z1336⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5688,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3501,(R Z6518 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z483,(R Z4965 u127 127),Z483,Z483⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5463 u102 102) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2694 116),(R (R Z5760 u106 106) u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3716,(R Z6851 u95 95),Z3716,Z3716⟩⟩,⟨⟨Z873,Z5196,Z873,Z873⟩,⟨Z1829,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1829,Z1829⟩,⟨(R u116 Z2921 116),Z5844,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨(R Z4275 u106 106),(R Z7531 u95 95),(R Z4275 u106 106),(R Z4275 u106 106)⟩⟩,⟨⟨Z1077,Z5278,Z1077,Z1077⟩,⟨(R u57 Z2102 57),(R Z5614 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3229,(R Z6188 u75 75),Z3229,Z3229⟩,⟨Z4784,(R (R Z7827 u108 108) u111 111),Z4784,Z4784⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4882 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1392 u75 75) u95 95),(R Z5402 u127 127),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨Z2454,(R (R Z5712 u102 102) u106 106),Z2454,Z2454⟩,⟨Z3566,(R Z6568 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z550,(R Z4991 u102 102),Z550,Z550⟩,⟨(R u65 Z1698 65),Z5482,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,(R Z5776 u106 106),Z2735,Z2735⟩,⟨Z3787,(R Z6897 u108 108),Z3787,Z3787⟩⟩,⟨⟨(R u84 Z903 84),(R Z5221 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,(R Z5562 u93 93),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z5864,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4429 u106 106),(R Z7604 u95 95),(R Z4429 u106 106),(R Z4429 u106 106)⟩⟩,⟨⟨Z1128,Z5305,Z1128,Z1128⟩,⟨Z2189,Z5632,Z2189,Z2189⟩,⟨Z3321,(R Z6264 u77 77),Z3321,Z3321⟩,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1207 u20 20),(R (R Z5339 u93 93) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2250,(R Z5652 u127 127),Z2250,Z2250⟩,⟨Z3384,(R Z6410 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z338 7),Z4922,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5432 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z5732 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z6642 u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z692 80),(R Z5015 u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1761 u102 102),(R Z5508 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2826,(R Z5801 u127 127),Z2826,Z2826⟩,⟨Z3860,(R Z7136 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5245,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1986 7),(R (R Z5585 u93 93) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z5992 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4649,(R Z7741 u28 28),Z4649,Z4649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4848 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1276 121),(R (R Z5363 u102 102) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z5668 u106 106),Z2295,Z2295⟩,⟨Z3441,(R Z6480 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z452,Z4950,Z452,Z452⟩,⟨Z1562,Z5449,Z1562,Z1562⟩,⟨Z2632,(R Z5748 u102 102),Z2632,Z2632⟩,⟨Z3670,(R (R Z6754 u28 28) u75 75),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z823 1),Z5034,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5527 u93 93),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z5825,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨(R Z4011 u106 106),(R (R Z7274 u75 75) u108 108),(R Z4011 u106 106),(R Z4011 u106 106)⟩⟩,⟨⟨Z1032,(R Z5263 u102 102),Z1032,Z1032⟩,⟨Z2054,(R Z5602 u102 102),Z2054,Z2054⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6056,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨Z4749,(R (R Z7778 u95 95) u108 108),Z4749,Z4749⟩⟩⟩,⟨⟨⟨Z87,(R Z4865 u106 106),Z87,Z87⟩,⟨Z1340,(R Z5379 u106 106),Z1340,Z1340⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5696,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3517,(R (R Z6534 u28 28) u95 95),Z3517,Z3517⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4969 u93 93) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1654 u95 95),(R Z5467 u106 106),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5764 u106 106),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3754,Z6858,Z3754,Z3754⟩⟩,⟨⟨Z884,Z5205,Z884,Z884⟩,⟨(R Z1839 u52 52),(R (R Z5545 u93 93) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2939 57),Z5850,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4325 u102 102),(R Z7542 u108 108),(R Z4325 u102 102),(R Z4325 u102 102)⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5286,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z5619,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6204 u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4789 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4888 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1423,(R Z5411 u127 127),Z1423,Z1423⟩,⟨(R u80 Z2500 80),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3575,(R Z6580 u95 95),Z3575,Z3575⟩⟩,⟨⟨(R Z570 u28 28),Z4998,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1704 65),Z5488,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5780 u106 106),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3805,(R Z6988 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z907,(R (R Z5225 u93 93) u106 106),Z907,Z907⟩,⟨Z1895,(R Z5568 u93 93),Z1895,Z1895⟩,⟨(R u121 Z2961 121),(R Z5868 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4457,(R (R Z7656 u95 95) u108 108),Z4457,Z4457⟩⟩,⟨⟨(R u7 Z1139 7),(R Z5312 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,Z5636,Z2202,Z2202⟩,⟨Z3327,(R (R Z6280 u77 77) u108 108),Z3327,Z3327⟩,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4834,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1226 84),Z5343,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,(R Z5656 u102 102),Z2254,Z2254⟩,⟨Z3390,Z6422,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),Z4934,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1539 126),Z5436,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2560,(R Z5736 u102 102),Z2560,Z2560⟩,⟨Z3635,Z6656,Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u79 Z790 79) 80),(R Z5019 u106 106),(R u80 (R u79 Z790 79) 80),(R u80 (R u79 Z790 79) 80)⟩,⟨Z1765,(R Z5512 u93 93),Z1765,Z1765⟩,⟨Z2833,Z5808,Z2833,Z2833⟩,⟨Z3864,(R Z7154 u108 108),Z3864,Z3864⟩⟩,⟨⟨(R u84 Z1004 84),Z5249,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1993 7),Z5589,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6002,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4736,(R Z7749 u28 28),Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4853 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1296,(R Z5367 u102 102),Z1296,Z1296⟩,⟨(R u46 Z2304 46),Z5673,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3447,(R Z6494 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z457,Z4954,Z457,Z457⟩,⟨(R Z1577 u15 15),(R Z5455 u102 102),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u116 Z2642 116),(R (R Z5752 u102 102) u127 127),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3696,(R Z6830 u95 95),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),Z5043,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5533 u93 93) u102 102),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5834 u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4081 u106 106),(R (R (R Z7366 u77 77) u95 95) u108 108),(R Z4081 u106 106),(R Z4081 u106 106)⟩⟩,⟨⟨Z1049,(R Z5269 u106 106),Z1049,Z1049⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5606 u102 102),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3199 126),Z6118,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4770 u93 93),(R Z7790 u95 95),(R Z4770 u93 93),(R Z4770 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4869,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1361,Z5383,Z1361,Z1361⟩,⟨Z2402,Z5702,Z2402,Z2402⟩,⟨Z3524,(R Z6546 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z503,(R Z4980 u102 102),Z503,Z503⟩,⟨(R u1 Z1668 1),(R Z5471 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5768 u106 106),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3775,(R Z6874 u108 108),Z3775,Z3775⟩⟩,⟨⟨(R Z890 u20 20),Z5210,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u116 Z1850 116),(R (R Z5549 u93 93) u106 106),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2947 57),(R Z5856 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4359,(R Z7590 u28 28),Z4359,Z4359⟩⟩,⟨⟨Z1110,Z5292,Z1110,Z1110⟩,⟨Z2140,Z5623,Z2140,Z2140⟩,⟨(R u126 Z3303 126),(R (R Z6224 u75 75) u111 111),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4795⟩⟩,⟨⟨⟨Z270,(R Z4893 u127 127),Z270,Z270⟩,⟨(R u84 Z1428 84),(R (R Z5420 u93 93) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2512 57),(R Z5720 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R (R Z6590 u95 95) u111 111),Z3593,Z3593⟩⟩,⟨⟨(R u80 Z584 80),(R Z5003 u102 102),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1715,(R Z5493 u127 127),Z1715,Z1715⟩,⟨Z2767,(R Z5784 u106 106),Z2767,Z2767⟩,⟨Z3827,(R Z7012 u108 108),Z3827,Z3827⟩⟩,⟨⟨Z932,(R Z5230 u93 93),Z932,Z932⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R Z5573 u93 93),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5954,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4527 u102 102),(R (R Z7688 u28 28) u95 95),(R Z4527 u102 102),(R Z4527 u102 102)⟩⟩,⟨⟨(R u7 Z1146 7),(R Z5316 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),Z5640,(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,⟨Z3339,Z6356,Z3339,Z3339⟩,(R (R Z4815 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4838 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),Z5348,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,(R Z5660 u102 102),Z2258,Z2258⟩,⟨Z3417,Z6448,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z421 65),(R Z4942 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1545 126),Z5440,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5740 u102 102),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3645,Z6672,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z797 80),Z5023,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1788,(R Z5516 u93 93),Z1788,Z1788⟩,⟨Z2838,Z5812,Z2838,Z2838⟩,⟨Z3880,(R (R Z7211 u75 75) u108 108),Z3880,Z3880⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5255,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2030,Z5593,Z2030,Z2030⟩,⟨(R Z3069 u127 127),(R Z6016 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R Z4740 u102 102),(R Z7762 u28 28),(R Z4740 u102 102),(R Z4740 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4857 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5371 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),Z5678,(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,⟨Z3493,Z6502,Z3493,Z3493⟩⟩,⟨⟨Z469,Z4960,Z469,Z469⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5459 u102 102),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u116 Z2649 116),(R Z5756 u106 106),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3708,(R Z6843 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z859,(R Z5053 u127 127),Z859,Z859⟩,⟨Z1822,(R (R Z5537 u93 93) u102 102),Z1822,Z1822⟩,⟨(R u116 Z2911 116),Z5839,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R Z4213 u106 106),(R Z7508 u108 108),(R Z4213 u106 106),(R Z4213 u106 106)⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5273 u106 106),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨(R u57 Z2089 57),(R Z5610 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z6138,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4778,(R Z7808 u108 108),Z4778,Z4778⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4873,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1388 u75 75) u95 95),Z5390,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨Z2418,(R (R Z5708 u102 102) u106 106),Z2418,Z2418⟩,⟨Z3547,(R (R Z6556 u28 28) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z518 u15 15),Z4987,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u65 Z1689 65),Z5478,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5772 u106 106),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3782,Z6888,Z3782,Z3782⟩⟩,⟨⟨Z895,Z5217,Z895,Z895⟩,⟨Z1857,(R Z5556 u93 93),Z1857,Z1857⟩,⟨(R u121 Z2952 121),Z5860,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4381 u93 93) u106 106),(R (R Z7594 u28 28) u111 111),(R (R Z4381 u93 93) u106 106),(R (R Z4381 u93 93) u106 106)⟩⟩,⟨⟨Z1123,Z5300,Z1123,Z1123⟩,⟨(R u46 Z2149 46),Z5628,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3315 u127 127),(R Z6248 u77 77),(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4897 u127 127),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u84 Z1434 84),(R Z5424 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2522 57),(R (R Z5724 u102 102) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3609,Z6610,Z3609,Z3609⟩⟩,⟨⟨(R Z621 u15 15),(R Z5007 u102 102),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1724,Z5497,Z1724,Z1724⟩,⟨(R u126 Z2800 126),(R (R Z5788 u106 106) u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3832,(R (R Z7049 u75 75) u108 108),Z3832,Z3832⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5234 u93 93) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,(R Z5577 u93 93),Z1928,Z1928⟩,⟨(R u57 Z3019 57),(R Z5968 u77 77),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4553 u106 106),(R Z7698 u95 95),(R Z4553 u106 106),(R Z4553 u106 106)⟩⟩,⟨⟨Z1186,Z5321,Z1186,Z1186⟩,⟨(R (R Z2241 u75 75) u111 111),Z5644,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3353,(R Z6368 u95 95),Z3353,Z3353⟩,(R Z4822 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4827 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1203 u20 20),(R (R Z5329 u93 93) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2247,(R Z5649 u127 127),Z2247,Z2247⟩,⟨Z3378,Z6400,Z3378,Z3378⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4902 u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1443,(R Z5429 u93 93),Z1443,Z1443⟩,⟨(R u121 Z2542 121),(R Z5729 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z6630,Z3615,Z3615⟩⟩,⟨⟨(R u46 Z661 46),(R Z5012 u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1737,(R Z5505 u127 127),Z1737,Z1737⟩,⟨(R u126 Z2816 126),Z5798,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,(R Z7130 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u84 Z997 84),Z5242,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u46 Z1939 46),(R Z5582 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3030 57),Z5986,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4579 u106 106),(R (R Z7736 u28 28) u95 95),(R Z4579 u106 106),(R Z4579 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4845,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1265 121),Z5356,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2264,(R Z5665 u106 106),Z2264,Z2264⟩,⟨Z3428,Z6468,Z3428,Z3428⟩⟩,⟨⟨Z446,Z4947,Z446,Z446⟩,⟨Z1557,Z5446,Z1557,Z1557⟩,⟨Z2611,(R Z5745 u102 102),Z2611,Z2611⟩,⟨Z3656,(R Z6708 u111 111),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z814 1),Z5031,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R (R Z5521 u93 93) u102 102),Z1794,Z1794⟩,⟨(R (R Z2874 u87 87) u103 103),Z5819,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3886,(R (R Z7252 u28 28) u75 75),Z3886,Z3886⟩⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5260 u102 102),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2047,(R Z5599 u102 102),Z2047,Z2047⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6036 u75 75),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4746,(R (R Z7772 u95 95) u108 108),Z4746,Z4746⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4862 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1337,(R Z5376 u106 106),Z1337,Z1337⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5690,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3503,(R Z6522 u111 111),Z3503,Z3503⟩⟩,⟨⟨(R Z488 u106 106),(R Z4966 u93 93),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u80 Z1646 80),(R Z5464 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2695 116),(R Z5761 u106 106),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3725,(R (R Z6852 u95 95) u108 108),Z3725,Z3725⟩⟩,⟨⟨Z881,(R Z5197 u102 102),Z881,Z881⟩,⟨Z1831,(R (R Z5542 u93 93) u106 106),Z1831,Z1831⟩,⟨(R u116 Z2923 116),(R Z5846 u127 127),(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R Z4311 u127 127),(R (R Z7535 u95 95) u108 108),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩,⟨⟨Z1079,Z5283,Z1079,Z1079⟩,⟨Z2105,(R Z5615 u106 106),Z2105,Z2105⟩,⟨Z3230,(R Z6192 u75 75),Z3230,Z3230⟩,⟨Z4786,(R (R Z7837 u108 108) u111 111),Z4786,Z4786⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4883,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1393 u75 75) u95 95),Z5405,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u46 Z2455 46),(R (R Z5713 u102 102) u106 106),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3568,(R Z6570 u95 95),Z3568,Z3568⟩⟩,⟨⟨Z555,(R Z4992 u106 106),Z555,Z555⟩,⟨(R u65 Z1700 65),Z5484,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5777 u106 106),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3789,(R Z6955 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u84 Z904 84),(R Z5222 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1874,(R Z5563 u93 93),Z1874,Z1874⟩,⟨(R u121 Z2957 121),(R Z5865 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4431 u106 106),(R Z7608 u108 108),(R Z4431 u106 106),(R Z4431 u106 106)⟩⟩,⟨⟨(R u7 Z1132 7),(R Z5306 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z5633,Z2194,Z2194⟩,⟨Z3323,(R Z6268 u77 77),Z3323,Z3323⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4831,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1219 84),Z5340,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2251,(R (R Z5653 u102 102) u106 106),Z2251,Z2251⟩,⟨Z3385,(R Z6412 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z340 7),(R Z4926 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5433 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),(R Z5733 u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,(R Z6644 u111 111),Z3620,Z3620⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R Z5016 u106 106),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R Z1762 u106 106),(R Z5509 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2827,Z5802,Z2827,Z2827⟩,⟨Z3861,(R Z7137 u95 95),Z3861,Z3861⟩⟩,⟨⟨(R u84 Z1001 84),(R Z5246 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1987 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z5994 u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4651,(R Z7743 u28 28),Z4651,Z4651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4849 u102 102) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1277 121),(R Z5364 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2299 46),(R Z5669 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3443,(R Z6482 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z453,(R Z4951 u127 127),Z453,Z453⟩,⟨Z1566,Z5451,Z1566,Z1566⟩,⟨(R Z2634 u52 52),(R (R Z5749 u102 102) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3689,(R (R Z6760 u75 75) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z827 1),(R Z5035 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5528 u93 93),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2878,(R Z5827 u127 127),Z2878,Z2878⟩,⟨(R Z4065 u93 93),(R (R Z7289 u75 75) u108 108),(R Z4065 u93 93),(R Z4065 u93 93)⟩⟩,⟨⟨Z1044,(R Z5266 u102 102),Z1044,Z1044⟩,⟨Z2073,(R Z5603 u102 102),Z2073,Z2073⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6058,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4750 u127 127),(R Z7781 u95 95),(R Z4750 u127 127),(R Z4750 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4866 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1341,(R Z5380 u106 106),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5698,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3519,(R (R Z6536 u28 28) u95 95),Z3519,Z3519⟩⟩,⟨⟨(R Z492 u106 106),(R Z4971 u93 93),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1659,(R Z5468 u106 106),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5765 u106 106),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3756,(R Z6859 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R Z885 u20 20),(R Z5207 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1843 u52 52),(R (R Z5546 u93 93) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2941 57),(R Z5851 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4327 u102 102),(R Z7578 u28 28),(R Z4327 u102 102),(R Z4327 u102 102)⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5287,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z5620,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6208 u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4790⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4889,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1424,(R Z5416 u127 127),Z1424,Z1424⟩,⟨(R (R (R Z2501 u108 108) u110 110) u111 111),(R Z5717 u102 102),(R (R (R Z2501 u108 108) u110 110) u111 111),(R (R (R Z2501 u108 108) u110 110) u111 111)⟩,⟨Z3579,(R Z6584 u95 95),Z3579,Z3579⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z5000,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1706,Z5489,Z1706,Z1706⟩,⟨Z2757,(R Z5781 u106 106),Z2757,Z2757⟩,⟨Z3806,(R (R Z6997 u28 28) u108 108),Z3806,Z3806⟩⟩,⟨⟨Z908,(R Z5227 u93 93),Z908,Z908⟩,⟨Z1914,(R Z5569 u93 93),Z1914,Z1914⟩,⟨(R u121 Z2962 121),Z5869,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4459,(R Z7663 u108 108),Z4459,Z4459⟩⟩,⟨⟨(R u7 Z1141 7),(R Z5313 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z5637 u127 127),Z2207,Z2207⟩,⟨Z3333,(R (R Z6284 u77 77) u111 111),Z3333,Z3333⟩,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5344,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2255,(R Z5657 u102 102),Z2255,Z2255⟩,⟨Z3412,Z6424,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),Z4937,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),Z5437,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2570,(R (R Z5737 u102 102) u127 127),Z2570,Z2570⟩,⟨Z3641,(R Z6660 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u80 (R u79 Z791 79) 80),(R (R Z5020 u106 106) u127 127),(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,⟨Z1773,(R Z5513 u93 93),Z1773,Z1773⟩,⟨Z2834,Z5809,Z2834,Z2834⟩,⟨Z3866,(R Z7159 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5250,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1995 7),Z5590,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),Z6008,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4737 u93 93),(R (R Z7750 u28 28) u108 108),(R Z4737 u93 93),(R Z4737 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4854 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5368 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2308,Z5674,Z2308,Z2308⟩,⟨Z3488,(R Z6496 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z459,(R Z4955 u102 102),Z459,Z459⟩,⟨(R Z1578 u15 15),(R Z5456 u102 102),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u116 Z2645 116),(R Z5753 u106 106),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3699,(R (R Z6839 u28 28) u95 95),Z3699,Z3699⟩⟩,⟨⟨(R u65 Z849 65),(R Z5046 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R (R Z5534 u93 93) u102 102),Z1818,Z1818⟩,⟨(R (R Z2902 u54 54) u64 64),Z5835,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4111,(R (R (R Z7392 u77 77) u108 108) u111 111),Z4111,Z4111⟩⟩,⟨⟨Z1056,(R Z5270 u106 106),Z1056,Z1056⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R Z5607 u102 102) u127 127),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3200 126),Z6124,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨Z4772,(R (R Z7793 u95 95) u108 108),Z4772,Z4772⟩⟩⟩,⟨⟨⟨Z141,Z4870,Z141,Z141⟩,⟨(R Z1363 u28 28),Z5384,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,Z5703,Z2404,Z2404⟩,⟨Z3528,(R Z6548 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z514 u15 15),(R Z4981 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u1 Z1672 1),(R (R Z5472 u106 106) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5769 u106 106),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3776,(R Z6884 u75 75),Z3776,Z3776⟩⟩,⟨⟨(R u84 Z891 84),(R Z5211 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1851,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1851,Z1851⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5857,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4369 u93 93),(R Z7591 u28 28),(R Z4369 u93 93),(R Z4369 u93 93)⟩⟩,⟨⟨Z1114,Z5295,Z1114,Z1114⟩,⟨(R u46 Z2141 46),(R Z5624 u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3304 126),(R Z6232 u75 75),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4796⟩⟩,⟨⟨⟨Z290,Z4894,Z290,Z290⟩,⟨(R u84 Z1429 84),(R (R Z5421 u93 93) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2515 57),(R Z5721 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3594,(R (R Z6592 u95 95) u111 111),Z3594,Z3594⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5004 u102 102),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1718,Z5494,Z1718,Z1718⟩,⟨Z2769,(R (R Z5785 u106 106) u127 127),Z2769,Z2769⟩,⟨Z3828,(R (R Z7031 u108 108) u111 111),Z3828,Z3828⟩⟩,⟨⟨Z935,(R Z5231 u93 93),Z935,Z935⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5574 u93 93),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5958,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4535 u102 102),(R Z7692 u28 28),(R Z4535 u102 102),(R Z4535 u102 102)⟩⟩,⟨⟨(R u7 Z1148 7),(R Z5317 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),Z5641,(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,⟨Z3341,Z6360,Z3341,Z3341⟩,(R (R Z4816 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4839 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1245 57),Z5349,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R Z5661 u102 102),Z2259,Z2259⟩,⟨Z3422,Z6452,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),Z4943,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),Z5441,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5741 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,(R Z6680 u111 111),Z3647,Z3647⟩⟩,⟨⟨(R u80 Z800 80),Z5025,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1789,(R Z5517 u93 93),Z1789,Z1789⟩,⟨Z2839,Z5814,Z2839,Z2839⟩,⟨Z3881,(R (R Z7217 u28 28) u75 75),Z3881,Z3881⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5256,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2033,Z5595,Z2033,Z2033⟩,⟨Z3071,(R Z6018 u111 111),Z3071,Z3071⟩,⟨(R Z4741 u106 106),(R (R (R Z7763 u28 28) u108 108) u111 111),(R Z4741 u106 106),(R Z4741 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4858 u102 102) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1317,(R (R Z5372 u102 102) u127 127),Z1317,Z1317⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),(R Z5679 u127 127),(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,⟨Z3495,Z6506,Z3495,Z3495⟩⟩,⟨⟨Z472,Z4961,Z472,Z472⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5460 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z5757 u106 106),Z2658,Z2658⟩,⟨Z3712,(R (R Z6844 u28 28) u108 108),Z3712,Z3712⟩⟩,⟨⟨Z864,(R Z5055 u127 127),Z864,Z864⟩,⟨Z1823,(R (R Z5538 u93 93) u102 102),Z1823,Z1823⟩,⟨Z2914,Z5840,Z2914,Z2914⟩,⟨(R Z4249 u127 127),(R Z7518 u108 108),(R Z4249 u127 127),(R Z4249 u127 127)⟩⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z5274 u106 106),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u57 Z2097 57),(R Z5611 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),(R Z6160 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4779,Z7811,Z4779,Z4779⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4874,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1389 u95 95),Z5395,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2423 u15 15),(R (R Z5709 u102 102) u106 106),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3550,(R (R Z6558 u28 28) u111 111),Z3550,Z3550⟩⟩,⟨⟨(R Z519 u15 15),Z4988,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u65 Z1692 65),Z5479,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z5773 u106 106) u127 127),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3783,Z6890,Z3783,Z3783⟩⟩,⟨⟨Z899,Z5218,Z899,Z899⟩,⟨(R u116 Z1860 116),(R (R Z5558 u93 93) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2953 121),(R Z5861 u127 127),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4383 u93 93) u106 106),(R Z7596 u28 28),(R (R Z4383 u93 93) u106 106),(R (R Z4383 u93 93) u106 106)⟩⟩,⟨⟨Z1124,Z5301,Z1124,Z1124⟩,⟨Z2151,Z5629,Z2151,Z2151⟩,⟨Z3317,(R Z6252 u77 77),Z3317,Z3317⟩,Z4800⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4898,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u84 Z1435 84),(R Z5425 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2524 57),(R Z5725 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3610,(R Z6614 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R Z625 u15 15),(R Z5008 u102 102),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1726,(R Z5498 u127 127),Z1726,Z1726⟩,⟨(R u126 Z2803 126),Z5792,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3833,(R (R Z7064 u77 77) u108 108),Z3833,Z3833⟩⟩,⟨⟨(R Z942 u20 20),Z5235,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u46 Z1929 46),(R Z5578 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3020 57),Z5974,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4555 u106 106),(R (R Z7701 u95 95) u108 108),(R Z4555 u106 106),(R Z4555 u106 106)⟩⟩,⟨⟨Z1191,Z5324,Z1191,Z1191⟩,⟨Z2243,Z5645,Z2243,Z2243⟩,⟨Z3355,Z6370,Z3355,Z3355⟩,(R Z4823 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4828 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1205 u20 20),(R (R Z5330 u93 93) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2248,Z5650,Z2248,Z2248⟩,⟨Z3380,Z6404,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z335 7),(R Z4903 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1458,(R (R Z5430 u93 93) u127 127),Z1458,Z1458⟩,⟨(R u121 Z2544 121),(R Z5730 u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3616,Z6636,Z3616,Z3616⟩⟩,⟨⟨(R u46 Z670 46),(R Z5013 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5506,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2821 u102 102),Z5799,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3858,(R Z7132 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u84 Z998 84),Z5243,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1981 7),(R (R Z5583 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z5988,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4583 u106 106),(R (R (R Z7737 u28 28) u95 95) u108 108),(R Z4583 u106 106),(R Z4583 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4846,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1270 121),Z5358,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2266,(R Z5666 u106 106),Z2266,Z2266⟩,⟨Z3430,Z6472,Z3430,Z3430⟩⟩,⟨⟨Z450,Z4948,Z450,Z450⟩,⟨Z1558,Z5447,Z1558,Z1558⟩,⟨Z2613,(R (R Z5746 u102 102) u127 127),Z2613,Z2613⟩,⟨Z3663,Z6713,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),Z5032,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,(R (R Z5522 u93 93) u106 106),Z1799,Z1799⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z5820,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨(R Z4005 u102 102),(R (R (R Z7253 u28 28) u75 75) u108 108),(R Z4005 u102 102),(R Z4005 u102 102)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5261 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2052,(R Z5600 u102 102),Z2052,Z2052⟩,⟨(R u116 Z3106 116),Z6048,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨Z4747,(R Z7775 u95 95),Z4747,Z4747⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4863 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1338,(R Z5377 u106 106),Z1338,Z1338⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5691,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3505,(R Z6524 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R Z489 u106 106),(R Z4967 u93 93),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u80 Z1649 80),(R Z5465 u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5762 u106 106),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3729,(R Z6855 u95 95),Z3729,Z3729⟩⟩,⟨⟨Z882,(R Z5198 u106 106),Z882,Z882⟩,⟨Z1833,(R (R Z5543 u93 93) u106 106),Z1833,Z1833⟩,⟨Z2924,Z5847,Z2924,Z2924⟩,⟨Z4317,(R Z7538 u95 95),Z4317,Z4317⟩⟩,⟨⟨Z1082,(R Z5284 u127 127),Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R (R Z5616 u106 106) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3231,(R (R Z6194 u28 28) u75 75),Z3231,Z3231⟩,⟨Z4787,(R Z7839 u108 108),Z4787,Z4787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4885,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1421,(R Z5407 u127 127),Z1421,Z1421⟩,⟨(R u46 Z2456 46),(R (R Z5714 u102 102) u106 106),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3570,(R Z6574 u95 95),Z3570,Z3570⟩⟩,⟨⟨Z561,Z4994,Z561,Z561⟩,⟨(R u65 Z1701 65),Z5485,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5778 u106 106) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3801,(R Z6961 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u84 Z905 84),(R Z5223 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1879,(R (R Z5565 u93 93) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2959 121),Z5866,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4433,(R Z7639 u108 108),Z4433,Z4433⟩⟩,⟨⟨(R u7 Z1135 7),(R Z5309 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z5634,Z2196,Z2196⟩,⟨Z3325,(R Z6272 u77 77),Z3325,Z3325⟩,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4832,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1221 84),(R Z5341 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2252,(R Z5654 u102 102),Z2252,Z2252⟩,⟨Z3386,(R Z6416 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z341 7),(R Z4927 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5434,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R Z5734 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3632,Z6650,Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z5017 u106 106),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5510 u93 93) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2828,Z5804,Z2828,Z2828⟩,⟨Z3862,(R (R Z7141 u95 95) u108 108),Z3862,Z3862⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5247 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),(R Z5587 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z5996 u95 95),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4734,(R (R Z7744 u28 28) u108 108),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4850 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1282 u93 93),(R Z5365 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2300 46),(R Z5670 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3445,(R Z6484 u111 111),Z3445,Z3445⟩⟩,⟨⟨Z454,(R Z4952 u93 93),Z454,Z454⟩,⟨Z1571,(R Z5453 u127 127),Z1571,Z1571⟩,⟨(R Z2635 u52 52),(R Z5750 u102 102),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3690,(R Z6802 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z828 1),Z5036,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u67 67),(R (R Z5531 u93 93) u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2888,(R Z5831 u127 127),Z2888,Z2888⟩,⟨(R Z4067 u93 93),(R (R Z7322 u28 28) u77 77),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z1046,(R (R Z5267 u102 102) u127 127),Z1046,Z1046⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5604 u102 102),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 Z3195 126),(R Z6068 u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨Z4768,(R (R Z7783 u95 95) u108 108),Z4768,Z4768⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4867 u106 106) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1355,(R (R Z5381 u106 106) u127 127),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5699,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3521,(R Z6538 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z496,(R Z4975 u93 93),Z496,Z496⟩,⟨(R u1 Z1663 1),(R Z5469 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5766 u106 106),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3757,Z6864,Z3757,Z3757⟩⟩,⟨⟨(R Z886 u20 20),(R Z5208 u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u116 Z1847 116),(R (R Z5547 u93 93) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2945 57),Z5853,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4329 u106 106),(R Z7579 u95 95),(R Z4329 u106 106),(R Z4329 u106 106)⟩⟩,⟨⟨Z1103,Z5289,Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z5621,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3301 126),(R Z6212 u75 75),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4793⟩⟩,⟨⟨⟨Z268,Z4890,Z268,Z268⟩,⟨(R u84 Z1425 84),(R Z5418 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2507,(R Z5718 u102 102),Z2507,Z2507⟩,⟨Z3589,(R (R Z6586 u95 95) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5001 u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1712,Z5490,Z1712,Z1712⟩,⟨Z2761,(R (R Z5782 u106 106) u127 127),Z2761,Z2761⟩,⟨Z3823,(R Z7001 u95 95),Z3823,Z3823⟩⟩,⟨⟨Z910,(R Z5228 u93 93),Z910,Z910⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R Z5571 u93 93) u127 127),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2963 121),(R Z5871 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4513 u102 102) u106 106),(R (R Z7682 u108 108) u111 111),(R (R Z4513 u102 102) u106 106),(R (R Z4513 u102 102) u106 106)⟩⟩,⟨⟨(R u7 Z1143 7),Z5314,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2213,Z5638,Z2213,Z2213⟩,⟨Z3335,(R Z6292 u77 77),Z3335,Z3335⟩,(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4836,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,Z5346,Z1235,Z1235⟩,⟨Z2256,(R Z5658 u102 102),Z2256,Z2256⟩,⟨Z3413,Z6428,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z396 1),Z4940,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1542 126),Z5438,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5738 u102 102),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3642,(R Z6662 u111 111),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u79 Z794 79) 80),Z5021,(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z1782,(R Z5514 u93 93),Z1782,Z1782⟩,⟨Z2836,(R Z5810 u127 127),Z2836,Z2836⟩,⟨Z3868,(R (R Z7167 u108 108) u111 111),Z3868,Z3868⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5251,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1996 7),Z5591,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6010,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4738,(R (R Z7755 u28 28) u108 108),Z4738,Z4738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4855 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5369 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z5676,Z2310,Z2310⟩,⟨Z3489,(R Z6498 u95 95),Z3489,Z3489⟩⟩,⟨⟨Z462,(R Z4956 u106 106),Z462,Z462⟩,⟨(R Z1579 u15 15),(R Z5457 u102 102),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u116 Z2646 116),(R Z5754 u106 106),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3703,(R Z6840 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R u65 Z854 65),(R Z5050 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R Z5535 u93 93) u102 102),Z1819,Z1819⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5836 u127 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4119 u127 127),(R (R Z7394 u77 77) u108 108),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5271 u106 106),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2083,(R Z5608 u106 106),Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z6126,(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4774 u106 106),Z7798,(R Z4774 u106 106),(R Z4774 u106 106)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4871,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1364 u28 28),Z5388,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,(R Z5704 u127 127),Z2407,Z2407⟩,⟨Z3545,(R Z6550 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z515 u15 15),Z4982,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u1 Z1677 1),Z5475,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5770 u106 106),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3778,(R Z6885 u77 77),Z3778,Z3778⟩⟩,⟨⟨(R u84 Z892 84),(R Z5212 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 Z1854 116),(R Z5551 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2949 121),Z5858,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4377 u93 93) u102 102),(R Z7592 u28 28),(R (R Z4377 u93 93) u102 102),(R (R Z4377 u93 93) u102 102)⟩⟩,⟨⟨Z1118,Z5296,Z1118,Z1118⟩,⟨(R u46 Z2143 46),Z5625,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3305 126),(R Z6240 u77 77),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4797⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4895,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1430,(R Z5422 u93 93),Z1430,Z1430⟩,⟨(R u57 Z2518 57),(R Z5722 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,(R Z6600 u95 95),Z3596,Z3596⟩⟩,⟨⟨Z609,(R Z5005 u102 102),Z609,Z609⟩,⟨Z1720,Z5495,Z1720,Z1720⟩,⟨Z2770,(R Z5786 u106 106),Z2770,Z2770⟩,⟨Z3829,(R Z7033 u108 108),Z3829,Z3829⟩⟩,⟨⟨(R Z938 u20 20),(R Z5232 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,(R Z5575 u93 93),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5962 u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4547 u102 102),(R (R Z7693 u28 28) u108 108),(R Z4547 u102 102),(R Z4547 u102 102)⟩⟩,⟨⟨(R u7 Z1149 7),Z5318,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z5642 u127 127),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3351,(R Z6362 u28 28),Z3351,Z3351⟩,(R Z4817 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4840,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1248 57),(R Z5351 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,(R (R Z5662 u102 102) u127 127),Z2260,Z2260⟩,⟨Z3424,(R Z6456 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z440,Z4944,Z440,Z440⟩,⟨(R Z1547 u93 93),(R Z5442 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5742 u102 102) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R (R Z6692 u108 108) u111 111),Z3649,Z3649⟩⟩,⟨⟨(R u80 Z803 80),Z5027,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1790,(R Z5518 u93 93),Z1790,Z1790⟩,⟨Z2843,(R Z5815 u127 127),Z2843,Z2843⟩,⟨Z3882,(R (R Z7223 u75 75) u108 108),Z3882,Z3882⟩⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5257 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2041,Z5596,Z2041,Z2041⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6020 u111 111),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨Z4742,(R (R Z7765 u28 28) u108 108),Z4742,Z4742⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4859 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1326,(R Z5373 u106 106),Z1326,Z1326⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5686 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,Z6508,Z3498,Z3498⟩⟩,⟨⟨Z478,Z4962,Z478,Z478⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5461 u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z5758 u106 106),Z2665,Z2665⟩,⟨Z3713,(R Z6848 u95 95),Z3713,Z3713⟩⟩,⟨⟨Z869,(R Z5056 u127 127),Z869,Z869⟩,⟨Z1825,(R (R Z5539 u93 93) u102 102),Z1825,Z1825⟩,⟨(R u116 Z2916 116),(R Z5842 u127 127),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4271 u102 102),(R Z7526 u28 28),(R Z4271 u102 102),(R Z4271 u102 102)⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5275 u106 106),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R u57 Z2099 57),(R Z5612 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3208 126),(R (R Z6172 u75 75) u77 77),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨Z4782,(R Z7814 u108 108),Z4782,Z4782⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4875 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1390 u75 75) u95 95),(R Z5396 u127 127),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R Z2424 u15 15),(R (R Z5710 u102 102) u106 106),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3563,(R (R Z6560 u28 28) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z546,Z4989,Z546,Z546⟩,⟨(R u65 Z1694 65),(R Z5480 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2713 116),(R Z5774 u106 106),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3784,(R Z6891 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u84 Z901 84),Z5219,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 Z1863 116),(R Z5559 u93 93),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2954 121),(R Z5862 u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4419 u93 93) u127 127),(R Z7597 u95 95),(R (R Z4419 u93 93) u127 127),(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨Z1125,(R Z5302 u127 127),Z1125,Z1125⟩,⟨(R u46 Z2154 46),Z5630,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3318,(R (R Z6256 u28 28) u77 77),Z3318,Z3318⟩,(R Z4802 u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4899,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1436,(R Z5426 u93 93),Z1436,Z1436⟩,⟨(R u57 Z2525 57),(R Z5726 u102 102),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3611,(R Z6620 u111 111),Z3611,Z3611⟩⟩,⟨⟨Z652,(R Z5009 u102 102),Z652,Z652⟩,⟨Z1729,Z5500,Z1729,Z1729⟩,⟨(R u126 Z2807 126),Z5793,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3835,(R Z7097 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u84 Z945 84),(R Z5236 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,(R Z5579 u93 93),Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z5976,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4561 u106 106),(R Z7704 u95 95),(R Z4561 u106 106),(R Z4561 u106 106)⟩⟩,⟨⟨Z1197,(R Z5326 u127 127),Z1197,Z1197⟩,⟨Z2244,(R Z5646 u127 127),Z2244,Z2244⟩,⟨Z3357,Z6374,Z3357,Z3357⟩,(R Z4824 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1206,(R Z5337 u93 93),Z1206,Z1206⟩,⟨Z2249,(R Z5651 u127 127),Z2249,Z2249⟩,⟨Z3382,Z6408,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z337 7),Z4921,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z5431,Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R (R Z5731 u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,(R Z6638 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u80 Z689 80),(R Z5014 u106 106),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5507 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2825,Z5800,Z2825,Z2825⟩,⟨Z3859,(R (R Z7133 u28 28) u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u84 Z999 84),Z5244,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),(R Z5584 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z5990 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4587 u106 106) u127 127),(R (R Z7740 u28 28) u95 95),(R (R Z4587 u106 106) u127 127),(R (R Z4587 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1271 121),(R Z5362 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2267,(R Z5667 u106 106),Z2267,Z2267⟩,⟨Z3437,Z6476,Z3437,Z3437⟩⟩,⟨⟨Z451,Z4949,Z451,Z451⟩,⟨Z1560,Z5448,Z1560,Z1560⟩,⟨Z2626,(R Z5747 u102 102),Z2626,Z2626⟩,⟨Z3665,(R Z6738 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z819 1),Z5033,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1805,(R Z5525 u93 93),Z1805,Z1805⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z5824,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨(R Z4009 u106 106),(R (R (R Z7261 u75 75) u95 95) u108 108),(R Z4009 u106 106),(R Z4009 u106 106)⟩⟩,⟨⟨Z1023,(R Z5262 u102 102),Z1023,Z1023⟩,⟨Z2053,(R Z5601 u102 102),Z2053,Z2053⟩,⟨(R Z3120 u108 108),Z6052,(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨Z4748,(R Z7777 u95 95),Z4748,Z4748⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4864 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1339,(R Z5378 u106 106),Z1339,Z1339⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5692 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3506,Z6530,Z3506,Z3506⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4968 u93 93) u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u80 Z1652 80),(R Z5466 u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2698 116),(R Z5763 u106 106),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3752,Z6856,Z3752,Z3752⟩⟩,⟨⟨Z883,Z5203,Z883,Z883⟩,⟨Z1836,(R (R Z5544 u93 93) u106 106),Z1836,Z1836⟩,⟨Z2928,(R Z5849 u127 127),Z2928,Z2928⟩,⟨Z4319,Z7539,Z4319,Z4319⟩⟩,⟨⟨Z1088,Z5285,Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z5618,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6200 u75 75) u95 95),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R Z4788 u102 102),(R (R Z7850 u108 108) u111 111),(R Z4788 u102 102),(R Z4788 u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4887,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1422 84),Z5409,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2459,(R (R Z5715 u102 102) u106 106),Z2459,Z2459⟩,⟨Z3572,(R Z6576 u95 95),Z3572,Z3572⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4995,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1703 65),(R Z5487 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5779 u106 106),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3803,(R Z6978 u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5224 u93 93) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,(R Z5566 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R Z5867 u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4435,(R (R Z7648 u28 28) u108 108),Z4435,Z4435⟩⟩,⟨⟨(R u7 Z1137 7),(R Z5311 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z5635,Z2198,Z2198⟩,⟨Z3326,(R Z6276 u77 77),Z3326,Z3326⟩,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1223,(R Z5342 u106 106),Z1223,Z1223⟩,⟨Z2253,(R Z5655 u102 102),Z2253,Z2253⟩,⟨Z3388,Z6418,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z344 7),Z4931,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5435,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2556,(R Z5735 u102 102),Z2556,Z2556⟩,⟨Z3633,Z6652,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R Z5018 u106 106),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5511 u93 93) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2830,Z5807,Z2830,Z2830⟩,⟨Z3863,(R Z7144 u95 95),Z3863,Z3863⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5248 u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1992 7),(R Z5588 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),Z5998,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4735,(R Z7747 u28 28),Z4735,Z4735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4851 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1288,(R Z5366 u102 102),Z1288,Z1288⟩,⟨(R u46 Z2302 46),(R (R Z5671 u106 106) u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3446,Z6492,Z3446,Z3446⟩⟩,⟨⟨Z456,Z4953,Z456,Z456⟩,⟨(R Z1574 u15 15),(R (R Z5454 u102 102) u106 106),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2637 u52 52),(R (R Z5751 u102 102) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3691,(R Z6808 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z830 1),Z5039,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R (R Z5532 u93 93) u102 102) u106 106),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5832,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z4071,(R (R (R Z7358 u28 28) u77 77) u108 108),Z4071,Z4071⟩⟩,⟨⟨Z1047,(R Z5268 u106 106),Z1047,Z1047⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z5605 u102 102),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3197 126),(R Z6092 u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4769,(R (R Z7787 u95 95) u108 108),Z4769,Z4769⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z5382,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5701 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3522,(R Z6542 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z497,(R Z4976 u93 93),Z497,Z497⟩,⟨(R u1 Z1666 1),(R Z5470 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2704 116),(R (R Z5767 u106 106) u127 127),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3763,(R Z6865 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R Z887 u20 20),Z5209,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1848,(R (R Z5548 u93 93) u106 106),Z1848,Z1848⟩,⟨(R u57 Z2946 57),Z5854,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4331 u106 106),(R Z7589 u28 28),(R Z4331 u106 106),(R Z4331 u106 106)⟩⟩,⟨⟨Z1105,(R Z5291 u127 127),Z1105,Z1105⟩,⟨Z2138,Z5622,Z2138,Z2138⟩,⟨(R u126 Z3302 126),(R Z6216 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4794⟩⟩,⟨⟨⟨Z269,Z4891,Z269,Z269⟩,⟨Z1427,(R Z5419 u93 93),Z1427,Z1427⟩,⟨(R u57 Z2509 57),(R Z5719 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R (R Z6588 u95 95) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z5002 u102 102) u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1714,Z5491,Z1714,Z1714⟩,⟨Z2766,(R Z5783 u106 106),Z2766,Z2766⟩,⟨Z3826,(R (R Z7005 u95 95) u108 108),Z3826,Z3826⟩⟩,⟨⟨Z917,(R Z5229 u93 93),Z917,Z917⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R Z5572 u93 93),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2964 121),(R Z5872 u127 127),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4525 u102 102),(R Z7684 u108 108),(R Z4525 u102 102),(R Z4525 u102 102)⟩⟩,⟨⟨(R u7 Z1145 7),Z5315,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5639,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3337,Z6352,Z3337,Z3337⟩,(R Z4813 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4837 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),Z5347,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2257,(R Z5659 u102 102),Z2257,Z2257⟩,⟨Z3415,(R Z6440 u111 111),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z398 1),(R Z4941 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1544 126),Z5439,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5739 u102 102),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3644,(R Z6664 u111 111),Z3644,Z3644⟩⟩,⟨⟨(R u80 Z796 80),Z5022,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1787,(R Z5515 u93 93),Z1787,Z1787⟩,⟨Z2837,Z5811,Z2837,Z2837⟩,⟨Z3875,(R Z7169 u108 108),Z3875,Z3875⟩⟩,⟨⟨(R u84 Z1008 84),Z5253,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1997 7),Z5592,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),(R Z6014 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4739,(R (R Z7759 u28 28) u108 108),Z4739,Z4739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4856 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5370 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5677,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3491,(R Z6500 u95 95),Z3491,Z3491⟩⟩,⟨⟨Z464,Z4957,Z464,Z464⟩,⟨Z1606,(R Z5458 u102 102),Z1606,Z1606⟩,⟨(R u116 Z2647 116),(R Z5755 u106 106),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3706,(R Z6841 u28 28),Z3706,Z3706⟩⟩,⟨⟨(R u65 Z856 65),Z5051,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R Z5536 u93 93) u102 102),Z1820,Z1820⟩,⟨(R u116 Z2910 116),(R Z5837 u127 127),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4197 u93 93),(R Z7491 u28 28),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5272 u106 106),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2086 57),(R Z5609 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),(R Z6130 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨Z4775,(R Z7799 u108 108),Z4775,Z4775⟩⟩⟩,⟨⟨⟨Z163,Z4872,Z163,Z163⟩,⟨(R Z1365 u28 28),(R Z5389 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,(R Z5706 u127 127),Z2413,Z2413⟩,⟨Z3546,(R (R Z6554 u28 28) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z517,Z4983,Z517,Z517⟩,⟨(R u1 Z1678 1),Z5476,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5771 u106 106),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3780,Z6887,Z3780,Z3780⟩⟩,⟨⟨(R u84 Z894 84),Z5213,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u116 Z1856 116),(R Z5555 u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2951 121),(R Z5859 u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4379 u93 93) u102 102),(R (R Z7593 u28 28) u108 108),(R (R Z4379 u93 93) u102 102),(R (R Z4379 u93 93) u102 102)⟩⟩,⟨⟨Z1119,Z5298,Z1119,Z1119⟩,⟨(R u46 Z2147 46),Z5627,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3306 126),(R Z6244 u77 77),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4896,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u84 Z1431 84),(R Z5423 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2521 57),(R Z5723 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3606,Z6602,Z3606,Z3606⟩⟩,⟨⟨(R Z620 u15 15),(R Z5006 u102 102),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1723,Z5496,Z1723,Z1723⟩,⟨Z2771,(R (R Z5787 u106 106) u127 127),Z2771,Z2771⟩,⟨Z3830,(R (R Z7043 u28 28) u75 75),Z3830,Z3830⟩⟩,⟨⟨(R Z940 u20 20),(R Z5233 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u46 Z1926 46),(R (R Z5576 u93 93) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3018,(R Z5964 u75 75),Z3018,Z3018⟩,⟨(R (R Z4551 u102 102) u127 127),(R Z7697 u95 95),(R (R Z4551 u102 102) u127 127),(R (R Z4551 u102 102) u127 127)⟩⟩,⟨⟨Z1182,Z5319,Z1182,Z1182⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),Z5643,(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,⟨Z3352,(R Z6364 u28 28),Z3352,Z3352⟩,(R Z4820 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4842,Z35,Z35⟩,⟨(R u57 Z1250 57),(R Z5352 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2261,(R Z5663 u106 106),Z2261,Z2261⟩,⟨Z3425,(R Z6460 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z441,Z4945,Z441,Z441⟩,⟨Z1554,(R Z5443 u102 102),Z1554,Z1554⟩,⟨(R u116 Z2589 116),(R Z5743 u102 102),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3651,(R Z6700 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R Z5028 u127 127),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨Z1791,(R Z5519 u93 93),Z1791,Z1791⟩,⟨Z2852,(R Z5816 u127 127),Z2852,Z2852⟩,⟨Z3883,(R (R Z7244 u75 75) u108 108),Z3883,Z3883⟩⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5258 u102 102) u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2042,(R Z5597 u127 127),Z2042,Z2042⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6026,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4743,(R Z7769 u95 95),Z4743,Z4743⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4860 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1331,(R Z5374 u106 106),Z1331,Z1331⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5687,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3500,Z6512,Z3500,Z3500⟩⟩,⟨⟨Z480,Z4963,Z480,Z480⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5462 u102 102),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u116 Z2693 116),(R Z5759 u106 106),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3715,(R Z6849 u95 95),Z3715,Z3715⟩⟩,⟨⟨Z871,Z5193,Z871,Z871⟩,⟨Z1827,(R (R Z5540 u93 93) u102 102),Z1827,Z1827⟩,⟨Z2920,Z5843,Z2920,Z2920⟩,⟨(R Z4273 u106 106),(R (R Z7527 u28 28) u108 108),(R Z4273 u106 106),(R Z4273 u106 106)⟩⟩,⟨⟨Z1076,(R (R Z5276 u106 106) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2100 57),(R Z5613 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6184 u75 75),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,⟨(R Z4783 u127 127),(R Z7823 u108 108),(R Z4783 u127 127),(R Z4783 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4876,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1391 u75 75),Z5397,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2425 u15 15),(R (R Z5711 u102 102) u106 106),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3564,(R Z6566 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z548,(R Z4990 u127 127),Z548,Z548⟩,⟨(R u65 Z1695 65),Z5481,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,(R Z5775 u106 106),Z2719,Z2719⟩,⟨Z3786,(R Z6892 u95 95),Z3786,Z3786⟩⟩,⟨⟨(R u84 Z902 84),Z5220,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1866 u108 108),(R Z5560 u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2955 121),Z5863,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4427 u102 102),(R (R Z7601 u95 95) u108 108),(R Z4427 u102 102),(R Z4427 u102 102)⟩⟩,⟨⟨Z1127,Z5303,Z1127,Z1127⟩,⟨(R Z2160 u58 58),(R Z5631 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3319,(R (R Z6260 u77 77) u95 95),Z3319,Z3319⟩,(R Z4803 u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4900 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1437 84),(R Z5427 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2538 121),(R Z5727 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,Z6626,Z3613,Z3613⟩⟩,⟨⟨Z657,(R Z5010 u102 102),Z657,Z657⟩,⟨Z1732,Z5501,Z1732,Z1732⟩,⟨(R u126 Z2809 126),(R Z5795 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3839,(R (R Z7128 u28 28) u95 95),Z3839,Z3839⟩⟩,⟨⟨(R u84 Z952 84),(R Z5237 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 Z1935 46),(R (R Z5580 u93 93) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3022 57),Z5978,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4563 u106 106),(R Z7708 u108 108),(R Z4563 u106 106),(R Z4563 u106 106)⟩⟩,⟨⟨Z1198,(R Z5327 u93 93),Z1198,Z1198⟩,⟨Z2245,Z5647,Z2245,Z2245⟩,⟨Z3373,(R Z6390 u111 111),Z3373,Z3373⟩,(R (R Z4825 u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26520 ok26520)
