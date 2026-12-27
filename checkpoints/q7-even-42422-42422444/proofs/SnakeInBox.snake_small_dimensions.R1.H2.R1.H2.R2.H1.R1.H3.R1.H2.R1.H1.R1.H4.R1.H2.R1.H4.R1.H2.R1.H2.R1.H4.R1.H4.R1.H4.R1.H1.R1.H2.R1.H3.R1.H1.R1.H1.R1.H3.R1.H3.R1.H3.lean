import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s39679 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195179) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 8486529180390187106332) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 9150593969139103825978) (lf 15235326147) (lf 15235326147)) (node (lf 57731139264581) (lf 96765278486576) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 352267) (lf 3375457) (lf 352267) (lf 352267)) (node (lf 57727649128487) (lf 1080956277062582312) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710733) (lf 8486466156383682871372) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857051963562) (lf 7453151215494289850380) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14161207443) (lf 11543085067) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 1026915279752085548) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 9150611998930776129622) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859795) (lf 7010483406417541988374) (lf 1859795) (lf 1859795))) (node (node (lf 837756402579759250) (lf 6641602571436743295004) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135801968320663) (lf 1080962875072053300) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825607806998102042) (lf 747674511809495052) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 972865487422292000) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 7822230227550390878248) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 131955086458956) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820014244) (lf 134703462809670) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 918828892453732493) (lf 3228009) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121824393) (lf 6715425585324827770924) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 8855464088253328293964) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 7010456379322219577356) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925125) (lf 14362402902) (lf 12147925125) (lf 12147925125)) (node (lf 1080961228892078224) (lf 7822239241346715402292) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215151174) (lf 1080990361923141722) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 7453277321781414592534) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397517) (lf 8412526031313100505116) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576115739) (lf 8412634131997808754742) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832803997) (lf 1103486372243030036) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 8191147093527231856678) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 9150422822457658785832) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 136353804124246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 7969687068957837836296) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 8412553061706957799468) (lf 1417261) (lf 1417261)) (node (lf 1974479) (lf 1008922871206723668) (lf 1974479) (lf 1974479)) (node (lf 62129856913457) (lf 8191120057635816423436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429642899) (lf 1106046) (lf 14429642899) (lf 14429642899)) (node (lf 12550824099) (lf 126455917625396) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 8855473108646722584676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147497) (lf 7969903249436533407766) (lf 8121147497) (lf 8121147497))) (node (node (lf 2080595991) (lf 123155772080156) (lf 2080595991) (lf 2080595991)) (node (lf 4094124077) (lf 9150611981338590085174) (lf 4094124077) (lf 4094124077)) (node (lf 123160269340878) (lf 972862189759823898) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424531) (lf 792726999885283370) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1368199) (lf 3424597) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 8855355982071061905448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630345) (lf 15301853284) (lf 1630345) (lf 1630345)) (node (lf 62129454227497) (lf 7969849198544423469064) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (node (lf 103915728511141) (lf 8265060173910305767468) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151171) (lf 9150621005030519259220) (lf 5839151171) (lf 5839151171)) (node (lf 974931) (lf 8781559983183671934988) (lf 974931) (lf 974931))) (node (node (lf 14563844233) (lf 8456454155) (lf 14563844233) (lf 14563844233)) (node (lf 1098981675319574676) (lf 9150539922645040398388) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711885015) (lf 1103478674856214536) (lf 16711885015) (lf 16711885015)) (node (lf 893021) (lf 8191246166121964421146) (lf 893021) (lf 893021))) (node (node (lf 1318945) (lf 9150539909450900865052) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 12483280954) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304993) (lf 1103503965503078436) (lf 15101304993) (lf 15101304993)) (node (lf 3211553) (lf 972881980096708670) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 9150620974244193681436) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 8855473085556978401338) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1103503967247908926) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670245) (lf 8486511172588747358248) (lf 3288670245) (lf 3288670245)) (node (lf 12249124504285601103884) (lf 1008918473160212556) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584194605) (lf 8781316788803793485836) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 12080021515) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 1035945570495938646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 6272631657866327261206) (lf 2007157) (lf 2007157))) (node (node (lf 102265185853586) (lf 8412490002516081475612) (lf 102265185853586) (lf 102265185853586)) (node (lf 1107986125593821334) (lf 112162400469046) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869901) (lf 1103486371706159116) (lf 6241869901) (lf 6241869901)) (node (lf 17249018097) (lf 747687705076613156) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597603) (lf 3309881) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 9150395800859894513704) (lf 95119098552483) (lf 95119098552483)) (node (lf 13758931077) (lf 14227816532) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616135) (lf 1103503968992739416) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385041) (lf 3260783) (lf 385041) (lf 385041)) (node (lf 92919873962120) (lf 7822230229749414133804) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695943) (lf 9150621000632472748108) (lf 1695943) (lf 1695943)) (node (lf 69826572574799) (lf 8781343810401557757964) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670533) (lf 15033491552) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 8855256909476329340980) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 131949851967578) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800631) (lf 7305766419586253045782) (lf 8523800631) (lf 8523800631))) (node (node (lf 121506572181645) (lf 819740900128636956) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178115550791936065562) (lf 954863182601158710) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034775) (lf 1103512760522489876) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 7969849215037097885734) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 117659019165736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893165251) (lf 15435874394) (lf 13893165251) (lf 13893165251)) (node (lf 1108016365720846502) (lf 7969732104954111623176) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 837764097147093036) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679505) (lf 1117009263874228308) (lf 1679505) (lf 1679505)) (node (lf 1657386792662171696) (lf 7969786150348663422988) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 100615985488019) (lf 1117004865827602443) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074931) (lf 7822338320538517733428) (lf 4094074931) (lf 4094074931)) (node (lf 66526426882133) (lf 1080989263351119972) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284696) (lf 972859989864153110) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6375596055) (lf 136349911810076) (lf 6375596055) (lf 6375596055)) (node (lf 4094009373) (lf 9150666024534118629430) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926440472734) (lf 1103472079396962336) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211543) (lf 7969849220534656024624) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188959098322862084) (lf 3359063) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127005875298467) (lf 8412670153098246389800) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564237449) (lf 136355548954736) (lf 14564237449) (lf 14564237449)) (node (lf 13282160193960349040680) (lf 8191327221019652587528) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 6936768500368374268044) (lf 9150503889449974857772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 1117009264277127252) (lf 14295916691) (lf 14295916691)) (node (lf 1007667) (lf 7969687075554907602964) (lf 1007667) (lf 1007667))) (node (node (lf 118757994446996) (lf 1117024658043895920) (lf 118757994446996) (lf 118757994446996)) (node (lf 1499191) (lf 9150548929844295155764) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 1103492968507588616) (lf 16711885013) (lf 16711885013)) (node (lf 2105589) (lf 6494001599448057430048) (lf 2105589) (lf 2105589))) (node (node (lf 10625756950164884652048) (lf 8412679153700431380508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819316918) (lf 9150503897146556252218) (lf 12819316918) (lf 12819316918)) (node (lf 6913040483) (lf 1103489671985922086) (lf 6913040483) (lf 6913040483)) (node (lf 3178789) (lf 8781623065464292442182) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3260721) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 1116978477951549468) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150531) (lf 1080966173606936634) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678058756990325784612) (lf 1103492972534120516) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81000834017453136398098442) (lf 3457381) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7046766629) (lf 8855464068462118993960) (lf 7046766629) (lf 7046766629)) (node (lf 13758931085) (lf 1117004865827717196) (lf 13758931085) (lf 13758931085)) (node (lf 1974509) (lf 7010438364923710062604) (lf 1974509) (lf 1974509))) (node (node (lf 12147925139) (lf 12214255627) (lf 12147925139) (lf 12147925139)) (node (lf 91882494582086001678942224) (lf 9150611975841031946284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834291348) (lf 1026943867054456922) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958517) (lf 7305658333195195957270) (lf 958517) (lf 958517))) (node (node (lf 15944730714125) (lf 774704906270769180) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623157) (lf 123157516910646) (lf 8120623157) (lf 8120623157)) (node (lf 6510321693) (lf 1103500665357533196) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 7969786163542802956324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 7896026211044618059816) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 131955623329876) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798918) (lf 134705073422430) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385055) (lf 3408241) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 100067101294636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 1117004866230616140) (lf 14966972619) (lf 14966972619)) (node (lf 110621361578709332299202606) (lf 738667311682322444) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1237015) (lf 15301640203) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 837768492777685044) (lf 3959840787) (lf 3959840787)) (node (lf 118211661586583) (lf 9150612004428334268512) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 8781505945485701529622) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414157133615939724) (lf 8486340029205837201436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102816351084699) (lf 9150539923744552026166) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 1103489670912180246) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 7969885243834116915238) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 126455112319016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843527) (lf 125359358771296) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 7010510420318724866056) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 3219847) (lf 3288473609) (lf 3288473609)) (node (lf 90673421238059478307602444) (lf 11543461932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1843345) (lf 8855446078252865290324) (lf 1843345) (lf 1843345)) (node (lf 141303419363505) (lf 7969849200743446724620) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805764245) (lf 1026937272333533268) (lf 10805764245) (lf 10805764245)) (node (lf 4094074901) (lf 8855355988668131672116) (lf 4094074901) (lf 4094074901)) (node (lf 14564384981) (lf 1117019159881777254) (lf 14564384981) (lf 14564384981)) (node (lf 140754200461528) (lf 7969741122048971030554) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 12819112095) (lf 8265060165114212745244) (lf 12819112095) (lf 12819112095)) (node (lf 12685058221) (lf 116560715481146) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 999887086058979360) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326231) (lf 8781623053369664536624) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11342520453) (lf 3359067) (lf 11342520453) (lf 11342520453)) (node (lf 1035927981128999046) (lf 954855488435683368) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99739700883462732043010058) (lf 8265096220299510841420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 5903624713299868942348) (lf 16040878283) (lf 16040878283))) (node (node (lf 3422740499) (lf 963856091224653852) (lf 3422740499) (lf 3422740499)) (node (lf 8707709974640019669132) (lf 8855392013067104190508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 1117010363385856086) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 7010555462912068419604) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 7527028272577902870556) (lf 1269787) (lf 1269787)) (node (lf 3691307031) (lf 8486511179185817124916) (lf 3691307031) (lf 3691307031)) (node (lf 1843417) (lf 134699302060040) (lf 1843417) (lf 1843417)) (node (lf 2007277) (lf 7969759139746015428640) (lf 2007277) (lf 2007277))) (node (node (lf 15100813471) (lf 1026906483659063324) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 8265096210403906191418) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 972868787232243750) (lf 15369789603) (lf 15369789603)) (node (lf 3309861) (lf 1071975465952804952) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 8412490009113151242280) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 13690945612) (lf 13758931139) (lf 13758931139)) (node (lf 1099008066820260036) (lf 1103512763743715396) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552966797) (lf 3408231) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 9150620980841263448104) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 8855446073854818779212) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 8191029985643268849676) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136283283) (lf 13691314252) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 123153758814298) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007221) (lf 8781397859094644441110) (lf 2007221) (lf 2007221))) (node (node (lf 85837127663781805736280076) (lf 7527082315773431414812) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 171531867439156) (lf 136351656640566) (lf 171531867439156) (lf 171531867439156)) (node (lf 15101305045) (lf 1103466581033435156) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 8781623046772594769956) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3277119) (lf 2483134469) (lf 2483134469)) (node (lf 125905692598437) (lf 102265856147496) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 123159664394326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 6124949611188743929864) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 8855256905078282829868) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 8486466160781729382484) (lf 16040845519) (lf 16040845519)) (node (lf 16040911055) (lf 7010528436916257636364) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777044239291965446) (lf 16107044875) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 1035951068054077536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 7969885235038023893014) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846491) (lf 112160655638556) (lf 2214846491) (lf 2214846491)) (node (lf 846779546229620890) (lf 1008906378532306998) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105785658228184424664121374) (lf 134700241584150) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244303) (lf 8781623047872106397734) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 7822338313941447966760) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630405) (lf 15033417824) (lf 1630405) (lf 1630405)) (node (lf 66528037642343) (lf 7010555456314998652936) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456909) (lf 3441021) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577771) (lf 131952938975276) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 8855464092651374805076) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837104) (lf 8191246158425383026700) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14563942551) (lf 1008923970718318603) (lf 14563942551) (lf 14563942551)) (node (lf 103915996995749) (lf 954862083089530932) (lf 103915996995749) (lf 103915996995749)) (node (lf 136904298930391) (lf 1103464381204840456) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007725) (lf 792718203792261146) (lf 1007725) (lf 1007725))) (node (node (lf 14966579355) (lf 918820094346887196) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 1103489671851704356) (lf 15101321433) (lf 15101321433)) (node (lf 3375389) (lf 891817186803892286) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342585993) (lf 3490139) (lf 11342585993) (lf 11342585993)) (node (lf 22542605918217) (lf 8855401018067335692328) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198019) (lf 9150539935839179931724) (lf 13893198019) (lf 13893198019)) (node (lf 130857723248842) (lf 6493920523659648335884) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 12013707411) (lf 954855489039663144) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 8486466138791496826924) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076821) (lf 8855446079352376918102) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007219) (lf 7305604289999667413014) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 8486258964412544385052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 8855464075059188760628) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 1103466580496564236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1941693) (lf 855771897110446112) (lf 1941693) (lf 1941693))) (node (node (lf 15100813457) (lf 8412724189696705167388) (lf 15100813457) (lf 15100813457)) (node (lf 6644359235) (lf 8265105217603160948794) (lf 6644359235) (lf 6644359235)) (node (lf 1859779) (lf 1103489672657010736) (lf 1859779) (lf 1859779)) (lf 3260711))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 9150611967044938924060) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1008908579568877626) (lf 13624729795) (lf 13624729795)) (node (lf 59930162520101) (lf 1103489673596534846) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 614411) (lf 3408225) (lf 614411) (lf 614411)) (node (lf 2751782921) (lf 1116985074618417192) (lf 2751782921) (lf 2751782921)) (node (lf 12249124504285601153092) (lf 8855401037858544992332) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 7969660049559096819724) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 918828887084204043) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 1116987273641672748) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 1026938371241181270) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859763) (lf 7305631311597431685142) (lf 1859763) (lf 1859763))) (node (node (lf 86871888846994) (lf 6715389547731715719196) (lf 86871888846994) (lf 86871888846994)) (node (lf 855784546461073558) (lf 1116991672091082804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 792710508083281932) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 6494001601647080685604) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 8412526037910170271784) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 136353133035596) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1103512763877933126) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 3309929) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121808009) (lf 6862999537914772619308) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731143) (lf 9150611993433217990732) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 7453178237092054122508) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408773) (lf 14362001419) (lf 14295408773) (lf 14295408773)) (node (lf 131953275011216) (lf 7896026217641687826484) (lf 131953275011216) (lf 131953275011216)) (node (lf 103367511432038939215151126) (lf 1117019159478976602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 7969786155846221561878) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 9150395794262824747036) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 8486421108292781178934) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1103489670777962516) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 792724800862027814) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 837761898123837480) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 14362329174) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143297191) (lf 8191047997842755108872) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 3375481) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 8486340038001930223660) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079631) (lf 1026937269984641108) (lf 16175079631) (lf 16175079631)) (node (lf 62129722695729) (lf 765688909446594572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282224791) (lf 1032203) (lf 12282224791) (lf 12282224791)) (node (lf 12550824083) (lf 131953475846196) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 9150621013826612281444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147481) (lf 8191264178321450680342) (lf 8121147481) (lf 8121147481))) (node (node (lf 4228112411) (lf 125354795368476) (lf 4228112411) (lf 4228112411)) (node (lf 4094124061) (lf 8855473083357955145782) (lf 4094124061) (lf 4094124061)) (node (lf 1008928926440472734) (lf 1103500666297057306) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195157) (lf 7969849217236121141290) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3473749) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 9150503887250951602216) (lf 100616656707747) (lf 100616656707747)) (node (lf 14564253833) (lf 131956831289446) (lf 14564253833) (lf 14564253833)) (node (lf 66527500738601) (lf 8191210127429340741640) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 8412634126500250615852) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 1035944470984310868) (lf 5839151123) (lf 5839151123)) (node (lf 974899) (lf 8191327223218675843084) (lf 974899) (lf 974899))) (node (node (lf 14563942537) (lf 1117015861950873696) (lf 14563942537) (lf 14563942537)) (node (lf 1098977826827436180) (lf 954862085505450036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272277) (lf 1103486371437723656) (lf 15101272277) (lf 15101272277)) (node (lf 892989) (lf 8191327230915257237530) (lf 892989) (lf 892989))) (node (node (lf 53328528793629) (lf 954848891365916700) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732696719070564040734) (lf 918836584605384762) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17248821409) (lf 134701181108260) (lf 17248821409) (lf 17248821409)) (node (lf 3244321) (lf 999903577860980798) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 1035913684658733084) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 9150620990736868098106) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 134702925938750) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 9150593959243499175976) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980293) (lf 1026932871938129996) (lf 13758980293) (lf 13758980293)) (node (lf 7315693645) (lf 6051207673089068548108) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801187861) (lf 963869285364187188) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 1008900882987483180) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406036) (lf 9150666042126304673878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 991349) (lf 6493992586751244533782) (lf 991349) (lf 991349))) (node (node (lf 1286173) (lf 8486276978811053899804) (lf 1286173) (lf 1286173)) (node (lf 1107989974220062870) (lf 116560447045686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869853) (lf 855760903269236748) (lf 6241869853) (lf 6241869853)) (node (lf 17249018081) (lf 7010528450110397169700) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 873787397950718084) (lf 3359035) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 6863008542915004121128) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369674949) (lf 123159530176596) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616103) (lf 134704670769240) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 96768366002312) (lf 8264952087519248678956) (lf 96768366002312) (lf 96768366002312)) (node (lf 1827023) (lf 1035940072937799756) (lf 1827023) (lf 1827023)) (node (lf 69826572574767) (lf 7969714092754625363980) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136348821) (lf 15033171979) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 9150404814656219037748) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 136347898544218) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 7969849206241004863510) (lf 7986798679) (lf 7986798679))) (node (node (lf 6936696433977169445004) (lf 8264961085922410414108) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399648923) (lf 8265096208204882935862) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034767) (lf 1103466581167652886) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326217) (lf 8191210143922015158310) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 11275026472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036163) (lf 16107044954) (lf 14430036163) (lf 14430036163)) (node (lf 1071983720075411622) (lf 738665112659066888) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731789) (lf 3473785) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238059478307651620) (lf 112161729380396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16175079629) (lf 116556688998484) (lf 16175079629) (lf 16175079629)) (node (lf 1657386792527921200) (lf 792710507210866700) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 118209782145171) (lf 963886877550231636) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187621) (lf 918833286070501428) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769431) (lf 1117018060370149476) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477940) (lf 8781623039076013375510) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6375858207) (lf 10470015004) (lf 6375858207) (lf 6375858207)) (node (lf 12685107381) (lf 1080963974583681078) (lf 12685107381) (lf 12685107381)) (node (lf 122609909481630) (lf 1103489671583268896) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227927) (lf 8191210149419573297200) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740061023700435124228) (lf 3408215) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 819747502366670982) (lf 8486457129393218813992) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1777801) (lf 16107159664) (lf 1777801) (lf 1777801)) (node (lf 13282196222757368004648) (lf 972852293282758664) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 918828890439909420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 1026938369496268886) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 7969714097152671875092) (lf 811091) (lf 811091))) (node (node (lf 118757323341960) (lf 6346436651858344083484) (lf 118757323341960) (lf 118757323341960)) (node (lf 4228309043) (lf 963869284760207412) (lf 4228309043) (lf 4228309043)) (node (lf 1777877) (lf 1103500665089097736) (lf 1777877) (lf 1777877)) (node (lf 2105581) (lf 7010510433512864399392) (lf 2105581) (lf 2105581))) (node (node (lf 1297089471455674384) (lf 9150548916650155622428) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12819316894) (lf 918836587021303866) (lf 12819316894) (lf 12819316894)) (node (lf 15504023779) (lf 1103490771497566246) (lf 15504023779) (lf 15504023779)) (node (lf 3195173) (lf 999907975907491910) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 94569274638376) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 1116994970625966138) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 1103500669115629636) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 95118293049477) (lf 3506533) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112224777) (lf 9150611973642008690728) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738445) (lf 112158642487372) (lf 14832738445) (lf 14832738445)) (node (lf 1941733) (lf 7305586270103599759372) (lf 1941733) (lf 1941733))) (node (node (lf 14295408787) (lf 1035927978913873974) (lf 14295408787) (lf 14295408787)) (node (lf 11216124826914795094032) (lf 1026915281496997932) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 1035951066443415642) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 7969741119849947774998) (lf 2040053) (lf 2040053))) (node (node (lf 18143888187405) (lf 6715425576528734748700) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120623145) (lf 125356540198966) (lf 8120623145) (lf 8120623145)) (node (lf 6241820749) (lf 999876090942701580) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 792723701350400036) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 8264961092519480180776) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 136353669906516) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 1071978764957499486) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647199) (lf 3441009) (lf 647199) (lf 647199)) (node (lf 10994466657705893576714) (lf 7822239236948668891180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 963886874530332756) (lf 16040714443) (lf 16040714443)) (node (lf 13503584176538181550126) (lf 7453232280287582666764) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10256632915856606773254) (lf 15436144742) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282405043) (lf 9150422829054728552500) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 1026943868799320160) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 7969876227838769135638) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414155484147122316) (lf 8855274910680699322396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295844221098) (lf 954863185017077814) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701903) (lf 1103490770423824406) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260685) (lf 8191246172719034187814) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855876) (lf 131952670539816) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15503909063) (lf 126458870415456) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243941) (lf 7969741112153366380552) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 3375485) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1974417) (lf 9150593983432754987092) (lf 1974417) (lf 1974417)) (node (lf 16175194289) (lf 8191210129628363997196) (lf 16175194289) (lf 16175194289))) (node (node (lf 10134659209) (lf 1117009264881107028) (lf 10134659209) (lf 10134659209)) (node (lf 3557072917) (lf 9150503893848021368884) (lf 3557072917) (lf 3557072917)) (node (lf 136903762043093) (lf 1117024657439916144) (lf 136903762043093) (lf 136903762043093)) (node (lf 1040507) (lf 747682207518474266) (lf 1040507) (lf 1040507))) (node (node (lf 14966595743) (lf 8412634117704157593628) (lf 14966595743) (lf 14966595743)) (node (lf 12685058205) (lf 117660227125306) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517664) (lf 134700912672800) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244315) (lf 999895881279586352) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122437) (lf 3391835) (lf 1122437) (lf 1122437)) (node (lf 1035927981061849222) (lf 8265105207707556298792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256455500754599946) (lf 8412670172889455689804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878251) (lf 6051198665889813790732) (lf 16040878251) (lf 16040878251))) (node (node (lf 82814444134824463330082835) (lf 810740300963545128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488437388) (lf 954857687458938924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972369477) (lf 117656200626262) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023669) (lf 792714905257377812) (lf 2023669) (lf 2023669))) (node (node (lf 50031738724379) (lf 7822176177757792567324) (lf 50031738724379) (lf 50031738724379)) (node (lf 7986405415) (lf 8855446060660679245876) (lf 7986405415) (lf 7986405415)) (node (lf 16711950553) (lf 1103512759717183496) (lf 16711950553) (lf 16711950553)) (node (lf 2007261) (lf 7969786161343779700768) (lf 2007261) (lf 2007261))) (node (node (lf 10805813393) (lf 1035913683048022044) (lf 10805813393) (lf 10805813393)) (node (lf 4765294659) (lf 8412670162993851039802) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 134701315325990) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 1071978764487688286) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 8855211866882985787432) (lf 55528357404707) (lf 55528357404707)) (node (lf 14295802051) (lf 123158993305676) (lf 14295802051) (lf 14295802051)) (node (lf 1099008066820260004) (lf 1103500669249847366) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 774704907479523460) (lf 3424615) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046766601) (lf 9150666016837537234984) (lf 7046766601) (lf 7046766601)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 16175177933) (lf 675616916899020812) (lf 16175177933) (lf 16175177933))) (node (node (lf 10537312389) (lf 13690830859) (lf 10537312389) (lf 10537312389)) (node (lf 132503030800529) (lf 1080958477025542188) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232775720983) (lf 1080989262411497562) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 6494019608349008805910) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663780156267462668) (lf 7822230220953321111580) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1405189058061565992) (lf 12214845494) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15101305037) (lf 1103469879568367636) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 7969759143044550311974) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3309887) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 7896044225443127574568) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 125358687682646) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 630578721601978376) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (node (lf 12550774955) (lf 9150404810258172526636) (lf 12550774955) (lf 12550774955)) (node (lf 1695949) (lf 8855401042256591503444) (lf 1695949) (lf 1695949)) (node (lf 131957436235982) (lf 7305676342096147333132) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 84023517546408279781031942) (lf 16643981319) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 12080332852) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 9150666047623862812768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 8191246163922941165590) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846487) (lf 116558702215196) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 1116992771199811638) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658223678075989245982) (lf 1103469879971020826) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260687) (lf 999890383721447462) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 8265060171711282511912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564253893) (lf 126459138850916) (lf 14564253893) (lf 14564253893)) (node (lf 62129454243881) (lf 7969786148149640167432) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187981) (lf 3473789) (lf 1187981) (lf 1187981)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 9150611997831264501844) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 8781541968785162420236) (lf 974965) (lf 974965))) (node (node (lf 14563860617) (lf 1117010364392734806) (lf 14563860617) (lf 14563860617)) (node (lf 99517816152213) (lf 8265096207105371308084) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 1103469878763061256) (lf 15101272279) (lf 15101272279)) (node (lf 1007709) (lf 7969849208440028119066) (lf 1007709) (lf 1007709))) (node (node (lf 12819095703) (lf 8265096193911231774748) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 126456320278586) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 1103490771363348516) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440925) (lf 8781541996272953114686) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1384585) (lf 3539291) (lf 1384585) (lf 1384585)) (node (lf 57727112241189) (lf 9150548923247225389096) (lf 57727112241189) (lf 57727112241189)) (node (lf 113263389532354) (lf 954875279644983372) (lf 113263389532354) (lf 113263389532354)) (node (lf 130857723248810) (lf 7010429357724455305228) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14161191059) (lf 1035920282332479528) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 8855401020266358947884) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 9150593984532266614870) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 7969687076654419230742) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 8855193845887406506012) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 9150611980239078457396) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 1103469879031496716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1810621) (lf 7969876233336327274528) (lf 1810621) (lf 1810621))) (node (node (lf 1008894837821505680) (lf 8486511165991677591580) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13356277955) (lf 963872583295090746) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1103490772168654896) (lf 1859747) (lf 1859747)) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 1026906485403975708) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 8855464078357723643962) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 1103500668712976446) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 7046766631) (lf 92367433187368) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285601153036) (lf 9150548943038434689100) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194661) (lf 8191020978444014092300) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 12080021511) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 94566456442924) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 8855473100950141190230) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 7969714098252183502870) (lf 1728691) (lf 1728691))) (node (node (lf 102265185861787) (lf 6862963500321660567580) (lf 102265185861787) (lf 102265185861787)) (node (lf 1107989974220161190) (lf 102266795671606) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321755) (lf 1103478675124649996) (lf 6510321755) (lf 6510321755)) (node (lf 14093884496544902398014) (lf 7010510435711887654948) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335443) (lf 3227961) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 8486313014205142695976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295867589) (lf 13691240524) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616163) (lf 999910175803162698) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 139275) (lf 3342697) (lf 139275) (lf 139275)) (node (lf 792726454291169416) (lf 98967589650476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449862223) (lf 1026932873683042380) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 7969687071156861091852) (lf 1957999) (lf 1957999))) (node (node (lf 14295670933) (lf 737287) (lf 14295670933) (lf 14295670933)) (node (lf 131953274978448) (lf 8412535051706494795828) (lf 131953274978448) (lf 131953274978448)) (node (lf 103367511405016791359471638) (lf 126452293746778) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 8191147084731138834454) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521223348365) (lf 100066027552796) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178124558541550665770) (lf 8855355989767643299894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008927826794610844) (lf 1103500665894404116) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227913) (lf 7231979452087373643814) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 112161460944936) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504854511622) (lf 15033172058) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805189808295) (lf 7969714090555602108424) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 113260302041222) (lf 3408249) (lf 113260302041222) (lf 113260302041222)) (node (lf 26941055131661) (lf 8855274919476792344620) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843405) (lf 1035944469373599828) (lf 1843405) (lf 1843405)) (node (lf 1657386792662171752) (lf 8781415867995595816972) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14429708439) (lf 112156226453515) (lf 14429708439) (lf 14429708439)) (node (lf 6863008549520194945170) (lf 136351522422836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 1035953267077333092) (lf 1777753) (lf 1777753)) (node (lf 8121032793) (lf 909809595080851478) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375596059) (lf 126454307012636) (lf 6375596059) (lf 6375596059)) (node (lf 4094074925) (lf 9150620988537844842550) (lf 4094074925) (lf 4094074925)) (node (lf 123160269340830) (lf 972862190162477082) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277077) (lf 8191210146121038413866) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 7896161319033439420456) (lf 127004935774371) (lf 127004935774371)) (node (lf 1777861) (lf 136354877866086) (lf 1777861) (lf 1777861)) (node (lf 66528037642281) (lf 855758702970912776) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1319057) (lf 3408255) (lf 1319057) (lf 1319057)) (node (lf 103915728511117) (lf 8486421102795223040044) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 9150666041026793046100) (lf 14430150867) (lf 14430150867)) (node (lf 1007715) (lf 972854492306014220) (lf 1007715) (lf 1007715))) (node (node (lf 87970997764232) (lf 123153758814219) (lf 87970997764232) (lf 87970997764232)) (node (lf 9002857884217955877012) (lf 963869282344288308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930389) (lf 1103489669972656136) (lf 136904298930389) (lf 136904298930389)) (node (lf 761917) (lf 972862188887408666) (lf 761917) (lf 761917))) (node (node (lf 53328528777233) (lf 963856088204754972) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015911309471) (lf 8412634134196832010298) (lf 105015911309471) (lf 105015911309471)) (node (lf 9445746397716005191840) (lf 90168208719908) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277089) (lf 1071961172301643838) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 9150666010240467468316) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1035930177333149754) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 104461859881022) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128485) (lf 1008898683964227624) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980237) (lf 1035940071327088716) (lf 13758980237) (lf 13758980237)) (node (lf 7315693613) (lf 6272568601973985820684) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836931262867980292) (lf 12214255623) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11215841098488869093392) (lf 8486529189186280128556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9002984002601856041108) (lf 1080981566769725526) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958565) (lf 7010501420816051503126) (lf 958565) (lf 958565))) (node (node (lf 18143888236565) (lf 8855211860285916020764) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1103489670241091596) (lf 6510321749) (lf 6510321749)) (node (lf 17248952545) (lf 765702103586127908) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 100066832859176) (lf 125905424130211) (lf 125905424130211)) (node (lf 14295801989) (lf 125358553464916) (lf 14295801989) (lf 14295801989)) (node (lf 57731273252903) (lf 118755511042136) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 3309935) (lf 385035) (lf 385035)) (node (lf 96768365985928) (lf 8855247897879028072492) (lf 96768365985928) (lf 96768365985928)) (node (lf 1958095) (lf 9150666036628746534988) (lf 1958095) (lf 1958095)) (node (lf 69826438291503) (lf 7010501415318493364236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283269) (lf 15301640199) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 819754096684089396) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 8486529217773582450784) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 8191210135125922136086) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117288054694580748428) (lf 102265050841116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015911276699) (lf 8412670160794827784246) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 1103469879702585366) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 855775195645329446) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 123156577386536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777987) (lf 16643981402) (lf 15503777987) (lf 15503777987)) (node (lf 1108012517094375590) (lf 6272640657369000624136) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288473613) (lf 3506553) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238059478307651596) (lf 116559775957036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101173905) (lf 8412724220483030745172) (lf 15101173905) (lf 15101173905)) (node (lf 132507192107185) (lf 7305766414088694906892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118209782210711) (lf 116554273030151) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187605) (lf 8265060178308352278580) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769429) (lf 9150666050922397696102) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315284696) (lf 7969714100451206758426) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805829787) (lf 7822338307344378200092) (lf 10805829787) (lf 10805829787)) (node (lf 12685107373) (lf 1116992771602710582) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1103490771094913056) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 855780693203468336) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188972292462395396) (lf 3424599) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1035920284480454790) (lf 8855392010868080934952) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118760544960648) (lf 16644030584) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282196226605860044840) (lf 5534689831825006821388) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 8707655931444491223180) (lf 8412670155297269645356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 1035945568885227606) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 7010510426915794632724) (lf 811059) (lf 811059))) (node (node (lf 118757994446984) (lf 6641584557038233780252) (lf 118757994446984) (lf 118757994446984)) (node (lf 4228309031) (lf 1008905279020679220) (lf 4228309031) (lf 4228309031)) (node (lf 16711885013) (lf 999873891919446024) (lf 16711885013) (lf 16711885013)) (node (lf 2105565) (lf 7969741125347505913888) (lf 2105565) (lf 2105565))) (node (node (lf 10805829789) (lf 963856090620674076) (lf 10805829789) (lf 10805829789)) (node (lf 12819284126) (lf 7896161328929044070458) (lf 12819284126) (lf 12819284126)) (node (lf 1876195) (lf 972868786829590566) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 8781650087062056714310) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 7527046293573482151976) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 116561923440716) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304034852) (lf 1103503967650562116) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 112710479093893) (lf 3539301) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670217) (lf 1026913082473742376) (lf 3288670217) (lf 3288670217)) (node (lf 15906480269) (lf 8412724216084984234060) (lf 15906480269) (lf 15906480269)) (node (lf 1941709) (lf 7453160222693544607756) (lf 1941709) (lf 1941709))) (node (node (lf 99516339626131) (lf 12483354682) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390276241) (lf 8855473077860397006892) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232775721043) (lf 1080987063388209242) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007269) (lf 8191102048734865047574) (lf 2007269) (lf 2007269))) (node (node (lf 51129505521677) (lf 6862999529118679597084) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120606761) (lf 126456051843126) (lf 8120606761) (lf 8120606761)) (node (lf 6241820701) (lf 134699570495500) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 7969849213937586257956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3162431) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 9150404808059149271080) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311429) (lf 14228111444) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214755541699262988326) (lf 134706147213416) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647215) (lf 3457393) (lf 647215) (lf 647215)) (node (lf 10994520702000933650442) (lf 819749696221659180) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972615) (lf 8265105231896812109908) (lf 14966972615) (lf 14966972615)) (node (lf 16175194343) (lf 7969741114352389636108) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256777031044682629126) (lf 15435874315) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550840499) (lf 112162266251316) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068439) (lf 8855473106447699329120) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130743) (lf 882787997316579350) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414157133615890572) (lf 9150422815860589019164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 855787295844221082) (lf 8486466144289054965814) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451415) (lf 1103500666028621846) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 8191327237512327004198) (lf 3162383) (lf 3162383)))) (node (node (node (lf 73735) (lf 3375437) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 136350717116456) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 131956428636256) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 747672311913824264) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940489) (lf 3391869) (lf 9731940489) (lf 9731940489)) (node (lf 103915728511147) (lf 125355869110316) (lf 103915728511147) (lf 103915728511147)) (node (lf 16175079569) (lf 1008922873220038740) (lf 16175079569) (lf 16175079569)) (node (lf 16175177905) (lf 855760901994168332) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563860629) (lf 117653784674315) (lf 14563860629) (lf 14563860629)) (node (lf 33538661720085) (lf 918833288486420532) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384981) (lf 16442679400) (lf 14564384981) (lf 14564384981)) (node (lf 1007707) (lf 7969759136447480545306) (lf 1007707) (lf 1007707))) (node (node (lf 10671579287) (lf 8855355975473992138780) (lf 10671579287) (lf 10671579287)) (node (lf 12684992669) (lf 12482986042) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348640) (lf 1103473179177041956) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277083) (lf 7969885257028256448574) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11342585993) (lf 3440987) (lf 11342585993) (lf 11342585993)) (node (lf 1384489) (lf 8412679160297501147176) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 8486457149184428113996) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 6124985642184786214924) (lf 16040681643) (lf 16040681643))) (node (node (lf 10134659219) (lf 11275395112) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 963864884297777196) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369429) (lf 8412724221582542372950) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007267) (lf 8191210134026410508308) (lf 2007267) (lf 2007267))) (node (node (lf 50031738740763) (lf 8264898035527627112476) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 9150593965840568942644) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040025) (lf 1103463281961631756) (lf 2040025) (lf 2040025)) (node (lf 2007229) (lf 7969849211738563002400) (lf 2007229) (lf 2007229))) (node (node (lf 15100813469) (lf 1116978477548650524) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 9150539925943575281722) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1103512761730449446) (lf 15504007363) (lf 15504007363)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 9150359772062875484200) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369543875) (lf 125358016593996) (lf 15369543875) (lf 15369543875)) (node (lf 1099004218327990436) (lf 999907976779907142) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 918820095555379332) (lf 3457383) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121824421) (lf 1080956278002286632) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989323) (lf 1008918475173527628) (lf 6375989323) (lf 6375989323)) (node (lf 16175177901) (lf 8781325796003048243212) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147990677) (lf 14228185172) (lf 12147990677) (lf 12147990677)) (node (lf 97318323159184) (lf 1116987274044571692) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106488855) (lf 1117018059967332442) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 7231916392896497319958) (lf 8523817079) (lf 8523817079))) (node (node (lf 85837127663781805736230924) (lf 810733700873879580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 171531867439144) (lf 918834385582129206) (lf 171531867439144) (lf 171531867439144)) (node (lf 15101304989) (lf 1103473178103300116) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 7010555472807673069606) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 125906229469349) (lf 8412553059507934543912) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687883331) (lf 126458199326806) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008828350631) (lf 6124994647185017716744) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 3424627) (lf 1695889) (lf 1695889)) (node (lf 12550758563) (lf 102266124582956) (lf 12550758563) (lf 12550758563)) (node (lf 15101190349) (lf 9150548947436481200212) (lf 15101190349) (lf 15101190349)) (node (lf 1974385) (lf 7453250294686092181516) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 16644104312) (lf 10671546515) (lf 10671546515)) (node (lf 12282388643) (lf 123157382692916) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 1080987064327864416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117028512710705334) (lf 891795196571336726) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 4228128799) (lf 117658213859356) (lf 4228128799) (lf 4228128799)) (node (lf 1548349) (lf 9150593966940080570422) (lf 1548349) (lf 1548349)) (node (lf 123710025162959) (lf 1103472078994309146) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293455) (lf 8781650069469870669862) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122439) (lf 3375445) (lf 1122439) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 8412634124301227360296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 131956697071716) (lf 13356277897) (lf 13356277897)) (node (lf 66527500754985) (lf 792708308187611144) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805715081) (lf 3506557) (lf 10805715081) (lf 10805715081)) (node (lf 130303739125925) (lf 11543756844) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 1026937271729553492) (lf 6107603027) (lf 6107603027)) (node (lf 1007735) (lf 7969903243938975268876) (lf 1007735) (lf 1007735))) (node (node (lf 10805747849) (lf 117656200593419) (lf 10805747849) (lf 10805747849)) (node (lf 103915996881045) (lf 8486457135990288580660) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885015) (lf 1103472077786349576) (lf 16711885015) (lf 16711885015)) (node (lf 1007677) (lf 8191210137324945391642) (lf 1007677) (lf 1007677))) (node (node (lf 14966579351) (lf 8412670146501176623132) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705583) (lf 131953878499386) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248821471) (lf 1103492970386636836) (lf 17248821471) (lf 17248821471)) (node (lf 3490077) (lf 7969903271426765963326) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106507) (lf 3277151) (lf 106507) (lf 106507)) (node (lf 3288670247) (lf 963862687690440744) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 963882476483821644) (lf 1679437) (lf 1679437)) (node (lf 130857723052202) (lf 7231790286609372577804) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10403111059) (lf 1080956277062172683) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 9150548925446248644652) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 8486529212276024311894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 8191048005539336503318) (lf 2023635) (lf 2023635))) (node (node (lf 102815008792731) (lf 9150341751067296202780) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802505322663) (lf 9150620987438333214772) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357895706) (lf 1103472078054785036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153055660864929980) (lf 7969885240535582031904) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1335331) (lf 9150593952646429409308) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1026922976333479994) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1103500667773452336) (lf 1876069) (lf 1876069)) (lf 3326247))))) (node (node (node (node (node (lf 548869) (lf 3440941) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 8855473069064303984668) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 9150611983537613340730) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971973) (lf 999903578733396030) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 42333143932933) (lf 3490145) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112241161) (lf 8412724196293774934056) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939107644646129676) (lf 963882478899740748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 666609717644263436) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 12080701492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 8855446056262632734764) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 9150621006130030886998) (lf 121510330671253) (lf 121510330671253)) (node (lf 1108019663920054450) (lf 6125057705276382412822) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102265051635858) (lf 94568469331996) (lf 102265051635858) (lf 102265051635858)) (node (lf 1107989974220161174) (lf 8855274924974350483510) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241869909) (lf 792710508485935116) (lf 6241869909) (lf 6241869909)) (node (lf 14093884496544365527102) (lf 7969741127546529169444) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3277113) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 8855247895680004816936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369609413) (lf 117661971955796) (lf 15369609413) (lf 15369609413)) (node (lf 57731273482311) (lf 134703731245130) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 253969) (lf 3162479) (lf 253969) (lf 253969)) (node (lf 96768366002340) (lf 7527082324569524437036) (lf 96768366002340) (lf 96768366002340)) (node (lf 1695947) (lf 8855473095452583051340) (lf 1695947) (lf 1695947)) (node (lf 69826572574823) (lf 8191048000041778364428) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339626117) (lf 737291) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 8486322028001467220020) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 1117024657037197402) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800663) (lf 792716004769005590) (lf 8523800663) (lf 8523800663))) (node (node (lf 121506840682645) (lf 7527091322972686172188) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 9150503894947532996662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1103503964429336596) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 7305766428382346068006) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 116559507521576) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 15301640282) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 6125057697579801018376) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 9150422824656682041388) (lf 24741897609229) (lf 24741897609229)) (node (lf 1974477) (lf 1080980466318393428) (lf 1974477) (lf 1974477)) (node (lf 13577312605488510992432) (lf 7010555458514021908492) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429905047) (lf 1080976068271767563) (lf 14429905047) (lf 14429905047)) (node (lf 1482805) (lf 12080627764) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 9150666049822886068324) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164312) (lf 8191327228716233981974) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228112407) (lf 131951865233436) (lf 4228112407) (lf 4228112407)) (node (lf 4094074909) (lf 1035927978309894198) (lf 4094074909) (lf 4094074909)) (node (lf 123160269275294) (lf 134700510019610) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162391) (lf 7231979457584931782704) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740061023700435124228) (lf 3539285) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875314855) (lf 8265096200508301541416) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613961) (lf 15436071014) (lf 1613961) (lf 1613961)) (node (lf 13282196226605860044900) (lf 8191246156226359771144) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1450129) (lf 3441023) (lf 1450129) (lf 1450129)) (node (lf 103915460010125) (lf 8855355984270085161004) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 1080980467258097748) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 8781650055176219508748) (lf 1007699) (lf 1007699))) (node (node (lf 972865490509791368) (lf 1117019160485757030) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1098981675319459988) (lf 8265105214304626065460) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101272277) (lf 1103490769484300296) (lf 15101272277) (lf 15101272277)) (node (lf 14020074998952721350716) (lf 7969732118148251156512) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1297054836638056464) (lf 8265105201110486532124) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 105015844192414) (lf 8855355991966666555450) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859683) (lf 1103512761596231716) (lf 1859683) (lf 1859683)) (node (lf 3293473) (lf 972886378143219782) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 1080949680932519964) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 9150666026733141884986) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 1103490773510832196) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751766537) (lf 8486529186987256873000) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 1080976068271882316) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 6493929530858903093260) (lf 7315497005) (lf 7315497005))) (node (node (lf 10537312403) (lf 12214919222) (lf 10537312403) (lf 10537312403)) (node (lf 11216124826914795126824) (lf 8855464070661142249516) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9003002017000365523092) (lf 1117010363788755030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958549) (lf 6494001593950499291158) (lf 958549) (lf 958549))) (node (node (lf 18143888236557) (lf 9150359765465805717532) (lf 18143888236557) (lf 18143888236557)) (node (lf 3691421737) (lf 12214550582) (lf 3691421737) (lf 3691421737)) (node (lf 6510321741) (lf 1103492968776024076) (lf 6510321741) (lf 6510321741)) (node (lf 141303889133792) (lf 7010555471708161441828) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 872488965) (lf 3440955) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 7822239234749645635624) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543813) (lf 126458065109076) (lf 15369543813) (lf 15369543813)) (node (lf 61029808136231) (lf 1103512765085892696) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 3375473) (lf 647179) (lf 647179)) (node (lf 1400875) (lf 9150395803058917769260) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1080976069211586636) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 8191093036038052151308) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7822230220957683957892) (lf 15301927012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840803) (lf 102266661453876) (lf 3959840803) (lf 3959840803)) (node (lf 122609976631495) (lf 8855464099248444571744) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 855766399552307222) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939732) (lf 8412553052910864777244) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911211163) (lf 8486457137089800208438) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034719) (lf 1103472078725873686) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195149) (lf 8781505954281794551846) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 125355600674856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430101703) (lf 1032282) (lf 14430101703) (lf 14430101703)) (node (lf 1108016365720617126) (lf 6494001586253917896712) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 2214731785) (lf 3187075) (lf 2214731785) (lf 2214731785)) (node (lf 90673421238057828838834188) (lf 117659287601196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1974497) (lf 8486511196778003169364) (lf 1974497) (lf 1974497)) (node (lf 17248952559) (lf 7453340366678639755276) (lf 17248952559) (lf 17248952559))) (node (node (lf 7896026205551422750854) (lf 1008922873824018516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074917) (lf 8412634130898297126964) (lf 4094074917) (lf 4094074917)) (node (lf 123709622509781) (lf 1080990362862747750) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905708437720) (lf 7969732114849716273178) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805829783) (lf 918820091930968092) (lf 10805829783) (lf 10805829783)) (node (lf 12685107357) (lf 112162668904506) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018337) (lf 1103500666699710496) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 972874283515314224) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188972292932182022) (lf 3490135) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 8486322021408760414342) (lf 9150539916047970631720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 954875277229064268) (lf 1663051) (lf 1663051)) (node (lf 15906660523) (lf 5682263784414951669772) (lf 15906660523) (lf 15906660523))) (node (node (lf 1812127763) (lf 10469212171) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486540) (lf 8486457131592242069548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 963886882651390098) (lf 1080981565830021206) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 679987) (lf 747678908983590932) (lf 679987) (lf 679987))) (node (node (lf 118757994430600) (lf 92369446043676) (lf 118757994430600) (lf 118757994430600)) (node (lf 4228309015) (lf 1116991671688183860) (lf 4228309015) (lf 4228309015)) (node (lf 16711950553) (lf 1103503963624030216) (lf 16711950553) (lf 16711950553)) (node (lf 2105533) (lf 747685506053357600) (lf 2105533) (lf 2105533))) (node (node (lf 123705863954589) (lf 1008892084881145884) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015844192414) (lf 954865381624414266) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789635) (lf 1103500667102363686) (lf 15369789635) (lf 15369789635)) (node (lf 3260709) (lf 999917871512141912) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 8264916056523206393896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512599404548) (lf 117661435084876) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 125909316706469) (lf 134703328591940) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552835717) (lf 3359079) (lf 112711552835717) (lf 112711552835717)) (node (lf 7046832169) (lf 8855473075661373751336) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 8486511192379956658252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 7969669056758351577100) (lf 1941677) (lf 1941677))) (node (node (lf 117108525670547) (lf 12482723851) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 9150620983040286703660) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106587207) (lf 1117015860944044122) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007253) (lf 747680008495218710) (lf 2007253) (lf 2007253))) (node (node (lf 85837127663781805736280084) (lf 98966515908636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 171527438237736) (lf 131953610063926) (lf 171527438237736) (lf 171527438237736)) (node (lf 6241755165) (lf 76974069186572) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 972867686445547556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3244351) (lf 1409392645) (lf 1409392645)) (node (lf 95119098552453) (lf 819747499614322728) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377182341) (lf 14362034262) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118569510) (lf 5460866824533992112136) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 81605370723245044590002182) (lf 3482023) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 8264961094718503436332) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 8412679184486756958292) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 8191102043237306908684) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256777044238822162438) (lf 16107233392) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12148170915) (lf 116560312827956) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 9150621011627589025888) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 7453376400973216923670) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 837755301054070812) (lf 1302559) (lf 1302559)) (node (lf 855787295844155546) (lf 9150548930943806783542) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451407) (lf 1103503964563554326) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 972868785957175334) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3391821) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 11275321384) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 136354475212896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 7969759126551875895304) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069697327248) (lf 8486529211176512684116) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17248952497) (lf 7453376395475658784780) (lf 17248952497) (lf 17248952497))) (node (node (lf 10805764233) (lf 1008923973335646294) (lf 10805764233) (lf 10805764233)) (node (lf 93091568025196665124454420) (lf 7896161325630509187124) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272279) (lf 1103463281693196296) (lf 15101272279) (lf 15101272279)) (node (lf 1007675) (lf 7969786158045244817434) (lf 1007675) (lf 1007675))) (node (node (lf 12819095707) (lf 9150503880653881835548) (lf 12819095707) (lf 12819095707)) (node (lf 851282596235411612) (lf 123157785346106) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1585320401323098144) (lf 1103486373316771876) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326235) (lf 8191246185913173721150) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1187977) (lf 3473755) (lf 1187977) (lf 1187977)) (node (lf 2751782949) (lf 8486466136592473571368) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 8855392030659290234956) (lf 13758980291) (lf 13758980291)) (node (lf 15235375275) (lf 6272559594774731063308) (lf 15235375275) (lf 15235375275))) (node (node (lf 10403094675) (lf 11274616843) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 8412679162496524402732) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 8486511197877514797142) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 7010456384819777716246) (lf 2007251) (lf 2007251))) (node (node (lf 85232590831888008332066826) (lf 8412471988117571960860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841255) (lf 1008905281033994292) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 1103464381473275916) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941725) (lf 8191210140623480274976) (lf 1941725) (lf 1941725))) (node (node (lf 123705863938193) (lf 85770363420700) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 963872580879171642) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1103500667370799146) (lf 15504007331) (lf 15504007331)) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 98967321215016) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 126457528238156) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 1103503967784779846) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891648401540) (lf 3178857) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92919941079177) (lf 1116985075021316136) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731147) (lf 8486529206778466173004) (lf 7449731147) (lf 7449731147)) (node (lf 15906676941) (lf 6272586616372495335436) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295474325) (lf 14227767307) (lf 14295474325) (lf 14295474325)) (node (lf 131953275011240) (lf 100067638165556) (lf 131953275011240) (lf 131953275011240)) (node (lf 52232641372183) (lf 125352782102618) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 7305703369191469744150) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397525) (lf 8264952078723155656732) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 8265060179407863906358) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1103475377126588436) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130181) (lf 8855274917277769089064) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027664488512300269574) (lf 131955757547606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726941383) (lf 8191029983444245594120) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302663) (lf 3506547) (lf 1302663) (lf 1302663)) (node (lf 102266125508770) (lf 837764094731173932) (lf 102266125508770) (lf 102266125508770)) (node (lf 1843407) (lf 963886876946251860) (lf 1843407) (lf 1843407)) (node (lf 62129856946281) (lf 7969759128750899150860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159251) (lf 16643981323) (lf 12282159251) (lf 12282159251)) (node (lf 12282388627) (lf 125356405981236) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 1117015861346893920) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 8781541974282720559126) (lf 2039929) (lf 2039929))) (node (node (lf 6375612447) (lf 10469720092) (lf 6375612447) (lf 6375612447)) (node (lf 4094124085) (lf 8486529194683838267446) (lf 4094124085) (lf 4094124085)) (node (lf 123710025162911) (lf 1103489671180615706) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326223) (lf 7010555475006696325162) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3391829) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 8486421100596199784488) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1777863) (lf 136354743648356) (lf 1777863) (lf 1777863)) (node (lf 66528037642341) (lf 7231979435594699227144) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456905) (lf 3539325) (lf 11879456905) (lf 11879456905)) (node (lf 103915460059277) (lf 7822338316140471222316) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 8855473099850629562452) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 8191264172823892541452) (lf 974947) (lf 974947))) (node (node (lf 14563942549) (lf 123151745499147) (lf 14563942549) (lf 14563942549)) (node (lf 1098981675319574692) (lf 8855392017465150701620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777879) (lf 1103473177297993736) (lf 1777879) (lf 1777879)) (node (lf 958525) (lf 855768598575562778) (lf 958525) (lf 958525))) (node (node (lf 14966841503) (lf 8486457122796149047324) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705567) (lf 136351925076026) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321377) (lf 1103500666968145956) (lf 15101321377) (lf 15101321377)) (node (lf 3522845) (lf 8191327250706466537534) (lf 3522845) (lf 3522845)))) (node (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 1026913080728829992) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 8412679180088710447180) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757540335786) (lf 7305577262904345001996) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 12013723795) (lf 11543830572) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 963864886713696300) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 8855464093750886432854) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 693636812966674454) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 756690507761254428) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322647) (lf 9150666023434607001652) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584816600607743361050) (lf 738667312957390860) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 69826438225983) (lf 7969903254934091546656) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2617548835) (lf 1008892086894460956) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 102263037837370) (lf 14161584323) (lf 14161584323)) (node (lf 59930430972003) (lf 999895882152001584) (lf 59930430972003) (lf 59930430972003)) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p39679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b6073916b895203128b4c0e722cf12ac06247ad8f5a023a864c4b701891f2e06f80c48f8b056c29c47b991561f123dac055016e01543da87b9119e23043d087cb2192019a8b2c0c501ca036c0da516390861e828b0c0db0141457e28985caa2bb036c04d511fa23e07aa8adc3f708e501be02a87a100dd456617e90b2a2af018c0625155908a213e468884ea2a70db4130406b80aa02dc3da88cf0f4201ac0028252a2a30c64062514f809a02722ddc77f0b754536073914aa1b702dc86d8134a297018406251498096028a8a3c0e7018945161ba87faa28713240625141817a0c9289fc02f011d44f6072910c8f7f1efc05b513b80aa04d23cbc0550f2d44e63da80b6a26f0154037425384a6096a82cd059062522ee46b88bb0de144d61d183e0a2671e944075131819e09fc17b87fa80d3015403450e580aa00d403446b181761dfc35890c18d7a0c923fdc05521ca21fc3fd8259001e001486050e580aa1ea43e790e4907322ac41c47b7802a02dc3db8794900b21fc402484d907a21323d6c7ad016d44be10382488f8700c402a80cf031a01a43e1810ca207440c0f3512d809e0814124512980aa0324894512b81760c72894c08b00d21ec63d287b0a24f03bc09942b187460ac2892c58509be16a42bd51238b5234ca890c8e5105b235c416511fa1ba1f8a88ec0d905c60c72879c0d905c643ca88dc767118a235c46a479f8f3e219288cc8e510e7235c43948c79192231a3dec7bd016d445e437888911d5217e46b885ea22b036c06247858e4e16c43c243ef83ae0fba889c0f70311444619683db074d435606b90d4a21f124404f48e191c6238484947c38f8623443d1510d895a0312885c4b90b8d1e6e06a879aa21302ec85651078566200605b87b710011ffe46787fea20b23043fb51038fc61e9646087a4a203015c05b90db027520ae471882aa1ff076c1f547af91a21eba80dc6f10ece406c45c50fda1f21e1287dc70b212643e63b3901b11c143de801888aa1eb183c85cc6f12172222a879c04b013543ae4688800a1af016487547ad8f6a233c3d647f3809a027a3cdc04301351e4e3f987fb0f261e6c3d0884b21ad211e3dc80b68f2f02dc3da87b90f261e5c3d0884721af435c03550f1816e11043dc90ef9182211a876c7fb10fe212a875c20304b543a61fb851f088d439e07790d8a1cb019c0018132a1c707441f550e1894e031286fd0db016d436686c80b6a1bb23043e550db8f9623043dc50d98f76414409948138f36204a86bc007088143560d290aca1a7015c1a98397026620843e3c8cf0f8d434602b8033019e433e03390af816e42bc3d047d591561f52866c8af0d8d432e0eb83eaa19309d41358369026542f685e87f2a18f070409950c5919e1fca861c0bb07d5210e46788428f6f23443db47cd8f9a22ac3fc50c18266019c85fc7c7217b233c3d050bb91a21f0a85cc8e3117142de1a9803d044942d63cd87fa84a71fec05b879b0f79092e125801b04a542ce1018258a16303f40c450af919e1ed2856c049013542ae030820504d542a6030820504d922d6363879d8f3a22d2853c71d0f0642968028746a14700740148248a143037c190509f8e2e10942cf85088e9b1c5c2a9874ca13b083c1088706a1371c4c2b487488f3f1e7c466509980f60aaa84bc147071142560b98196a1271c74822481791ae205a848c3d3023a423e38c833306c142360ef83eaa0fb1d9c2ea907d11a9422e39a906ca1131c4c3c48748a10f410c015508580960932841c7290f0942061e7811d20ff1c4c19a8360a0fb235c441507b83e6047c0d750798e2e13942aa85a1023e142a822c7530f0920663b39045103141de38b8335024a0d8245ec8bd0de11f6e3ed88619192218283ac7130e621d2a839c879111220c2438c8e310e141c643888e3118541be071831ca0db1c4c3a4506b8a422174434c8e310d141a64648818a0cf1d4c3c086c511c2238c45750658e8e418e2e89061918e2324442505f8e2a18643bb8508a0bb082410383b8a0b714cc29781068a83100c2a04c9f993e416c329865f1951416e6568655194d327e6518ca10cb2327a3a8c78b0ea141663f988cf1019415e1e683b8a0ab41043a74835919e20d2829c84920a322ac3e6504f87960cd41af504d83a6171a825c68520931c3430a90478ece223c822c8c911b1410e104820b0e0d410639985c0a07f12e4062503d81f613ba81dc6fb0e0214f281cc1d30b8540de398874ea06b02e405f81faa0672b6c1e68bdea0631c4c3a8502f81c60c8a2f1c111045e00aa2a0c4af08f514ee2a086fd0a7517862f185e10ef940b638c823d0c41409e22c853a8b8b0ff481345c18b8a030c2e0502b83a6177c814c4ab0b8d409e2459025894e11ea811c247046600aa810c6a30dee168c1ea877ca03f168c3be501d8af21d9c438901b91c6234a80cc20d057d405e462888d91ae223280ac2cb20271d9c40488b711b5404638286fd04ce0e22807c7050dfa07540eb8386a01b190c7fd500b8b0a15ea804c0fb020a06ba803c4bf09a20312802c8c32007238c4704cbb997633442a48cf89977152c2a68cbaa003271c1e18bdc9fff0f2456c4ffd89ce13a40154ffb841a09ca7fcc5850eaa16a426f85789fef1a1c2c784829feb3fd41c98b8d0a962e427faca490a9629323a3c70b0e8d) (ReplayFast.packedGroup 6 0xd9a906c4d50189482e26e857e87df0ebc1f7520980b2212c87790b5108e002c12d520781ae0312902c01904913bde77b81c124093bde9038ef703923d72903c1c70386072c77e51bb81ca46ea902c1c503863cb2901c3f7240311048b18066a3ff074c072916691c7015c28f88e320a604ea8fec7190e2a093a8fdc5f30cf1023e3de883b07c100ee066847f0076023a8fcc59d036947de01a844122c601a28facee10c5e3b5a8f9c043013947c60ea80fd030147be3518496a3db0dbc09951a5811646940f451eb8ea207ea8f4c1bd220514ae0a7852b02dd479e07b81cd033e06028f2c24b07a6478e125824d066e0d828cdc6932335478628d813a901317ec40446398c7218fc38351df8b421df28eec407080a1c1a8edc3d306bd200604082ff0746200285ed0bd04b542ce1ba90b30f9a09628ecc03300d9475e25686baa3ab229c43a8578a34706e48d151d38da60c928e8c33306bd473e076810ca39b12d422b51cb80be076c062408d8f6202328e4c6950cfd471e2f68618a2230fac1f683cf222145e602f9178a38b1b4c19151c383ce1f8c3d280688daf1b5c36a877ca38317a430951bf819246f60178068a377177c0fd51b98b3e1df28dbc3ed22230cec1dc47b3811644443d951b583be45a23f6c1df207d089e10082b30fda089a8d9c6bb0be619fa8d8c55109ca427a8d7c3f3087d46b626080c4a3571adc06251a981ea053a8d3c1db00be44328d2c7af0fc1043601e83530219468e017818f220546862c98766a33f004c220519d85ee18ac36086aea33717b433f51998d2219fa8cbc4ab0b9146561b890c6a3270cac1d24493a0a200520d4c0db0352124c04e51918a3e04ea8c7c4a908ad0bb634b82ea85d30bb43bc82e8a3071a14452516d8d2a1df28add0470c2521be43786f0a27f1e9489b510f81b6443a89dc69705dd44e61b483eca26310041ff8706a253071444450bf80ce42fc86348038f1240c23f6c7ed100544463f281e6a1fb235444385d0a1f7216c46a438b8e760e121c1c3830dfe0e2a874c25f21a343b422050a78e8a0e723dac0610f691ac625286b08f5b01f43d6425380b2094a841c75321f91e4e02d8792a0ab06ec86845e38242178a158c0810561402e17c83129fff020c8ad45bb894a16ea471c49d21d11f0e07687c291bf1d4c87d48dd80fa44a246dc71320a92366071832491af06ec8c148d380c645b2468c1bb2275233e0dd9130919301f489f48c18eae444245ec753214d22de3a9908280cf0154033406d80aa01b22c0c7550b0115f63aa857c8af31d542bc46118e1a1842309c70d0c25096602c8258811f01f404742b381020aca0bbc07f02ed05e603f81788887016c221444180b61102045c07d011510fe02d843e888f016c223444580b6111212ec05904b9098602c826084b7016412d425f80b2097a09dc057027504d602b8134826f015c09b413980ae04e2099c057026511c60418470811b01f4046409180fa02421abc71106ad140e38785028a031c3c28044ff8e1e13fa15ac081056911ce04184728f031d4c3c043a58eae0e922bfc7550afd15ee3aa857a915b1d5480543a98eae0ea21d3c757074d13f638784fc8f071d4c3c147878ea61e1a455cfff138d185638686148c1b1c34306460f8e1a183a3a4c7130e91229e46488bc81e72324079489b9192226a436c8c910d9223e464888e914b235c469485791ae215a450c8c11141209646088248fdb23043f64889919e44e23c8c8cf0f2120fe46788a6906720fc419481f907e207a405c83f10151f7e41f87de910f22244434879911221e2437c88910dd2196444886490b7222442d47dd91121f7244ec8b71139216645b8858912322dc448479991c61e6244bc8e3112d20f641e88a490ff21fc45648a390fe228a414c87f10511fc643f87f090fb22ac43e48279156209a3f2c8ab0fc91e5646887949083234442047eb91a21faa3b3c8df0ecd235646e876691a723543b348bf91a61d9a45cc8db0ecd1f0646c87668de322fc378479991721bc2079c7c101e500563cc80148f2b1e5400a47918f220052881c0cf00aa440a8acc05922b1431e0778057218d41ee2d0907aa24b1d5489247858ea61e123a6c7330e9941fe1e5907ea0ef0f2c83b47518e261d4281bc713206d186e38a861a86c71c641b143658e320d92806c061201909ae030826a84e70184139426f80c209ba136c06104d909c603082708a171c5c285414f80be053a30cc7150c31188638a86208c3b1c5430e461f8e2a187a288c7170a21143638b850c8a131c5c284450f8e2e143a1b0c71906c10d9e38c836686bf1c641af474b8e261d2a3a7c7130e9d46363989088a09f1c648274ffb80c23fea881d10300cd20262fc802a835b22dc40441ab835a1dec0d547498aba1ccc3a4513585f2449e069830c8fef0db43fb50b3838601641ba912688af018c22b47fb84fe1fea41dc87f10751fee06887fa8fef0c0c02c81c3226a1fdc859518b838246261b887fa8fef1fdc460883695eb16c457a518788321032429c83d10a5461628d85cf1871460e0758132a30311ac0b4517f804e10e28bec1d922d145ee0128188a1a703ac8695179839e03128bbc029087145d609f8106a2e708141265171828a14fa8a9c4530a7d200640082b48f7701648a940b78f7602da8b7c39317bd)) (q (ReplayFast.packedGroup 6 0x3240458066a74b04140c453a3819e019a4d0c4b10b8d25b634a85f908ee19e24b5c96b12da2604110898892db087410f89a092d725ac4bb822312d94e8618e869d06494e7e5c68b910a8e2e2a9cec1db07d94e6e1028272a7330aec17552838bd24b04353928292af1a2c306494f92ae253c2a5894a92af15342a48956a6b318bc9ac53978b4606d29cac59f0a1d4e4e37b86f30a854e462c384dd09f94ac695885d68bb317642e147b38326032c3d9538f89de1c1a9c6c193031a3a929c5c1c92713147c09a538785ca0c729c2c5a1248d4e0e380850ea703018c03087370c994dfe1ba88ce8c631a9c318537d8e0a1bfc2a150d785fa435a9bdc1bb03d54bf62c392fca6f317ac30d53778e021bec29f501f8e32407a9bac5e90c19193e18191448c97193c37d864aa6e71c743c052d783824b5a9b8c2230d1a18529b7c58d0ba54806009800524014db608481e102c94dae34c8618a6d300d4034841710821e8a990c68d26414d9e2c29082a3ef136c27e4ff387e647da7f6c06300be139429f4e6780c6017c02e8e691c7e14747334fbd8aea1d3c2ba8feb0e6240c43c48fbd12653fae06080bf0b8d04ee13087cd02753ef6060806300c2188c35d8fb39fd63eec7d986291f793fae7f98feb0c563fb27f9c62d0c5e3fca9b2c0bf00c2017c1c1873507120cec1f5529987aa4a6280fc3d3203d4d8e169831ca6c317ac326535f8cea19dc32347938f26096a9aec7010e0a085a9adc1ff26b30c1412d5357803a008c0148ffd0a194d5635c93538be6191a9a8c48f269f0ff423d534d85f60334423534ba13a09aa9a4c3cf203d05e62bb8178a68f015c0e487bc8817102c3834531820214c40a753458aae4ad4803534380be03129a0c8c5111a183299fc71f0e8d4cf6272933b8e761c1a8c7d18f08d94ce62b4909ea66f1c743a344f78dd613dc30950f58b1a43d2998c3c926614cd63bc8777036206bc024809ea66717ac30c53318d1e022445c885909114cbe39d8538a65b16142d68578a1f7163c87d8ff6a6570f54351809905dd4ca620e842f00551f6e0ce87db0a0145fe00c917ea64f01340515325911e22ca85ed0bd00cd4c8e03d82ac9f0b0dbc7c24f3190d2148a78ccf3106da3c62990c21f0c294c7e2f4870d20354c7679683711f551ede1fb87b6a6374ac42e9456f8ade41b22acc55924c54c668018782a62f1bc498ac86509f94c4e03d816aa6231a94340530f8ad6142a986c6a50f054c2e03d855f08a611b2984c173074d4c1e03d816c9037224440d53058e6e454a981c5990a9e491a980c2c705863b1a97fcead058a3e3a97ec4dd09fd4bee40f8866a5f322e43ce86c4916b22d445c52f79172224430652038936480a97ad0f90f054bce2d6857a91933d6c7ba818f1da11ec601780690f6223223cfc79f09fd4bc645388e6a5df1e7445c5225a44a1f02976d26509f94bae3858747118a4ba644688a50dca183a973c1911d554b96106826ca5c7081414e826c842b1b7c37585208427084c10a8706a5c321cc44185d2a5bf499c1ea809ca5bb172405d84d6a2ab455423952db81ce135a96cc49f07ee18bc22352d781de436a96ac3030396211a13cc27903fe0892969c12106cd4b4606c82d7013d4b3e0eb83af03014b363928782a597038c964c1d101894b1e07181d301894b1616992c3840e0afa72ed2c31cba0a0c7d152c3852e09f414a8e54a5831a1494652bf91c2230a7f8cff11f6e18bc7f352bd889600aa95ac05f25694aee3ce88caa57344642bd52b78d021a5423d52b580c614ea79fcf3d1e7e18ac78852b38c8609ca045c7b101154ac644388d4a55f1a5433d52ad81d603bc73752ab8206062286dc05721b54aa6029802aa54f17d4952c7390e0d4a8e17a820105860aca950c4a30c52110294fc1d501fa053a86fc1bb21be04e294ec33307a60d8294dc3af057d40168029044a533168c04c81b4a52f4a5c94c8a290cc22dea94cc6650cbe288a94bcb7f144e198c5bc529589721aea949c765251616c442e9291a0061e022b9c5730ea14a3e1b78f12a51b17a4307528b89b6151c27f52838c66225c44550f589b64a0a3afc7630ebe1d742f490f4a51316c43c292878ba64a1644388eaa507151c3c284ff10c2239a940c5730b3a179293fc11d06c149f60928360a4f716643be52798b32142293bc73524eb1e243a5527381ee060292dc68b24b549c628487010c3149be348877ca4db036c26b526b8f121df2934c8b90f3a1b2a933c0db013d499643288d4a4c71ccc836526190b2121a92fc5ad0b0a174a92ec85f111a183437584fca4b7105424345818b6a160292cc33506c1495e39d8542a4ab0ccc91f52538e760e1a928c42b249f1394286524d88561442925c78d0ef9492603d816ea48f1394285524586660d8a921c5630a114906218861ea47f1cec0a38386a47b090c827523b8576415a91cc5ed0cf148de1ec83b4a46b1f7446a52338e76051c918c55f0a7948be44185d0a45b1cec0a385550a7948ae215905ea45316b42be522790ea489643084fea4471a1c24252218be217bc015521f8a9a13fc08481b503c2175a905c3cd0ef907de2c3920a83df07dc0f780c4a43b047c285521b8216066a90cc2bb0cf5485e45f832b10560ea288dd11b0e8d485615d83b2a4270cac1d45211810601f4242520f8256) (q (ReplayFast.packedGroup 6 0x532c4cb54df878e537aa6ec59529b9542e300901aaa131a2c20a92ecaa0f04241ab55058b0e164c649547ba8f631b2a81c5870b1a3112a80c8d5203621941a684fea9ff137497654fd882a49729f3c26727cd53ee1a6901aa9f31f04447834d09ee406a644c5870b2616346444d198b0e163468c54f786760ee4a508182a9eb1bcc37a8646a36f060c8db83b6a9e7147c74254f1911e4a32a77c8a3109553b62d88780a9d7164c45c54e987222ac2a73c3290e5a1e62a72c7390711538e94594e190ba21a41b78522a1131ccc844536f8b624dba976c70f25d9537e1e28986a9bb16344e054db8e76051c29e54d982e20f641dd54d786360312a6ac73708a614e2a69c7390e95102e204840aa9a31cd43a554cf8a92153467a54cd81ce0c72a65c3c9154953261e28acca98f0ca41ab53e78e724f9a167d013059d276e04488d510b6121a4e8cc2b0b2226ea4e6c9d1298e27342c789daa98f16442cb8c7093a3164c2c6859513a15316025809ca9834ee4a6054c393c2165c63c54c1982a165c4dd5477986651dc59b54bf90360d5aa5bd4b706ad52f64e49419a832265aa5dc655267d52e61ca8a4ca96f1bbc28054b58e42310aa59c391173552c658f8393143d52be18b94ad855a47cc17954ab872a2912a54d3290c31207640e881f10ca1d9c3738500a4cb499428154a78e6e191aa52c33b254d528e2a58ccca36f060c8db4ceb89ba136c67554a186760f941d9549f876652760eb8182a937411c3075499812e0bbaa4bc947122d52563bf8942a9273ff4284850b07fa045c01554918bce1862a47c7270b6a420aa46d2850ba1522e06183eca913174c830d0610e8d521e2d88ceaa90b1c2c3868b7aa90724f41c8890ea90321cc917547f877e2f7aa3ec395149551ee1ca8a56a8f30074127547787222e2aa3ac391171d51ce389878b0ef951c6275802aa8df140c27e835309ed51b60a393dea8d7042494c540781ca07b4062521f8b462314466885f110e487a9fcd3f9280d51a639b8538a8cf09dc3194611a1721842a32c50128c72194449546187fa1862a2fc73907095176a268b44a8b713b401554598cb24cfaa2bc427266551562078618a8a71a9c32c88bca8a3075407e8182a89f103c999544d878e2722a25c65f0d8d5126430835109fd50ce2f59432a88f17a4329868525ed511611c8620a88722c436254418e4a1a9c3c0543f80f611b2a1ec273055150ee399855d0a7150e60738324a86f0f941c3543585560b4c15454338e62191aa18c3c7137d50be1e389c6a85b294c1c78b96a8570f1c4e54cb38b5a16c4659542989ba4cb2838c4dd265a15348389336a84f00ac1a1942589da1c1aa11c5b519ed50868348874a4d71c4c93553c7a78e05b2909c3bf24254dbe3c2928526dd507e43288cd266d50760988522a83721748019410a8330e444d24435886a505e122861ea82b28340858ce4a8271c2c3878b60a8231a9c966540f839a031286fc05721bd4fde2a593f6a81b15143a7540b8ea622944629336a81323143a35407965e0f0c4cb540582d211a40b25403966e0f1c4dd540198be4ffe1c88b92a7fb219494553fb88be192a90bc3bf0eae485a9fcc3bf078e26b29fbc6a70b6242929fac54d0a8e2da29f9c1cd03f54cc62a38fde8fb716543ed53018b2e4cc28d2c0cb234914ae0ee852a9003070c400518b8506462a941c653250518c63928630a3130a0c8c452ffa6024bfa9a6c07d26994b5602c92d4a5271c9c94952dd89564b72471c1c911c542ce18190b28ff70bdc3fd5095878642529ccc697273105e60e28178a67b1c5c99e51e183924782940c1f5250109e60198278a3db071c8f6458189be1602914c58524514846343921085630bfc158500b81a6402a2ddc49f08e5072e0e585ba91bb00bc46e48db8ea2236a921c59924854fc60ec89a0a7df07640c1527f87a649fa960c65325814fb60ef83eca517163494552df81b64b7a8ddc1d32375235e02b88d6928f0efc4a353dd866a4f7291cc69324714fae0ec93a48ab31e2c2ac41a9809206a24a2c5850b1e25129f4c62f0f25251e03f80812425240e48489030e221a0c041807d0d2e4f8c4a383c512014f8e3a9875512c141d601482729293088c167494791722164242490392061a7c48d49039262240c34a8691128d240e4a489030d46246a4a4c7110d0601f40408223078a0b3c40593e30d06020403e8223078a0b3c403888f0ed6183c329865f126a41d434a894892071a5448153e786760e129f2c57520614f8e3728766a7c3154428453df8abe14ea9eec3cb07654f6e32b821f0d1a4a329ecc0250032093a9c3c0d9270d4f5e102826ea7ab1a1430653d38e0619329e8c5ed0d26186a95bd2b70cf5244e1b88912a79f1c141c453cd866a0f2c1da53cb853a42aa9e4c3f308854f1e8d4816ea4030b0c89a4793a4021e4a9e2c1ff04ee09629e1c4b92783077c2e353bf809e04ba9decbd1078626ea5fdc3c3137927b64f683c317f54eee42f84fea773161c2ca8593139d4e361e383c9155d4b9e9c692e71e994ede2cc850aa76b1cac39087271aa10b8e06c82e306454ece39c85eb0c8d4ec615193af81be0c92654cce1082a32a2045c02f01154eb699286c6a3e703548f953ab840e093284ac58b21294ea62fb802aa14b1c748528780a74f16342a692ea8117) (ReplayFast.packedGroup 6 0x52062d694809003080c40055998b12523aacbc05f017e0fac1c155658d0e446aa8cc71f1a115186a589518886b17b434b82bb0cf619fc259843528c211eaa8cd599168910d62f68697057619fc33d83d50132168cab28435265611dc17886d1047208c419280b901c600ac0bf81b0a963565ca585505aa0a5462011c01700460174031843908d9556e1e2955aad1713742c395e2a96b4cdca5a8746ad130f1456c56878e3a1c8468656858dfa1422b41c7251a0d5a0605d83ecacff2c5c1118b7cacfb088c1108a1ca41b130c906567b8e721922b3cd63f06bd580626e9600acef59bc6365675843e4122b39cb1904462dfaa21c88d2885578eaf188beace31c9c88b8780acdf1c9c3948bb68adf1cc42b752b98e4e16d426f92b90f0159b605e85caacd71cd42b7c78b0add59a685c92c0accf4b04632566589ba137c65e44cd899a12f406256638b42142a842c20721095986a67965f8a9632daaf3d5e7188d4ffe9ff8b3eacbb047c98755278e1a549ab2dc09f036159662c28c4cacaf1cdc38393a98bea4ea2ab8c3d92ae215eab2ac5f704ca1932a9ed53d0055546e2da951aaca7107c2875117a22e148ab28c6ef0af5590e0849642ac9f078498d564d89ba546e46288c310e6400ca8d857aac97131c59a564982620e0ab23c07b05513cc679888c2ac8b1514b21c40f0a21491e2a89246ac83103cabb563f845608ec015563d8e72099c2fa844d0c9952cea598b46ac770ca439488a6ac731cec84b563789d617d4a94563589d64a9ab19c4c7184551d6a3a8b3a951319543318a88ac6321a4461562f8b5222b2378c72f06521bc298cd5af091122be98c88aeac5b0f64b154d199a323352b15c72709be16d495c9044aa97552c59e4095812a4e5ab14c88f2581589e194872f114d58962c685851995154e2a99246a50f4a1c822469b8b461a6aa69c78929a5588e37088acab8f1cccae35621881e184ab0fc5750e9d55f6abe8b46ac3b16b42d88cee95eb16b457a561b823e15b428555738b5a55ca34dc69b24d558661e28ad4ac2f1bf43a756158e6a1d3ab09c11b012a06ca663c58d0b0a331ab08c58d0b0a330ab07c2570c6558362129576a28712ec8a1560b80c64322b04c02909dd581e2a285d2ac0b5774ad65603a8c61852b00c4db186d57fe084854509fd57f629e853f096a171aafdc40f26d549869308876abf3039c19155f789d6408aafac0c309ad57ce11e904eabe30c2c52355ef89d6112c20655ed866a49faaedc8832bb552062c294810af157ae18586c6abd313ac38355e78b5a13742c683350a9a577c43a88e725e6424caf2c17107b24f32aefc8612bbe13faaf1c8710af55786093824706c9577e0848360abbb21d44309390abb716c42e855d98b625102aebd5ab2bab01340d955d3914619aaae8c3b52b9e02ec0e89334ab9f0fb41da55cd885e1872ae5c593193157261858a4cab8f15743a755c58f121d22ae1c58f0b1a2d22ae0c8a511ca1e02a2cc1092b554aeeab592bb28b156ce39b95b2ab7f55ec61955bd8bd61872addc46102cd56e622994a6ab6f1ce4ad955b58d324de2ad9c4530c9932266448c70ab63120cad7c85910c556b626e88acab5706bc0d980d7013d31c6638858f0b0a31ba638cc710b123302ad4c6e125d94a9638a85eb25494bce26e92f2ab4f08fc31055a5aa7e2d12ad1c7230e3e2ebaad0c5f1045a187aacfc151204d56762c685871a2d566eacb959997320e3c52a5597872a0e445165595872a291aac9d585076556462c28cc8ab1b1614ac6558f8bde18625e3c71d0e461c7c5e3507b8b42047c83d87f30365563689285a92901562e3b58618ab134a7c0b25587876a56161a083430055560e3918721171956062c790fc91c30f6447053e189ca4f82abfc5a929023fe2abec3c515b9439e02b90e6aaf710acabb55798b62152ca469372aaef168408f95758ad61442ab9c5b1186d55c60b883b4aadf1cd42b6874eaadb16d49b9556b8d4e1964362556998ae0e445c85567885654aaa2bc69f28ad559638a869f269115fe0b8857eaac7158481b55618aea40daaafc7330e9d53fe3aa94feaabb02242424d7f811235faaadc223209155662f492c111162244801889711965104318851928b1555e39286a70b624a42aaac19f0305554e34e920aaaa31a64310554f89be15e2aa6c3c515ad552e1e28ad2aa4f0f141119526a90f16b4a4355498f1215a48185547aa8e16242c28c9aaa8f345c2c78c90aa8b41a4aa1c6ed06ad55061e2898eaa7f0f1456d553d8e7217dc383553b8092036404d54f78b6a16b467d4b6d867653dc07b83b8933b26744cf858b16d926762c28591133954e6a9c8c1b0b123112a9cc5850b1e3062a9bc9bf0b0a270288dc70b223554d62da8cf4aa671c0c1d955318b16164462255278f8241a444783572a4e184aa92d52518ad54be2f8822d0c3554b61ca88f4aa571a649994cab8e3a1c7c65555298e6e1c1aa93c40f0212143aa92c5911391548ea9189d70b1e27f2a91c5970b22326a64acc950b1e16444e9551faa3e306ca90c5971381547e2c785911371325664a859713f15476a8e8b4d0b2e267aa8ec58f0b222662a8dd093246f05c491b55199996162463d5063a0c64cdaa8bc31705e5545634688a4a62b4c54449551389ba544626d8cf0aa1f088c1108a12aa1b)))) (q (q (ReplayFast.packedGroup 6 0x1524a0f84feaf5b0cccb7fd6ff2db95eae32f86852f531c3497586df0dba526abd3c1250ad61432bd2c699047a54bc816861b06c61004028811100554a76095929ca5e34bc482256fb8e325beabd1d28306da43dabd0c5f30c91556632c9558af3f3ff4284579d855e464abcdc6a511795e663bd850aaf2f227447450f7a82243dc960579587862292936c0532dc91236246926caf2741cc2bd55af8b26151c7fb95af23ed5e4602f958701fa00aabc7ca57168e0e3c5cd578d853e42aabc5c4a1235d5e26070805d03be459abc3c49b07ee10fabb6c1c1026946460e49190ab2f036c253848d21f7027400e847a9f7b1a5c2f682390c353ed62f6867a92c71e9c03446038c06089a060c0c12906241c030805f0722243c4b195969ccf17cc90c40c1818224f24b1c33b071103062ba805f00ba03040b5419f8d0e43ea060c941018202fc2e48929003e005cbb6812f124216c47338fbd12c6017c7a380611f6a01740b6828306e2067c0d28f631dc65e16064802f217d5db605f80b900be017408f81fb02d9520ea4189292f02152c2a689212eda2472bc1c545243a253aa41d4832f0324a449e8fbd0e665e0aa41c9072f0224a439f94832f0724842d88940a9071ceca41578192521c2c030805f00ba241c1ca839111ea243c39c8383126625041ec87532126514c472893705560c5c26388ff12320f14347858f11495dfe07584e30a455df633d82af24255dee1e783b4a43b168490e57798b1e1742bbbc173224959762d0965caeeb0cac1df83a6aee70c24152577189b614828e1c0cf23855dbe215936a9e2b0dbc1b68f14aedb030402f805d0aaa05b482692b4aed7411c4ab564d8b5a5932bb4c5950a055d9e030805f0e061bec1c457658eae0cac3cc479f8f3e1d1abb1c85f23ed48561e69214aec30aec9ee575fa4320aeca9952198d2e48629b4c3f326d15d76215933292c7144c4a789530a8e258abadc64304d95bde127824d2d330f44847542ba8562d1a941c72525051fee1b887faad231a44b7b561b81325a42af0c3d32d3154362d0961aa9bb0f4caf054cb878e532a4e8d4dd13a1537ea6f950caeb31a84a2252418d3e49029ccc3cd27314a063c59280a423163c90857118d425c4292cc3cb24b15d5e3a98bfea90b1c44a4246b1860e1ac286cc05721b1434631790d126b14b5e03f92d6aeab011c84355158e1a5452ba9c5d1250a4112ba8c317046a0ab2974c70d25d15d3e2c487c0ae9b0f4411a835eae971864a979328ae930f443be5747829e0ce41b057458ace4edaba1c235209d559632c9564ae8301ec0a3855f02d552463e0886109fe4bb41a6840f2922406a95fd2bf266d5cfe2d688b6ae7b19ec80c8650ae77052c1c45739ad625b02b9bc13f07115cd60a394db0e0a494ab99c29f07115cc637e86ff020d5c26ac2802b021e05fc276970881ab035404f572f8bde108c30c56f9adf230642c98c28ae5b55a459e54ff8b0e53faac4d58903555cae1c1829d0c365ca638186fb070d5c9e1318216ae4b0e14b91c14307d55a0e38e9682ae431904383571f89ba1402b8ec5a70bc95c6e8718164ae330fecb5857178e721932b68d5852da15c560a2816cae2713a40c456d18b423ff4b68802aae2317c4118861aae1f136cb384cb5a9ee32d468b570d8be25bc2b85c02b02fe561ab84c141020d5c1e19d9638abd31cecaf45519821e45d29dad3b52a315c1608f81f50ace17940d593eb0a1504561238114ae074f340e895cea95752ac59a55ddabba50a2b80c2492dff0814b1c547da8fa2ceab7ec68f182d5bee19992a6adf3161c2c48c14a4970f3c925557f8b0a55fa5ffc7550eae2ffab7bc6b50cf5509639b9424adeb1dbc0da56f3ade6334c2c78c78ade716342c98c9aade31a6430d517ba2f60afab77c1df07695bb63b786d8add72b342c68ad2ad7317b430d96b900a61862b74d0c306395b9e0eb8188a40b009490256e587fa00aab71c0eb0269464e1df9192adc3102423d56df8e0a0d82afbc71526761c54b6095f6acdb02ecb3654138e22504ab41d3b52d0504561e981149fd73fac95a56dd84da58e2b6dc51f25ad5b662f686992daf19fc10396bca6770ccc99d56d587822302b69cb8f0b5a2e42a88d6652a223322b68d6a1022e0f3c0bf810702b206ba08ad0232d6e0452b67c7392d621c1ab66c68f05a15b2e1fd96b6ad932ce4b63c39514915b16aca8b36ac4b3f247ca82c31f853466b128d18ad870e240808706822b04541b056c18e765092b5fc61b0e060d7ab5ec2bf0cfd5aee08a802aad7317b433f912f0c355ade19b83390055401638e933707b24012b58c33d2d615ad60309596a21f013488756b383ba05b2582c13f02cd2bfe5858b050b522bfab58c33f00555abe1ed8a38ad5b06840d1816ead572f7c1ed8b98996b16c46784cb3996632d2b54cc59188616a462756a7a9722cf2a3dd47b168d5a960bd810f03da06aab51c73b09da0cfc38356a18b423ff401581170a15492e2ce924aad3f06d40d981ed03115a760a18166a59b1e1c9668d230b5a34dab4dc14707055a6608e8366a42f1c141c24cc18e22485a65accb50b6a3302b4bcbd107b62e2ab4acc4d0b5a315a72ece5d05360a5c1428e4ead2703e407d8706acdf1c74b3756918b4647bab47c93d11ea1974499568d872a294aa5cd4b918ad) (q (ReplayFast.packedGroup 6 0x2a1a27cc109222a5d042a28cdf12f2008c37987130e2e1c6437b853908a651dc389871909f613e4384854d2e591c266aa87130e121c64632895118d22d141a891ad8d0a45962f492f6a22b1c5c6138cdf0e2630e46bcc54d188131fe342868718fd337e2a281f503e2401c54488f092f3133c4bc4cd783e216fc2f249798046134c13a807b098235c4018806d0f421f1c66b8cdf129f15143898717018a25e44a7895a99bf06dc0e796e31b71335e03d85452f812896a0380c503b25ffa511c6f30dee074c0e7853c92f32a248d6490b8ca63382011c5451216252c3a2802292a7336432a8cde92971bcc37b844f095614e2011c02300f615144858a8902121c5438987170e32254c66d8b7b0216280ca038167028a252a4a9c02300f615144858a8902121bcc37b895314462894229853d02ce074c38980c5280e134c4bc4a258a8a288c2278453151205142998a2494472a2408486f50de61c4c37b853f0a720514255894b294e5ee44bc49538a8a242c544802312a6288a544c6f30dee017c031853e9447151437986f7144612dc544853d028a289666b97b71449335e37985450dee14f40a281090ee61dd43898cd70ca6031407280db09a606d45064cd78de6151437b853d028a04243b987750e2645945044a89944601ec0848a878a6605aa4bcc979144b1c4c38b8719144a194c672810b16fd289638987170e3233840858b7c9447042437986f70a7e14e40a081450956252c89e86f70de61c4c06297b901b6060c6bc89799412194c506494ba80e252a4a9c90b0a8a1bdc37984530a7e0514011807b0dea4e04084913d02dd252e3b98775222a06d2485c7132ff1008e38a8713004623e44858a7b14ea153432f8a73099e29e2485c90b0e263102485c7150a9a19943318cf5099e33fa47cc7130e2e242c65e40238a8a23e401189530a9a252c47c87150e261c644bc810b252e288c66b8655144925e638a89770cbe19544bd8cd712f1252e08486f30dee4d0c29f805f0e2a1c4c4a58a97099e2a2454353438ee61c543b4934303ea179429995baa6872a1c2298a8892a7008c3898a54929704243b986f30eea1bdc229853f12a614e2011c5450046252a66bc6f30dea114c32386f70a7212e429f81dd09a64d0a4b4c0d90369008e47c86570cc6198408487730e2a1bcc3ba87130e321bdc0118969152e4a5c229810b0a7e14e45068953828a12ac8b2402382121c5438987170e32130426984c70046254c5be810b1412031437986f7028a07b4add853e92a71bcc37b84530a7e0514062494b92962546389871518bd252e2a288f90a9a1974332894b08a625424a5c6f70de6151429c853f03ba1c544a584ab2685254638a87130e2e34b42678a969297134c2688d2e91f31c5437a86f30e261c5c37b88f912a6336c4a8865d0cca335c4a5983519b1254e37a86f30e261c5c37b86570cc619846708953306e339247cc7150dea1bcc38987170dee23e45348a6f0cbe19545368a6b306f114cc1ac53f0c8e14e40ee84b92f6d252e38a871708a6335a485c7150e2e32dc3318a6491e31c5c38c894b11e2042c48558338e521d4c1ed83c325e960c634b982f8be619eac16c2bb057a0932b07c72d2c1d60ae38b83d523bd60a692e9408b04f01240515825866e0d7ac11c6a104864de2c10c2390d42186ac0fc59f08621422b9cd7390055607625c92c6b03712e425891faaddf0764b7758198eee1de40d858178052008400d83cf2b2544cebef828b2265605627298138e76051c29f58118b5a4dca832c7210b52419288bc727222e4112c07c4db0e4e1e142d88547222d5e7e2b3851081ab1684bcf404380860352c06c04b24cd0b6616c831ea45b1394916580ba60616642a780510a1141ae8fb84db20d560261ed832d07495a462f99690b00f1a7c31058058b42143ac01c6530d4e1c9483358018d6a47eabfec36d2ff95ffe3ba8773035d5ff6181825ea1db097c87693c8a42f1bf490b50e98c5a0c0c87457fb8a325fe63a28c40afef319c5ed83db17294fa625193e89f4703240334f839f460a5c14882851f053e8ebfb827705123e8abfbcf9304fa3e22bfac267054d588e2d6900310e2588c3c057f38b3e1442bf8c70f0b2a22926bcd7f11b76064c6bc57f1832206346bd57ef9d063ba40c78eeaa1a339f473a8e7f094607fc1f990d0afd7009c0a74a9b87e6080c25190d0952f2a5cbf58a931536194c54c57ed952628a41118a1c9a83087410f8b7a952f350454b8a910cb22a3a54bc6550cbe2a5a6a0c65d0cc619946a057ebafd6351c32d8d42afd7195c3308d4cafbf00ccbef57e9853244dabf3c7e510215f960778134afc7084c15f57e180ce44ce899830cafbf0a2c03357dd87ee126c22057db8202053abecc32d074d3a7e040807f1d3d185e30b97b4868b00a401383452261447e0dd911f02653c1e1b68f06afaf011c12782490d421862beac38f167940a60ee9028afa708341354d2d9a5a335c2a68d42afa312bc2018456af9f18ac9ad87fd107a19a2be6d20908825f2e006801304a55f2625285d09f6b1a4c7da57c7894a1acabe2c6550c695f0e5c4839116695f06084816eaf7f051c0b657bd824a0d9abddc45123955ee629c853f03ba5ede26980c4af6b014c12857b3ad6e00ac0888360af630f2c1b257af86be1de430d541f89b6) (ReplayFast.packedGroup 6 0x36346ca8d7d852618245274d7b80661dcc3ba818b036223746bd8d950526337c8f48d8899bf075c1d783ea929f057c0a88d7d03a2337c0c581f511ba364447c84c1129d337e38b8719025e005c66f4d7d8de61be4389871930cd337e0e88d7c951f130c0fd48f38d3a1dd40c9821905e2015400a8319058223cc6ba86d300fa032446e91bd1b52062c3d08a8f1b3646ec6d384a519be36640e28889060e0c146d08d9d03a201846bed20d03f5337e26793f2951f062c03e818f1b324b3c6d081bd060e222425293ef1b4d23ce0c983170632019437986f90e261c64a308353051e130447980c5028661a40b24a6b81921ec20c9c19305a629aa0c9ca8f0326015418c82c11afa01f4064802f00d21ec446e87a103161b4c66f91bb1bce37646f0847f094a377425391791b5e07244448307060a375c6ea81d12295368e024812e951f0b5c535c6f50d3a1b4c33d4193862e064c06780c91b9244746bd4a5f80a204ba0c9c6f50d3a1b4c0c98a6b1b91064e66f86d30dea1bcc18b869d0582297c324864700c212a48a8845f151e376488e820523fa363402788dd0326368a547c6f5151e0b5c33d4a8f806a01945478205279647f4027969c951f06dc03087750582377c1788d7d2fa601a446e83690f42063c3e38dbd028645f46d78de10a3604e252fc6d30dea0c5c34e8a5f25ca19ea52fc6d30d3a1bd418b8cdf14be29ae169867a94bf1c5438b8de31bce37546ec862b050e2a3c53584c7082a297a66fc6d30e2a1bd43798719062e131c22c86471b6e09b466f8de31bce376c6ea8305050e4fa26dbc7150e2e006c8bb406b860a0a1c03540159b6e03d438c83170de61be4389831928c2043c1c38db91b6e03d400a806502da009418b86f30df236dc07a87190e2651841c4826d0dea1b4c22f86469bd741446f4c7a700d936e60e884cf03f536de00a80650df21bdc6db813d020e07340b24db7803e34b62609150990304fc0b548f98e261c5c38c88f91902151c2a58b60990323e4389871930ca445247cc7150e2623e488a85491a62088454548f98e2a1c4c38b85470a964d0a333c6f30df21c4c38c931c802b0c5c18c80150ccd07fe28e85191b6d005638c871527b2007c01286f50de61bdc369846108ce133c26084c708d6191c062826d036e04f429f80151c2e36c47078dd91c2637a46f5851d04f629da00ac6f30dee14fc37a86470e321c549ec80e90e261c5c00a8de31b5e377c6ed8deb0a3a34b447c84151901005637a86f30c8e01046fa92f71c6a36e47108df306d2015c09983f303fe18bc8288935002937d6304914f1bd737ac315862d1c4537ae6fa86291bd5453e38a87130e2e2a3c696827b1bdd199e18b80190e321c549ec80e9004e009438b86bd1aba4bdc1b4813f1ab21b4c6b88d7330d6356c0dd81330f9e42d445184cf098e10e46b286090cce09b46af862b04f64d6a333cd710e2a1bd437987170c46191c333845f08a635aca6794a3229d61ae97b813f003e1bcc37c84c130d34b2c1c35867870e5182c32c54916e941562529054a63b0e24a304f898d6a5e82723d31d1f120a6c723531d851e0a4472a4f159e2a4c72c31d05703ae0ecac30c1f10bc9617e0ec8184a44f13749138578b0bb16342c88972b0b7287ca878a4eb0b3116430c584bb0960aaac2bc427307d601e2139806b0ab042c28058538b1e4ac20cec3c50112042c0ce549189b65242bf7c4db0a9213fa973d2e72fdd614621593e0b09f16642b1924cb09b103c9f0584b846a0c8ac24c6ff0e06191ac23c267055561162ba96148f6f126c3db584389be15ea9e9c6ff27a56106336883d0ff9214673986091cf911c61fb849b08fe11c20f4c18f03d111c6238885121de1102bd7c6fb0dfe5ebab10c4d90dd65884c02583f8d3e1862c1ec2352bc160ee08981410aaa05aa9c1c59f08624e0c92058398f1e60de39a83ecb06b0f3416b83b92fff075c06257f993c216344fe55378b2216344ee5531aa6254dabe0c5ed004e0aec90c919b2f7312cc23d54178d4210dca0b57b785760f349cc82f12f07036404e56e38e16196445a56c7a09e4964027982cab770f242c888a48047152c011529782124a5aa78c55f24914a5e0a39296a8971a14a2552978abe05a26bcc2190559337e029824e95130814bad4a25ad8e3102478c391171900c608485450062008c66f88f11512289451187130e3251840fd814701ba05aa512c6f30e261c6437b81f328c2051ca6d853f096a2892544ccdf00621c4c4adc719252e35e4b5348f199be151438986f7151223c4bc1895aa703113c29f413781d604da66fccdf00454d0e66d822114dd4bde389871928c1008e2a2810902de00c42a281090e261c640b48023252e051ca3052978e261c5c38c8a65197a0e545ab402389f6008c2338e16a29f1c5438b871914ca32dc1108b56a22b1c5438b8719199a299c1108b5aa1730d441a994f10f81355646190031196227437986f70c62510421d85a70a712a1e85c860c80631514084807b006205ba4bcd16300d92546236870981b612448a744f988b2385a018c1090e261c5c38c91152e8251dc03d802309f200c46b844f980f6008c6b88545004625e466f911509f213ec13a806d0f42210c384494b84e60a92384ce171296388407284d72f0e122c71344f989f2042488a854500f6))) (q (ReplayFast.packedGroup 6 0x3a149ef8849039241440c983692f1a09c442895bd206e340241dc1d101ba017413a82a11cf23a1c23180c51cfe12b402e8e890c521b048ff846b094e3a147418e810e8a1464bc394ef0cd9118e02e80dd03a245aa187c4b701ba01749648e7b018a45e418181b703a607347368e8506ea4ab423187cf1076204c85a93c51ce6081c89e8e7904fa097c1f08623073e1aec15f86bd05820c3a89ec2a305a641ba231d1e108c63a0a09dc0d31ce209f405480c700ba097c1b683711cf639b496491a709523a246e78e7e8017071c02b83750012211c8809105001e0982004c009001604ea89cc1bb037a39b41bd8e7aa22b445488ec0e11c6d445674380c700660a4c03387a10ffe039c9518e78a22318a47435103818e038471b90bdafd23a1a3e6c1df0b9500460088013026a1f3412d4e279092212c82890b5026a003c12d47cb80ba1f2a056ce85217a146474181591ce206fc8628e2106d2015406380ad1cf60dec73a82831c4e222400582589c4f02f405d80b91c4d02b60df88351c4204fc1b48055018e02ec05690bb01ce39e2056c07f015a000473783e123860e7c0c58180a17b388442180e500ca05bc21f83f308ca39f285dc1bd05f2222282cc29b0882458c89b4e8b81020bfc4234e2180be3884745816f028644f474484a51e1747fc7424e8b8932051c0a1845f1cfe12842ec8e849c43056c7104e2785ee451c73c4e23895a1762710c1571c4203840b74e218286017c24c80c49c1744c49544e0580c235d4bef80671ce600b41028035005644c473e4df7888237d63168e869bcf05647414de18066480a50cce771ce639e417482c3051a28626efc7ed29e5377625097891d09376e8d784671cf937660b18e829baf055c7364dd5853601b2129c0590f7e094c429801308e5373e74386c11ba618bc251846b1d061d14336889f108643146e74dd385023a1a6e7c44100264d626e4c4611cfd371e360862b05020bdc8ce84a51d0a077c82c913904bd01ae315806b0002002c85e4dc38f425fa26dfc7fb1cd936f68a28e6c9b77212c3d492a1000e019a6dcc813062536de3608dad91a639e2479c50b243a49ca0d1c0e10559008e32184b70046115cbe881a28047008c38088f32331008e01181db03be36b41be92309b5f1e0c38e92cc9b4f1a343458aea834306846d38aa49b5b008c321827103b607446d5c55f260d36a6628854d1859369e0d083c1165d36965c983db17b136865588abd07b62b72696cd2d04e1367eb558c6c9b3b5aac6cdd6970a9a2e441ed8bd69b3317a4be24d7d986a31642a68c6c9af72c74585854d15e535ce1e698629abb357416382c31d1d357674582c51e1534b69cd82ac951f153459e854d021627024adcc331392042c5a2494f959a2b4c2a68ada91f314dc3834023804623ce263854091bb5ac492947ef828a05aa0a6c14d0f631cec29e40238c8612dc01184570347101c8cc41a1878a0efc55e40238d22008a086c3a30569008e321867f0e060844139814d24a5005637986f9062e005401192f703420e2402f810d1ab6073c69641a1804600540868d5b062e4bdc37986f906320184260917930d1008e3898719062e51840d1810d0e261c6418b846b0f62055c0d08d9b0046373a3d8c46b03461bcc37c8169070e01740e88d2c8347017408686f30df21c4c38c86f7062e05740a98161099e373ca308389070e068c6e487b10a7a14fc22781df22a111fe1f992a08347011c3dc410d8346043400a86f50de60c5c369845f0c8e4b8c2358d711ae6359c6ae8629052229420d1c10d00c2078438a86f50de61be438987190dee0c5c23f86d308ce068c0b480450f721184267853f0c8e09c41c391b52d4e51ec3f78e2b1c26377c7148609290d1fbe38987192d4e1ec42e78de0834701840d1447f83c211fc0b64667896e199a3dcc7150e3208141274667aeb6190c01484568047008cb5341a38e261c6418b81a2821b043423fc31700be1c4c38c81a38346518216bcca91a85008e38987170062008c0d2c5471865068602f87730ed2179426181dd22a1064e28e813881d703ac86c410d862e199a00ac7190e2e005423f810d034a0b5c0c98713062e0c641609461051e23740ac9179039e051c547818b034207d43d88df71b4a370c10090b7239e1ee43f748dd8e321c4ca3086f30df21dd41c381d111ba46dc87148dd83a2068488841a5834a368a086c4cf08fe019400a87130e2e1c6418b9461021a368c0b2805f0347050c696410d862e1c64389946106d2064c147847f05ae00cc03282c1031623740868165034623cc6dd8dad1bd6431a479c28f006623cc6d581b9220523ce0dd9102821b0a3c019815500da1e843d190c521761fac4798d9f216e003c08648f386d20a3c019820122b242dc6ce8d9b06f647a46d048dd83160c5c38c871303260a3ca30847f05ae00cc03286f92d5a05b482b8143028e1ec46e791e907d638123d8c71311f2256a23fc69d0eea064c10c82f1002a1c5c38c831706320b04479894f1af604bc00b80511b3203243d888dd237a1e8423f92cf1b4e063c6e98d7d1b95369e6df8d7d1b8d11fe064807d00aa1b4c6d3847f1afa389c6e98e351c16129c0c78307037a03146e3888903b212947184d7d8e2a35f26d3c07d1c0638646e581bd060e063c4448dbf094a45f470a4d998e2a) (q (ReplayFast.packedGroup 6 0x234428d8e2285270774742849d04b319d4740410d8f8e1ffc05580671cea06dc12c8e7b021a3a140ee864f1cd909660e881db03ae077c7388e6d255a3a14468849d0a265f44740410d815602d40338e75036e12747408dbd03aa39bc33a8e7704060432033c067036e09643e382a31cf20a8414e8e871c6e0ac48a28055147639ec74287a70f4a1f943e78e71019e07ac82a85cd0b9e39b474181d51cde01fc6e386d31d120a4c25288469b8f030c05d84d708be119423e8e7f1cfa21449b447cf839e04ec1dd42a385460f8e06980d11ce2037471b42b184b21f1c3e78067036e076c0eb880d1cda4ab473f83e3026a3a246e392b285470a8c40787a514760ac471b42a386121f3c03382a31bd63a2c73f82ad040a4acc7438ddf1d113a2e6f58e3714761e9402a82590f8e1f3c0db880d1cf60be4745939b1d0e188c8a28e850942211c00690589d170c2415680669bd709643e387cf00ce0a8c06e829f1ce23a1c7398ddf1d1237ac73b900d1cfe016c4068e7b0cea3a04041849b217520360db81db03ae077c73692ad27123a1212cc7cf00ce0a8c3d0880d113e28ec71b80dd05420a7c7388e791ce609647fd8e771bd70bd4161912684b30a8c0338e87053e188c23584671d06214412c4ddf85f643a251dca3b1d0d370e06897de9477019c15187f91cf20a74414d1d91ce51fe606897e88f9f019c1588e370ff20a7473c8e8701a21f3c6e147f9856238dc1518e73006601b43d087cf85620da43e383bb1ce241548a743bb839e073489e8e6c82c7034417c913307c20b041618162856301ec03341639cee0e7c80c4149a18e1f3c41490a702c5019e1dd80671c6e050c51d406782920eec0e78e71019e01540ee8e8503aa39bc0ed8e7b054606dc05d80670f421ea43d287ff10261fe413597d303fa081473b8e7324023a2c1588e79094a0b0419086d31d111fe60a183ba82930eec05f8d75006600d47398e7d040a09b4135873906f2052470546b1a0a21e9c89b43bb8ff239b471b83bb20aa39b21ddce7103a239ec0e98e85039a39bc15183bb04da09ac6f5862306d23a2486384a5060e1f3c6ef887f01a21ac21ddce7103a239ec0e68e6f0546083c1068e7707760e8c51c4a3b854609acbe9820f08c239fc3fc8e7703b607540ee814502b639ec73783bb1d0a3a0c1d1851914750a8e87691472f1a0a8a8a3d147229f050c7365147a1da04c43fc42a3854639ca876ce87053638da6f5d75b1cfe43b46f5514583ba074c7369115a0aa39c2876c26b028639b4876851f1d0a074c73887f920a943b62af8a489bd709b4bad8e7f04d60da431181b71d06050c736851d02721f44828884d0f4e110c9e480071cfa01b42338e369baf1f4442687b49b7321f442446b18d6239e23dac51f08890f8e13a83e303a21ed473843e384ea06dc73d83071b7203741508e711d0e39e436080d306de0c4c407880d21ba20d486383e31cde1dfc88a4db99c6e39ec18390551ce207340e98e6f1d0a12946dc80331ce60a746ef80d11cf136e60e692ad04ea37ac8f647b583ae077c7378e8500fe36e471b82930f6a375c8764db9894a0a847438e7905f61b040698db9268d1ed60ef8e85094a075c737807f255a06dc71b80cf05265b6c3da8e7e85270a4c743513da18e39ba88ac1d91d0943b61028e72a1d31b04189505583c23c2e09881649bbf03bc03f81b706de4362149c0c3017602fc71b80a906020c1c17d8e771cf639e496481db03ae077c7388e6d255a3a146ef8e7300660a4c03387a10f8e23449c5851b1cfe388e22f8e829bbf4f2c1f292c48f6b01fc96b87b50a3600d47418ddb88b639f26ecc62912f211126ebc1d103be39c482a8e849b8f083473b82051ce600846e38643222a377c73f4dc78a2600a422b8e7f0a3e14747428e8303be388a54dc64308af12dc22b483f83b6053a41dc83b1cee02d405480e72296234c25684a71cfe3a24740862907ee118c82c8e3688c70a84be984630ff120ee17a83011cf23a2407384ad22951fe606e918088c70a842338e870702118c13687f9008e39cc42895bd0522293a3fcc2a104da0e040308461028604fc3e5802b095a17d432344639d0e08441028e7310a218740ad82911d061d3c3a28a92861f056473842a385223a1a0c9c3f70881037606e816282770dbc73640dd81ba119c73e84611cfe118c73d805d1bae0dbc09d416388d63a0a09dc1c70a3a064c3e8884d2f163c2a06ec13b02c609d473a8e8701ba01742338e7d095a118473f83f3259239ec8ff91791d0a39b4250837521d104ee2338e871cea3a24315816304ea1fe42358e83061e0a8c73c87450cda227c862883f2ffa04ec6e38e7a8ff33a1c73a862b02c609d43608e79054639cc428935b0ffa20f46ec82598e8a19aa0b1ce7504b23a243fc8e791d0e18ac182816302ae3a0c73682850e8a0dc412f87fd107a119c3158e7d0cda19ac35e8851063e0b4c2308e77153639fa3fcce870c560c1414086c102c63a0c0ab8e6d0e8a0dc4c20825e861f39cc42897ce84b339d441d8e7902c63a0c6ed8e7f061e39dc10182f71d0e0a040ab8e6d06e209643fc8827214d376e743828102c63a0c17b862d08ce39f40ab8e6d0a3a0dc4876483b81ba474a231ce8701ba20ec0b18e8302ae39b40e8805d08c61d140628e7f093214748ff84671bb6) (ReplayFast.packedGroup 6 0x39fc74385370b7239dc25886751d0a3a04250857704a516e600382030746435c3fa90eb056914de0338281050e39e43e58e36896319cc258870682f3009c0bb8179039603f473781491cea03fc080801f00ce031426a805900ce35d425887070ce616e2258c5350b9505e60bb81cb01fa39bc03f80070386052473a8059004e03fc080801f00ce031426a87bf10a612c43ea80e91aea3a143588e810aee05e41d18e770ce61c1c23983f71cfe14dc22b46b19cde016433a85b9900239da26acd7509aa3a14250849d1cfe3a0422b867111f113560338d750b7239fc26a849b1d01135635d84d50ce21c1c29a85c88b7314cc22b44b182ee1e9c07e8e6f038601fc00381491cea01640e580b7003e019c24c80c501ce440c73c41cb803e019c063910c82ef03f473781c3029239d400380e9003e019c74484b1018e031425484ab094e39fc7428e810c5e1dfc2bb81cb0a323a0c0bb88a92f8d05de2558e85094e3a042bb80ab0faa21f40bb85b903ca0c3a0e5d2d91b72072a258ce8901fa39bc0e181491cea016403f800709621ac43de80b7108e42d443e90ef0d66144c3cb8e7f0c5e111c00987ba8f2f144c07e8e6f003e019c2998e85039615dc74091430a811ace07e8e6f00fe001c0e181491cea016435887bd10fe1acc74287970f9b18ac74347978efe001cbe346b3829239d402c80fd1cde01fc00381c30d62211c87787bd216a009c8e68e7f0c5e0db4130d19f04c11ac607f80fd094a128c24f8e851cfe3a0482d97d089633a240a48e7500b203f400f80670d621bec39b84b10932129474290070b9112c63118e891cde070c1ec807f000e009c00c801f004a1ef405b887f0fca1acc3bf8e850f2e12c4c0d86810ef21a5cac382be8f2f070c00f8067018a17242e681f903d639c2358c10101fe35d42f98706829304fc08080ff004a35d413981491cfe191631e86450e0d05266ba810101fe009413982fd1d12188c07e8e6f0292128c25384ab1d023a141fb85770bb7455422042939026377a0a4c01f00ce031488e801f00ce03140638d75020203fc012827305fa3a24251826b04ea188c07e8e6f00fe001c3cb801f00ce03140dc80b581ca39c2003c0251aea001c1498e89029209cc05a8e6d01fe040417e40b5803e019c1498e89004a001c0a482730d72031413587cd1cfe02c407480b500f20eee033938b026a3a14289851d0b923a0c2ed8f0a816b019c1498e89004a001c0a482730d72188c3e68e7f016a1f4442687b5088a457c74242d981ce038473c97e91c6d05261498e890f9a39fc00380b501d2019c6ba8369067e0524311863b0d720bf4b6081011cda172c7428dd72321052619f836905263a2400380b1015203a40128d7504da09d416c8e7905ea0be473b8e7b0ce60dec1be87071cda041473783bb1c6e052474342d980ce1ac2149c7cd1cfe001c05a80a9004a1a9418082fb1cee39e43e78e8107ee0a4c16c826d054238dc743862920b10b668fd82670d220b62149ce7f04e609ac9e5862304ea0a4c7398de11c6d1f3e1838e7b00ce0fb41808e770cee0bec73c83071cf61a943e68007015200946ba8369067e0dec1be87071cda0414737864704da4b8c13a82a11ce638dc01990be8f9b1f343e987cf1cf51f4e19f8007004e35d418382ff1d1239dc32186732d82115a3e7c7cd000e0dec7368369016203a400f8067026641443d388d3095239e488180c48f9b001c012806725663a2417d8dac8d6320ec743464f91c639b217ec63b2e41001e73a82fd1cee0c0c73d86b1075e009c00f80192b0a193c1828e89004a35d433980071d0a1f3427694270a6a041a003ce7505fa39dc1828e890cea3a041818e7b0d620ebc737839f05ee39e4033864f0f9638dc00f92cb1ce202d4074857702f21f4c3eb87a510a611cc00380688d6339d4033830307d639ea327ce75060639ec03383eb060a3a242598e81096e39fc1fb84b91d0a0bf473b83031cf602d4074839f075e39bc0bc87d321de37da235c8d31cfd0eee358813280d3033c03442b18d4a10ec32542a38ffa431442687a10882001c03642938542192a086c301056501be1438e8680d70a0c3c9406780ce39d4743828500de3a1c0358e3700ce39d41498e6d03b639ec08697fc85270a4c0358e3701ba04c40b4429380d611ac71b406f8ffa2134743806b1c6e019c73a846b08c2119c7418e7f1cfa18b49e485190a3a01bc742410d8c5a3722037c1dd1cd901ae74380671cea0a1c03580cf1ce2073c0e681d11cda39bc73d8375077642cc82880051bd101ae03780671cea0a1c0db806b1cfe18b4be683031cf61ac4406406b80d63a0404180671cea0a1c1588e8500de0434741829321ca376a149c08300ce39d43d087a50f8e4b5473d81db03ae39b48ca8e6e821b019c73a828705623a1489b87a10f4a1f1c96a8e7b03b6075c7368e6f0a364ab4bb6406b80ce39d4143806f036e116473e803500d63a2408682fd0cea39da086c0671cea01640db90cf00fe39bc0ea81d7052501ae143830500d501be0338e75050e0a8c74480ab05623a142508e7f021a01ba158c0671cea06dc0ee81df1cda193c73d42a3815602d40338e75036e129474281dd03be0a4e6de8e7a821b43143e380b500ce39d4086862321ae096c12f8e77001e0a4c73683751cf607440ef8e711d0a))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c12f40119cda0f8c73c806711a639fc05580a7015201bc74291690956018473a85370c5a0044713844080df39b41f18e7900ce234c73f80ab00de01ac3da80610c5a39d2037c849109a41443d5938b00063752035c067018e0f8c73c910d1d12234c0628e7f094e4a841fb8e80801b019c004c0e722190006013806f1cfe03f473780010932128424d8e851d0211ec26293f0800f09d489b4001800e3a14004806f1cfe01ac736801f00ce47fc2558e71018a06ec0708e370002144c28e81748013007c03380c722cd001e07e8e6f020a040c0378e7f00d639b40128d750a3e002473a800d06d209cc13582fd04ea3a2400383e31cf24f2c1508e731d0e38dc0198dd8800f03f473780b5001a0da41f78e77010201ac73681c900de39fc28f800701d2436a006c0091cea02d40358e6d039201bc73f851f01fa39bc0828103000e03a40128d7523221f44426813522020204041800d1cee3a04223862304e619dc1be8706826b01bc73f81cb027502d60378e7f003e019c73d80b5026a031c886813b9d12444409d41359cf601bc73f80e900d639b405a91910fa221340048e750392147c07e8e6f0206001c0129101001a111c311814904e63a24929877f12b9002609a806f1cfe05dc744862f00d639b40e4851f000e03a409d8009220105de0358e6d039201bc73f851f000e03a40e590db0293020404182591ced03fe90497cb088d03f607f81491d1203f473a806b1cda07040038067039605dc3e591891c6d05de0a48e8900d639b40e0807f00de39fc02b8007093212cc25c87bf1d023a1442683f70a3e10fa07fc06b1cda03f473a83711cf203f473a806f1cfe01ac736801f00ce05dc73d80ff0932377406280e51c6e233c73840ff9cf20f8c07f417787c603f473a80ff00d639b400f80670932031407080e51c6e4dfc73841758bb23a0a0a4c06f1cfe03f473a862f00d639b40a48371027505260358e6d01fa39d41b8806f1cfe128c0358e6d0382001c03f80570f7e21343de90b501fa39d43178260827701bc73f806b1cda03a400f8067018e031425584a71d0a238c74040fd80de39fc0358e6d01d2007c012806701fa04ec06383e31cf2452c886916904e6129c7448e8506d23a04743862911c504ee03f806b1cda0704003805702e203f409d80b720a201bc73f80e9004a019c139836922024644289851d1d0a3a0c25585d8827701bc73f806b003e0094033849909423a1413980c5067e041c276966c81fb05c4035806f01fa05c409d806b1cda07040378e7f01d2007c03384ad1d0e031416c80e10f421f1c1dd413b80de01ac0e580fc81ff01ac736807f038203a400390d881fb5cc4c2486470e02041a037c06b1cda015c0378d7501fe03f473a813b1cde0704003807f02921ef443f8e870c863a2431180671b6e1aba0a4c01f00ce031c8b5413b82060414322413580d60dc473640fd80d639b41b880fc80df01bc2308e3680df04d407e8369004a09d4135806e826b04d40559136826b126407480b300d639b43d087c7026a144c033845f1d06146c742813b09a2170a09dc499003e019c062406f80de39d2000c06b1cda001c07481350002436a07fc0fd06d201ac736802504e60dc473a40fd895203f482887a708c238dc07f8e7907c642f207fc06711a503f60358e6d00ce03f40dd8e7101ca455a07ec06b1cda03a40994001a0a200044b140b5827601ae00f806700d6031405a81751cfe03fc744801f00ce01ac06280fd094a3a1429990072286134c96e40fd81fa39bc0dc81491cea03fc74487cd029239d402c80fd1cde01fc003801f00ce01ac06280c70f7a21fc0ba8e7f01fe3a243578db71d0d05d607f8e890326007c033806b018a031c0a48e7501fa39bc003862f094605d473881b92f9905d606380dd27d238da07fc193003e019c03580c5018e05dc73d81491cea016407e8e6f00fe040407f8007004e35d41298e81038a05e426a87070ce60fb473b83690296080c8ac87f5220a43ac4278847056a05d40e1417980ce05dc0bc8e7a838b35d403380ff020205dc73d82531d02188c31c81c51cfd094e33881790e0d07160c9801f00ce01ac06280c7029239d407e8e6f000e126cbe681b91ce203743c98e36838717cc239845707ee39fa0c9c06b029239d429b8e8682f30dfc1f6406b80d6052473a80fd1cde072c74484a90956129c73f8e851d0218bc2bb81791c6e033c73881591d061464158814119d905e673784a71d0212ac742857709523a2406e81ab0c9603747388e75095239fc31789f303ca12fc689406b8932052473a80fd1cde001c0bc81c503723a1473884b9096a03747448e7f1c6e18bc0354179893202f40a48e7500b203f4737807f000e1ef442387bf216a21fc877885302f23a240c984af1cfe18bc0e1801326b209d46e98e7921821aba0e1c4990881064e07e8e6f00fe001c24c81491cea01643df885302f23a04744849900fe001c02c87bf10a6211c3d290ef038615dc74284b51cfe18bc0c941c3893211cc1fb83f51cfe39f422e8e371d0e0a1c89b4179893212dc25c84b31cfe3a141298e8082ef052473a805901fa39bc03f8007038605dc0e58179093212dc25c84b30f7e39fc7428e8110a6094e2bb8ffe82f305dc0e580fd1cde070c0a48e7500fe040407f800700ce35d40bc86230c72) (ReplayFast.packedGroup 6 0x1e3493747cf8e6e099c84b969b028e5c1c382853d0a7e430c25a81df01891f362af91528f971a3c3458b008f7716142d692e10af51ed633f82f109664d423cbccb51a7d1e4e1428e468d67391c14182771c951ac601482be8d5f18a4290466b8a9a446a327c025003209322ecc6610d121a9c9d693da8b87488430e45b98d2e0aec1e682f08a6f157ca1f452d8f1a49ea295c69d046e545a26ac127002112c634898012d2215049af4499ae9654bc91093292b4d11ae0a1833b286d118e35a8e6688af5ebc3a744478c3a1884381877906c9111620a8956888710cc9ca443f8bd657321f7c33302420d8a1f1c6e10dba165491243bb87aa06ba190c1470ab60c041338269073a0c8427584550a7d0e76199923f0ab6474482783eb06ff1dbc3bd8cd686430c3c189c04f008e05aa187c02b02225bda182c61b0ef24742180c3332c710bee229936085b3413c86142cf8e3a313a163c3332e990b0e2ab853a80cf019c7658eb105863b0a15acc8f0d16346a158c5a91a190a8e69986851a790a8667685b11a250a4e68a961d1a510a3637e8705070d09ee34286530bd21b14992860c800f0184003426189ca607a12fc3c90d1e276a12dc3c90d1e02242cb82ce84b31c64ba44253884a5fca101c6fb0dfa48aa0e5c4df2a3507160b8962c838720acbce41bf8d260af499491c6837711bcb0d41938cc629ca0bcc54902ef136c20a859309f905d637f927e82c7077c2e441498d2e0aec33f413b848204b41b2410daff216542c88cd281ff5674ac88cd281fb1db43b5915d092d03760e6917b24b203dcaaa40b5879e1c5c8ef40b38eaa1c3cb4540ad996a1e02035cfeb0181019e0338fc1058e3e4a033c2c9058a3e32009c76d2de9000e35d84b30cfd000600180e5000239b406e911480230cd4bd84007840a382a000c00301ce037471b8e79000239d403587e300ce001c73f85331d0a14b47418e790006039473881bf0b9e02d2003ce79000239d417b80dd1c6e09fc0338513000e1e8442190c51bea096c0098442800f037471b8e7900220006033800301ba000473f852d0155000603381471cf2000c06380dd1c6e00043d097df1ce60814003826a8003019c0a3851300023a1406e80a90c4634b2054c4a110861112000c00301ba0004072852a80cf000c06380b901ba38dc00080671aea053c1b48e21016639fc07e8e7901fe39d41bd838106f239ec17c82951c0a1e843d387a9106a02b44138813073a0c4c0868e73040a382c73e80a91fe504361b48003017a037471b806702c644e473881f90b9103fe0598e7f1bea03f473c82f701ba38dc13f80b31cfe0004033814f1c42000c063879281fb039c00140b388be000c06e80ab81ca05ba016c54b0a9a309a008ce7504fe0f8c89b4003800639fc03180aa800700040338003016600b407e85131c42053a001c0111cea37d400182f701ba38dc13f83e30f2503f6016805f01fe126c07e8e8081ff000c0088e7505ee037471b827f07c637d407f40fd80ce4382016c003002239d406e802c8023000c06e8e3701fa39fc14a801081fb0184055c06722d500460308e8700060f8c06e8e3700ce03142568e89052636ea001ce7900063a1a006d7d327960bc2002c7f10f51000e0338003000a39d403080ab095239fc31480091d11001600180670c5618b4744960b1cfd000e001805f00c239b473a80051226000c06e8e37000a018473a828711f6017c033936512ce1d1474181652e8215c40fd909101810016001806300c24f4c06e805f00ce05940b5857103f6157c93f80c08007037471b829b001a3a240338003002239d2001c005001a3a2406e8e3700ce452c2288e7f094e12ac7408e8507ee4a8442687ab00064f2c414400381ba38dc1fb92a1109a1eac39c800300d9001603380fd1cea02ac9718e73000a04342354135a13a09b2086c0dd1c6e00cc90184a71d0103f60068e8900ce0046062830501ba38dc0338499000a1e4c235400581ba38dc00280108007037471b80011aea000c01a80331cfa39cc9e582051c160da41bc864e81bb0374744805d00ce038488640dd9d0e03743148dc881bb3a1c230846701ba39d407e8e7304f6434207ec4611cfe128c743807b08ce39f41f98441109642d406e8e7501c201740338dcf1cf203f473b828521ad03f606282d309820c8206ec10d126a118473f84a300f6119c73e83f308822134070805b01ba39c403392e51cee0c0409a91390f7e0f8c73c914b25c6130413680fd2e220c8209ac07b04e10436230807b0d4a0174000864b021a011c102802b0bea191c39c90aa821b1a94230864b1cfe128c743807b08ce39f41f9844121de038402d80dd1ce201740338e732b7a03f423197d3018a39e426083e30d820a3447e913905f6211a07ece8700f6119c4288e7308c239fc2518e7d07e6110442290eb01c2019c73b8a190402452c26083210582043205ac3e303d502ae033914c81531964743406f841e0de4139406b84fe0f8c89f402d9b7e38da002c05f019e39c41f18e79015602a40638067221a234c8b4806b1d1239fc742884b0c5242d4451806f016a3a0c14d87451bb219ac0168005006617f412d8e731cea081414e96f7279502d6067830e80df14646f3401187c639e403388d31cfe02ac0548e6d0022147c742916900c20a6c73a862d06e2)) (q (ReplayFast.packedGroup 6 0x5747a790d31dd104de09b830c85bf0a5c7b24137901e204486e87e5026e4dec774815d1e9907a60a3806501a244ccbdf816b1e9e46ec9df84ed29b5015e2ad83cd01d200dc2e683e9079a0f540c28f571eb60be41e8876f24c607a4a308f311b8e09d47ad83d50582015c7a691bb02ae05747b18ef71df63ba42db82df06de3a9486982e71e9d0b7e03e80cd061a204c9a34057837a015a0f4c3cd07aa06147ab8e4101a20b0407383e705ce3d6c7a782f9226503a62ad837e81cf06141f38f571d4a39047ad8295019a00bc17c97e0806f1dbc2ad877b006e61849a24041845208dc01540378426156c2e6851307a20f343b782c10b7e16f42ef803724c601040dc80e901ce3b2406981eb0fc61f9c86e88131e163a5c0a383e928c23b4413a913481cf0f441e682c105aa039c75f83eb1da20e8c0f48b2f072a40ca0f4c7f7238503a62ad82130bbe0f541e881e9098a47ca02bc0d3061a5f9c0f5404180fe144c1ea83d105823aacacb82df05ce0b943848f7f1ee23d9c7b98f7b04020a2402083f503d20d146d1815301d23c1402b84931e150d1603f81691dd614cc07690b71efa1fa402d879083d305b40b781411b4502468de89ca806f177c2de85bf0b4e084c2ad85cd006e05b402e8090806f0f443b79263282602141e6975702e20f543bd83bd0582051c0a0947728c23cc42c384dd006e07a40c892e7220a489452f846f090247bc8ac41e984ea017c160808b1c8a024607080c4806f13742c3818f0372032c0f491a50fc200dc91287af220a120404842138ab60f541e883cd0eea1dbc27293031bb6467c08985bf0e12471402f81470a6a0d148868f1b042645a68b482e8a38b156c8cf876f1bb6177c233816ca387452c75a51bd87b626928dac18f0115467e2729278a33b2cbc4608b1ea32b051c3e6519180f635e24cfc58d133d46263878711166d28863878711144145f63428b50a2f71c0c19f94a894bb29743428a60a2ef011c0b2516b82824dda8b3c3912065458e9319158a243169c4609121116d457e33b8706a2b35f0c6115157a9063fb28aac6ff0a7d454e28192fb1431453e86181faa28f0e5451c5145a5f60d5a89fc76f0e9136966d28c608207040c0c3513d89be16d4290513987b61e1288ec3db116d445639084df0b521d1cb188520a22332d4695510d8226048c01541e9837207a26edc5991bb537a63458de89ba70f1c6e94d758ca635d23e6c7370f99441e39394eca20b161c9134d998e3e3662881c6853005428e3a990a292930f144a4505b8b2a416a72cc56b1cb1421616d908482770f4409d510181ce4712877c59f2ca5185e10586169f4700bc7d150ed8aaa6052246c4a7091943ae2a89250a0271cfc80950e98d26471a872c69130013a7e03e8e9ea1b71394c0550b183aa42c286bc68d2a4d434638f9564a19f0174baa50c98e1e4c5a863c765289143061e7970aa17f0cfcb6150bd8d225af285dc5912ab92076387881ca16b1c2ca0550b38b3a5c12851c7112c75425e388962692931a344a450878b42524a82dc3c72435414638c933aa0271c749da4fff8b1e488a7f9c5a32c253fae2c392f29f1b432433c4f31a8ea313278dc04f210d07a606581e89e170704bf24381870247723dec057038e1ef2784c05f03aa401a761c6fd279d3a2e094811727513a268f593c69d0f163c20a854d30513a1609292469d071634ad4866a9d0315ac9264e7f89b21c04afd84fc9cfb163c2eb4e7b86121b2a0bbc5e902ee194ca3184449cf316c4ba94e778d3a60aa1d8c6a307625264ac24e758b620f6c8414e738e3e1954346911a9ce3446c3a386e5268139be3c493e49cdb1364a0e828c9cb3048c216850c9c971a1c3624e378e1e4892713d7db2352142a711c41b0a11388608f816e9c0b15c40b74df79e621d1a6fac567243937ae2c581732bc537a62c994fc9bcf114c39b84e50a71376e2b38dda9bc31cc48364ddf8d46482a6eec3c90d121f026edd30309ca2c0493c4dd7845a170a296c7170a59375608597689ba7042c2ca819682cf119c0b3481b8c1e206c50c4dcf968637265cb839118d1371ea598c6c9b7f5ecc090908e9b7b30d408589ca9b77270c34289c685a30f24044859720260b422ecc30b0bb136e634795ba9b6f17b46d6c42726d535d62f494412f2e18c26aec6bb0cf122be45786c484f71a9c13d4d158b3e1422689c081220d0b261648d5d1d19335e05e82fd0d75323e90293be9603567c2f24a3b857a085a50cc32b077e0d5a4f9c5a729b504d609a838893b7075c1f649678bd211124b1c3332bed244e34a934891fb04740b748fb8d26188247cc14721460c4cb58970091c713cc80d48d19166226cb0748cfa11e474409091729153151c9b747938bce1b7c986867a82ef151c0bb46d190124662359c7930d651b3636886cd0ef921fe381833f067a4ca49b547b18f624cbc0a592bc90fb424c472882d10e659441d34851930e0f044d6484d87920f0c563484780c65b2a41dc70f24c90b260428d5d1e120b2478d48359f1e0a3c72c48298eae5e52406c1b1009206ba400c04f009606ca3dbc0830f6d1ffe07d94708ffb16f4254853a8feb1664092850b0e0a139c274963f06c51fc619996fb2a791f5e225873b09ca1c5c216845d2d6260ecb1c909d00551f561e1923521291f4e07b81828fa3) (q (ReplayFast.packedGroup 6 0xef41c885bd0aa24f84923841b2362455c16a94611e622e4c4d28b89022605cc34580411052235466088b10fba0abc0cd808505d20c2418b8dcf0cbe1b2a16ac55122ae0b522dec2270f5a00dc1ea953101221d5c073873f0e160f442de8603137651dc61680a703c21f54342868b1862131c60a46038b7a007c1c8803707aa54c4048875701ce1c2c1e8876f077a13742a685b7244a217c44185d703c2157c0538b930d0a1a2c5cb84c722c5029e2af814702d25efc053807b004a13b407c87cd2db916f600f8395006e0f54a9880910eae039c38583d1077a51d46238c291496153403d855f2f7e07842de86850d16312c2638c188b7b489498d84d913e5089e00f8395044e3ef452542278ef60f4400f9851072a00dc1ea95310f5a0244195875701ce1de41de82c10b7a05cc11345bd87aa1de44dd848112de137411c85bc844f0e5439f8227105e20c443087dd0b6e4254a3b8603148d089e1ca85fd06561cfc1d3921307b20bfc3dd85b710ce1f7c40f819b044e28623ddc91d28ee291c91f833f0931089e01c82268f5b1eb401b873f07a23ef4b5347ad806e314401b87ad0d0a1a2c62a84c718351eb600f809101ce00dc1ea83d12a621d5c39f870b2ad25a9c62289c10faa180e2af807b03c25efa048c037079a02445eb4345884e43a2048c3cd003e1cfc1e882c1228e02440a3834517b640443e6434585820f341e8873f07aa007c073860317a21534048814717aa16dc43288cd228e1de4a5d8bd90abe5d041a294448c070f3400f877b07222e1448a82d48a6b1394923855521da44341fd8508832f1dec923401f806e0f441ea8197002e007c02e805f206a05940b68555025d065e1e883cd165e14d401b83d107aa2674073877b077a157c59e8b3b02e6180c16a8b370b6e217443388710fbe56b40cb85a703c248cc27680a68c0714d41e88b3b02e600dc59e87570e7e039c3858779077a2c7c391832d0c0651dc26e85b710ba21c4415879903ee0ea42f3879188de0abc33f46038e7e0f4429a8b3b02e61d5c01b83d5133a1c2c1e6877b077a46c4c288b35167e1a2c3b38833233a371a2dbc54d25f90b56272924727c2396420d82d5221a5ac410896388a6b0f441ea899687cf051c6d540e7806e0f541e885350b6e039c30183e7132d180e084873f0f22153430143e787ce078494b80e687cf16dc1e880370a6a0f9c59e8b3b166e05cc26e87bb168d1e46ba096a6844b1fac1124709820606140eb923e81cf0f4429a80e7163d180eba096c48bbf169c91945bd8c424de430d840f138a179c38f90c88a6b039c1ea8535021626940858109072a5d044b745358a6a16de3bd8109248d14d6073810917165d04aca44938bce22ea1f3c3cd07aa1dec1e883e681cf1dec1e683d107aa039c1f3c109135a2cbc085924717a1039e084803707aa0f441e682c107ce2a3c1b4873f28c23cc41c8855f00f653c44cb87ef03f6035c0b980e301cd12064e0854d137504de2d6813687cf0da4084873f07a21dec9239476829b16fc0a6438b88a643b2172c2e50c310dfe013801d025d0d1639d8a5f09da116429f430d97ce1a2c60240a7828e05a4bdf8045025d00de01b854507a20f3416080a721b6467c2ac8345061a245416a8090861b0d141de876f0ef60f341ea80370a8a029c1c583d10ab20dfc1868dc686ff0d1401b8545014e467c86d83cd2d6a0b52186c30d072200dc3a18345077a1dbc3bd83cd07a20f542a280a70ab25d5c9818109233e13943bc82c1121e2c0479889a506fe243407485a702e621f41ef83dd07ce484c15784810fbe207c0cd8a19010a08648b4448190f623b42be8781080311bc352867887cf05cc388882f106220cc83487dd10f223b43b38a19212a066c2be8781090200e4065849f0f590e2e2ac919f2606436c27289c9189a31b449e817305aa2c045cc96ab22410dfe798858b13490d162fd80a7006e151437d8fed233e10048869302861b0ef43b783cd07a20f5401b8545014e15648cf8b3b165e0c342f983bd0ede0f441ea80a7006e15148cf83cd0ab22cec597830d168a1d1438589970b16103cbab8b41099e2d0c8d685ed167d0c364cb81730b162d144838b4721b6376c2d3887d07b62c7c16ad0ed2e324cf2053c0a705a90b9e5cd839314ad0b9691082450c410b7eb8894a885ab03a49a242138e923132053c213079a00dc2a285bf014e401a109c3cd2eae169c01b854507aa0f443b782c105aa084a0f4c59502e613740f442d58ede0ef4931941328c23cc4a3b809104ea52f42c384dd02e615ec43a887b20d21f7c41988c1233a484cbba8b990656042c82d82ff0e3a0d5c6f588a70072180a109d2631b8d07a6bc997d8826f05cc2c5887c819b1504b70853e814f051c39d806100c614fc1f58705071502465c29167165d015e04889ac806f0f341ea80e9030a156c1e8876f077a0b0410980371b82371402b82d505ca0b847aa8ea51e9e00e493180a707d2518479894771eb609d418b858709ba371c17f8dcf019a489445f835310564672066c685044d029e2ad8147014e05b40b483eb008a494c19f812e814f051c8dd92b50a765cd425492ca80af00dc10983cd07aa03a40c2855b0b9a3d5c02b80a705f20fac7ad40a7828e3bec1b4851307aa0f4416081e91c820b7c09b80a7019a034c7528f4d05ce) (ReplayFast.packedGroup 6 0x27b44bd8e9a93db1c8438e8c4292f71b7c4f6868512f61984a21860e92f729ec3938a9e8d8b1b1451e897b13da28fe3308a5493db40044f6497b8cbe198cb7c8a79153a2a0451f8e9312f528f674d8a3d0cca317251eca6914fe2a544bb8a75147a4ee474946c58d8a3a3c63f8e9b9a021fdc68e8c071a963a4c5014c7f98c222bc3b0868718fe507c6394e8f9a9233fc6a38cd90a9222f2362d7570d8a4004b7c8e8f0d160ad45f389d5195e320c749c1732c553a3e38687c1117e223c801882b0c1e1e0c37683a5182127b63868d0b1aa61fdc6568d270d16523a362c70d2eae1a1436288af11621e74a82888d10be22e430a93bd13da1054bf78cb0909f119c34993329083058422047c9879a0eca220c29f088242a220bc7c91082105a422c70d0e1e336a3f6c73f0cbe3afa3d7c5630b3214422bbcffd0a1d0fce1f98376894357a4b9c449d893a147c28d8fd4893b3f5c28e8fde88e32e34620839314911106233829f040a011c238403b88ce0a7c10280470076054c2208471a1a23d52220c153053e0814023805d27ae04fcb7b9221088100ee14f8205007609b2220ceab2fad00ee102829f08ce3d5401d90a686ef016c25190f0807700ec102829f08ce3d54023805d21560ddc7a6835d1e0a1134bd9403ba1a6081414f84671eaa41cc03b804700ba5e341998f4d02ba43a41998f4d06ba19048198643040a45cca1c82c1212261141b484ad0c461fb418780c507e2075c34b8f7f236642142388f7d00761102238c4711e6e127479d44718942126c7a144419df23bf477d97fb1dfd00ee01d8f1f1e3a3a3c7928f210aee11c201dc03b08823cf479c8f031d260a5c3a2818f12f900ee424882700763cd47978f328077212441388450f5e3a6c01d8f2f1e8100ee3d7884f007611cc2bb8e989d373a6c01d8f44a1a7081414f84671eaa011c0b090d19e9a0ccc135507388c20a7c023805d20e642ac85bc6b51e09429e13590958e7240ca839c29f215140d6886850ca0670ccc1c3501189be30a27f6cc43187e30f461b86a730213e1661c8549185516f634283c30b793dfe7a78dbe9efb1f34275945a877707d42ce83ba9ef7162c6144f7187862e148b78a389ecf2e4c62f8393149d3d5e4b789a5072627227aac047049e17acbeb4f4f88125bea7a6cef706c21de49994f2f852e429a794c5490a9a29ca785c1d103f53c1639c82052766191c8b9824f0bea0f446df4ef7840a45cc12783d106c13bae1c98b969dd340dcc2293d69d9328b451c83db14ad3afe62e8c690cc6294a75dc0fb02224a941274eaba11e1de430c4ea5851e4e8a74bc0fb277d376e282903c9ba71d542c491ac9b8b164c2a490d09b83052425992189b572cd41e389b89a5f2dd450c8c009a27163ca904cc18ea61d5c6094c05997634ec685854719c92cc66978cff0b623522580c26305492a3e34b85fb057219ea4f9c3cd057644ea4d6c3d1046a0d9a4cec76f299a1b624c2c07f225125e6a9a8d32922b17e42fd910c915b1c5c8dc487d86e23e12433c3711e5d20be1df89849037043c0d54811a4b2423c1f447f7a98616542c989d68fdf2c4458c8b1d21ee2c5a3f5cd511aa6194c6a547e9946628d42a68a2e806b46bc01a89788f77020403e8eba85cb1a84172971126511eb628c851b1e51180e37f87030c9116be2d78ca30d1e2c422d7c68d0d162ba22d5c68d0d162b2a17fc2b90bf65c9a174c2b9042d0986c0f87012481094e13182a8844f17b4bb742138ad6094a01bc7250b5a411200fc01f006e1dbc109874918ad084e113876f003e084a113c01f227e0bfc619877b30a2007c89f8c5f05fe30cc113868b05d1089e89f801f0b5631a417f8c330ede1dec1ea8261044e0b04819817318ca1d5401b95310f761c443bc83bd248e4f8408485af0cae295418b86d90d4a31b4b1188be8b5f098400f8c650bd20b0481987bb103608641108a55062e119c15645ab803e0bfc89f8c3304c231943bd83d50eaa00dca9887bb0e220ef42d58c5f0ca661348d645ab8ef6007c17f913f30a230ca113c22713910bfe3b782ff0a8a498c27887bb003e00dc1ea83d1058240cc4e481730b561eb4ad6887b0fbe374c0f080a68b57007c16090330f760f544e4817309e20f444ad86032eea00dc1e696ab1af90bfe3dd801f006e0f541e882c105fe44fc819817313910bfea98876f0e9213742789033139224ec4ad860325fa5dd4909885d10ce0bfc43887df103e15ec6e98a190b5616bc0f282011a251f9e342931e8f7744fc3dd47e18eaa1d5c59847d58e1a1a1441447bb87a2007c5a24261803e0f4489f826116890b564168873074e1bbc4564261806e007c1ea913f2a4a0b541e88779077a0b043889033189a315c3ab817304c2256c61984dd0f5a56b443a887920d2218450c850104324de446a860b18bd1eb6b4a8c6c8c0720bc41888610fba21e497e8dd30b9e56b22dec4dd02e61d5c05992250b9e1f52130c01f227e0b0481982d5189a05cc01b8c5707aa54943bc8c6d0b7a180c35a8c690d0a1a1c62f8c230aaa0982301d83123f60abc237921320e648a22dec2c120661d5c38883bd198222fc15796230d4a60c2174d1b118450b561ea801f2ac62722113c74d1375039e26e879e81232e4c3458b88803f089c01b83d52a6202443ab801f01ce1cfc38583d10ef6)))) (q (q (ReplayFast.packedGroup 6 0x5c29a4f1b802e3c6a020c0170081434600b910c85cb005c1724f8d802e3e3216fc01705bd430600b917a91f3005c47c4e8b802e3a2a85bc0172ffd36fe00b8dbe8763005c1d850a7802e535a368c0170da11f5e00b87d68feb005c3fa41bf802e06fa2e1c0170b8521fe00b887e8643005c190430f802e0c3a3ffc0170ffd426e00b93a8a127005cb2b47b1802e1ec23e7c0170f9d1fc600b87f0a117005c8d55087802e4382705c0171c15421600b926c8013005c00448dd802e2372839c0173069414600b96cea047005c91040d5802e035280ec0172b25405e00b97a4a00f005cbd94ffd802e607224cc01709313fc600b90c09fcb005cb844fdb802e501a7ebc0172da13dfe00b96e4822b005c08a4963802e258a7aac0172d413d3600b96b6899b005c2664f45802e5ac27a1c01722853d0600b963e9e7b005cac24f39802e561a79bc017210d3cd600b93289e67005c9644f2f802e4b1a792c01725953c8600b91509e3f005c90341ef802e07ba2f1c0170bc53c7600b9022818b005c0624f0d802e401a015c01700553c1e00b8ffc9e0b1a8c12c4f0389b61524aef4eff8a8e4bb22ffc5e90e5659a202fc05f0bfe181c86449578cbe1d9420a857f0dbe1b8498a93d480c7164c20a80630dbe1b8498a89568aff37a4a0441b387aa0264b0d81b308de15fa77ec5f32e793bee84595ff211d3be6351809905e13ba61e8835e9d570094b044ea38112066a747c5490f3d207640e83569d0f0aeca9981489baf1c1c404c017101133d60888cb7802e59e263fc6970ef92fe600b8dd697ef1d5480e4941883e345249ec017024e5aea49bc2692cf521f643e8f071e1906560ca911a92671b74373879e925f136c71b492984861a84b5f49218e0a455248ec8712eed23d647a836492330f0c6f5490f8d2e19ea483d01726e923fe38293b691eb1c142874807847a4f42316c7150d42178224ecfe51f5e18b47ed42cb835e4b7c0d540c18eaa5d3a05cc49d1e5901ae1ea80990d460bca031c68b1d0d01862ca8bf680bf542c976405d8d1617a4bb5402182560f4cb6f9804802f0b2c02f80170172018402e984b0041017e02f893d0aea15cc035405f920e54b400b893700be24cc32c80b900c2017401082ab04320c241918239125e1a14960888d11621b2a02fc0170172018c030805f00ba4f4c01082cb05560c8c11a8907018224f41c894e5121d03062b795c701810b2e00b80b900c2017447a83251cb902fec1683350f91005e00b893300c2018c325805d017e3a3c47a40bf802e24cc03080630c9601743698e5c8043018402e82a90d6623d200bccb70c462fe439f806100ba02fc4879767002e5a3c32a82a9055624bc10c8309062e131c11e976f26d623fc48c8907123a103c1e2859312520084403906910c252dc8fb81092e822482010c8ff098e246434782ca802f02fc487976700c232dc05c805d002e23d43598e5d26c64e8433d4017996e02fc487976717f2018402e801700420aa4155831711fe2504128976f123a24a463f85710abe030263fc06300c23fc2494c54d099e24a24a0c06100ba0aa410c805f07060f64bb38ec300c6414411e8921125e2504346928d1116224480188cb21264cdc28d85191e7902fe5fc80bf00c201741b4839311ea0aa467a8ea318fd33d667a8bf885970b2c1578fb4996f2fe4030805f00ba32dc1ec8383121e0e4c47a82a91d4633d632a8cf49d47018402f8e9b86de0db478b4cb78d4a32dc4878e9b1d465d9c02f80611d861a945fc905112422504b5a88bd07961a442a58549125214b448e4ea397f2250445e8545099e01aa74dc62317f21cfc030805d2d1e3a3e36982aa996f188c5fc873f00c2017465b968f0caa0aa467ac92f047a0e444834cb786d202fc63fc3ed00c2017c433c8671f592fe649e87890ae65e043a54bf78a9247da5f8c51f1e952fb624e8f2a953b17a4329860c950b0af41dc4a8180a2575253fc70d288d29ee1e083c3131d29e638186ff0e0a4d2c3264a6d88ba193251ed7e30cfd27fe215856920da1dac3b6927093df1cd484d49e78b4214424bfc6fb0dfa15a4915497b8e2e5a4c2828f1a915f17c4102861a909f27bc4f385b513fd2106ab9947a8f7343a4c1646c59baa042c8a245bd996630d2220c07d01063a8a14fc07f21cd00ee14f8205007609b2077c0ef01a6447a01dc44108ce0a7c102804700ba3d54088803b00565e3422690b6807700ec0988205053e119c7aa978d008e213c8b9844106ba0d6c08e8111024a210477481090f72086402e909507b21ce47be93a9005611349aa86970c8e3dfc38386a52366052426c82af0d8a13142de88af1a62340466d90f51a9522be4e889ed147a22bc6818d1f1a6628140b9854b2b1922be3c188e510be22bc67a97ef199922bea4395792ea6533c65b45bd93a225ec4f68a3d0b7a1e0c472885f115e197c3a2866309fe29b2457c8bd180a1a1445745bd93a216f43318c351afa1e7a2dec70d13a22a745468a8512fe16f45384a3d97c21e0c472885f14f255e451e85ad17ed29e65fc97ef17e128f6ba995790a9a2fb24bdc9d12eae25ec65a8a3d015a23945ef8a7918d21c3434288af21061f5433093bd252625d253cc70d1a1629ec5fd86850cc24be251ec727188125ee38689d11a7e354c6958a11182616f467446c58d8a) (q (ReplayFast.packedGroup 6 0x54c40308c2f20ee2d041e3926d0d1a1a2c56b8c1f079a0aec5b68212a4db16c43a990fc80c31c7432a924d03260da40308b41058e2b5c34683c9026501861e38060a4cb314c03d814723be157c91f816d185e0f640f0858d250e16b462446078caa064c63387450c0d498e2b58a01824a280420d93568c0f1c743a9924d24a219540c9870b18a630f43038bdb138a31248ecc1732b19181e5ed807b21222d048ec8c2f0e2e15ac08f95772cba05ac0b7842d0dfa1c14274806f21c60e12030c71d0266181caed885f00c1494603d855f2f7e438c8159734a49b064c915d22b18b61974527485190a20f0c1e48abca46b00a400e824ca45719543318a50a30346040b252138b2e31ca4bcc9791a2128165028b1301123292903d7290c8d47b62c6859314b5180e05d80bd0b8d064e17181930c061ad4829814303a215ac39c816d02d2118403981132136191a301c2e30d6a1ce49a982e30326414c0a1860304d215ac226846121a205aa301c7390c92180c380838d1cb204fc84d46678e2e3c1c82844c38b96130c2e0419383260b8c8f6852f099e134c90c92130cce1ad490352198e7240cc0a19052a40f09a439c86470bea481a909d09106661ce41c486bf03b6469c0fd93fb0c92192c84d8461024205ba333c269089a199c9035053898247ba23fd76311c904ce3a9858d0b621c2c45f88d521064c6c801886910ca06f40999106836f103c8fb419385c647b4297819306d2133c26384c109a603140db873f24263224b5396c528f621042e88883110a220442f886d20064dcc90c8133afde136c8fb977f0a42148c099905308fd064e2678193244a198c913d65f19994896532854b14cd488e65993728327533c2a4854d032514be39c8453028e157c8d2946d0f9a4ddc276852f2e2e4f0c885826924aa074c7be80732d3a11b408d8a5ea4431de4b76521b87ca0312909c71d2425486652486631875484e3908d030cc629f2437c12d10dd483e2cf920d8866142c284841f21a110ce2cf84e71e0e43442198510a41317dc9044e8b8b421c04745850aa4131c042fa90d10a1544a6175912905dd14be380852f0c8d481e2f18dbf133b1de44ce463d8e0218f42a1520183e205b28ffc7770eda1b628fecf1b0a1d47ee8e5816ca3df134c06251ed85c647ae39c82671f11267e2ca899ea3d3046c7a251e183be03128efc55109ca01ec876922d30763964bdf844f089600ac797826305553886229873b028e157c3e6946d26ee0a349e186468fdb07d4710438181ee061a02fc59500bd0b8e17186550cbe1fb4631406f84c601bc015841b070211b23f6c7ed0e72099cb1e807b0d7e611c15480412bf11fb63f682e2a3b30efc195858d00bf136c02f51d38aae01ecbdf91cf83e23c328d2c45328da16fc7864a0180f646b48d591a5140200aa8e2c07b0d7e0aa4705802b23ba11b28dec5f90cf10b4634782d094030444989486f823200aa171cc5d237a19941718a4e903716d426f838507120f64098911685c7206c1714525887604c4292481bac7a099c39c807b0d7e611c15480410f07134419146bf867e5cda060c68701810b8e1718c508c4b0cac38f870b09b61afc098816502124a2c42e90032eca18949b946bf8ea659c4291862510dd0b8e1718c5c8a4f16c438586be85c7199452785270cb2280462d807b308e099c154963d0e721d1463091c505c60e141c192170c0604c4b2e86a5187630b42d8970e85c7430c87190cb06460b8c40d80408e831a1cc2945278cca293c19d86590e8a1d0462d873904ce4f9cb83838907b2318409885f32e2e192421d86a52ae61e0c473886d0a4e30ea356c7410e8a042c26d928b10ba400c43486af26e5023e3a985910e16237c98d88d5114a078c0f2888711ca4dccbe486ad011d47361e38b3e8d7f48bc35f88a4a38f1d4c97a51c58abe1f3a8e1d63d0e72099c1998389234b01ec8d591a4a37b196462d51a5a35a04fc015513d8432042450c4a0198ba19945278c5d0cb231443a08745234a280450287390be6099c8dc86492e2e27a4352843b220e239c436913d13e146966288c5d0cb246942f98c5aa34b196462d873904ce46e432486a50b2246928dcc2672b6d1afe35f9578a35f1c042b589151cb205ac09f8808a35b098c11582a8a35708ec1f751a598c255e461d519faa6e16544fc45e387a20cccb4c85e306bd46761e6975ea2f71ffca94516f8eee14228b4c4eb212503f623b80fca2cf1154a3442d587860f6cb9f85ad02e60b5447247f58ace1fd28b1c11106c5153e2a7919e826f0f0c09b5157879254528aac3d50132168c0d851518b5a4d9a8a3c18d1181450e0b9858b228545163c7901ea28722fc41588c09e0b166c782513f8be64aba0d9c5a3036544d62ce81f5035e42c40b451338d720312894c04b049d44861e9920ea23f00ec0b2510d824a491247ac3d10a1e23d427484e7048208bc01550f1862a0312873c3d12f7a0d84120822f0e0a43bc80350e18b42142c274969ea0cb161483250b382de05ac0f6814e9df30f5404c969e9beb0f5477c42f185d60bc44bdc0d906490b2e02991e2809b16848598df5023e159c0fa89e70bca013424893eb0595028606c80a0802f005c4bd4577802e15da81fc017207d434e00b940e8943005c2505035802e40d27bec0171ef9245600b89148a6b) (ReplayFast.packedGroup 6 0x1884380916e98eb023c07d8aa99552294a223c61d088e318e2f785f110dd2c1635082de955319645284311848a0c4430c465d8cca197463149379e52489244fc6bf1e390de61bc816a909f17ac39c88af126e12dc9b040fb80c217ac39c808f0e2a227c42786a12e221864233945705be6164860846509ae4ecc9b080e519ae03ec582484f80c2023c349884e913f12a425693b2909f515c2f5873926f21864c2c82f5085e10749d99361095a09a426b824901763c7411990911b7e04fc08883cb2066453c0b2408f899e023a41ed0d12e8910de00c843720aa5cbc38a86190e021bec8fe452f83e2059218dc1173009023e0308699011e126409f831b00c221fc04786990932009cab3842b003254bc783976f0df60e1c41e856b0a5d20f62a88c890a791f6e18b823926451eae38a85ed2d450c6e18d8061011e1a6424c807b027e043c0b285d783da414a2ded1a7244114be34c86192aa2463c37d97328637023c030807b06360c5c11c82ac863720f4030887f0d32023c24c80190e2a54bc2f684a1202643a463a901700f604fc263827506d2130482987ab08ca042407b816d03c20c6c8dd81d10e8a43a420782190032028c013889f1e72488435285d7139a16f429796a88baf3b8c7348f472f0a3d8a297d4df155214bc42e885f2006220c3c085d7109e1f6c56980891835227e10c96d908de273444f8e390bae220c40b885f1972140c5b14e3999aa3c0c5bb489f939a1c2c3a98e39102e217c281889f14322f4271cc8830bae2cf47818c2a997328645f04c7580c2023c03d8699093204fc310861b2e52119463a483d80c21a6404786c58e7217ac133985926c1031e1368382811f0184063808f0d321b14123823306224dac20e8f35200e04fc08883cb10791b1630d83ef06211abe79a90230c31023e36280612af6031c03084c70d5e023a4f2c6b7269d023e874840f011e279439f947b2d8a5a9cb648a658b6247dc42f922e811f2994047858d0b1e197452c4c97adc212cc33d4a6594ca47b42c9865d192d323e0a581348d8b018434c86c5085615ac88b49e5991e27942a58a64991f15342a48cf70cba29ca357c0c70d5e0182644c1df2bf91b1626086c48d5f21fc34c86ae96cb157c9c046c596ca018436282e5027e131c063887f0d321abcbe080612e2220f4084826d07060f6439f947b2d8a5a9c87a96c8907b09b441e4b6580c21b14172813f018e1a64496861895534e448fb8c368d8b018406386990d8a10bc18896f1191e1eaa532cccf0cba299a4f2ccb90cba2992450c14307ca0e0a44fc99b1692097c554483da80a203e87183828f57134c233846502de45e40b546c5a1d20182297c4dd09b62d9437784dd09b61b144f24311925a04fc81140c780c21a64999841d2b6a1ce40638f1d0222496409f940521c640ca063c0610bd61a6499987392b6a0bd4260852f018e3f6c33482df062119a60878b048623018434c9333085e56d4897969085eb117401d9360805b00b47c240c780c21a6443f87390e2a17ac06382df0a5e56d412ec13f071200ec0fed69302d5031e030852f2ace56d434c9333085e130439c84c70d7a17f49938249225e323c0fe88af26c211740b58143018a031c311836902de41bc72e8669113e228441e90c5101e1eac12e91371c9a38e472782f5058a0c42297c0612ace14bc34c93330bd61ce4263887f0e2a151422d936104d23cd409f96930e7e32241c3940507b20784a3d873f0e3a5a9cab99286a02f0ccc80b5153a98a0bba88bd72f0c321c042f89034925b1c0c49650558c42186c21b9022925b1bec4964f03a2a62f5a18dc69906365caa63ac2ad02da0c6e18d8f0a92a3044478e492d871222bc136481b8be24342357d6dd115e58e2171c0bd018607ea030c2e3099e0182356c4151075189601d846c842b2b541e08bd8832716142c68cc4811f16342c78c7480df2b5c1e08bda80c30184628806118c2493410a871724ca01840c982e323be15ac931807b18762cfc2a586250676023c08f95772cba05ac21686fd09d201bc623408f873e0b8c926856b098e307461d854b0b6201ec931892d1262064c1b489c3239a023c341868f15aa0c5c4f982bb235e2544be8867e8c4b15ac2638c1d0b1e30ec2a5807b0e162f641df926d0d1e2b5418b82ad045208dc783921d0c4908560308c51042a01846304215842a018440d966124ca0cec926871f185a30ec03d86af167e1ab44e1862707b25dec0b8958d188d189e26d85b10b1a189a357c4db0b62163438f925907960424781928b11ce217488388690d5d1ab62d886ac8c4f445c87a8627250d22a687a980f1152189e0849054842b493440d926500c231845ec802d185a30ec03d8215167e4244312c9c323b2311a10ac4db0b6216343a9871f0e16189419581e10ba6220c44288bb10da189c10a52718796579a40dd27110360b8a938d25124994996030819318b5431e20d8f548c0f518c30940618caa064c633874500c2181a40dc73b08d6414a030c71d0676493403d865503260b8c1b48c5324ca30f403090911682431c61787170ad6047cabb965d02d610b437e84e9189201be037881aa18f16c42c684db24e2431c44285d0a4e3136c2c6871d0ea6195409995090d1a307c56b831705764caa030c6550326493419d871d24ca30f4629870b138a))) (q (ReplayFast.packedGroup 6 0x3a2c37e8a6c9583586459f499584ca26524d7c765077a59324c4c989135e0f24560498987820f0c4c449b3a59a2f624c6cac513660f044c64ac587860f2456252cd8786270a965c1cf218b03940fd50179fb6431247ec57103ea23f25b8cb710b1a2d72223c42b309e490c223811909ce3c72055c07b0156405a964d007004a32da702c1252605353e03d81f51c0935266a486551a9d4b1e20c9116a57b137c2da8dea9bcf15446f34cf5879633d492c4eeba78e076c0b64a798e3229e2551ceeb14a529e653c844d1e99265615b8216887f08fc21f4981954626041e08994a56b157ca6a4b499672152459b49fb8212277e2b892489337266c2c6859513f5266e667859113bd26665a4899b0b2626625a4c5950b2e2d22956c10b2fdd2d9e2a6854916cd3ce679c8982a553103c98552a38786450a4f4c9dd2fde27a2214c73708a614dcb2a8419085200ac0a08f7ca54310acbac529796820f1c4e242fb84d60bea949c16f01ea05b2943d1cd138549f62a8924ea4f721bc1b052658c964fec32484592d09498e216804f0a2149467838e23a61e15ac71190d0a44f0c5c913524da5fa5fbc6795231a90e25e2295c3d5012614aa913c69d2959489618b9322a4270b4c9ee436585ca0f441b2520b9886152461a4365848646bc0888364a3fb1be453c4b9f88a6157c5cf870523db0514b7793de9a5b34b41554a2b9f0a28aa819c467278d2ed6b088c50958740cc5614ba38dc21c8c38f95a3176a2e8a8ecc415185d2efea679226976b54245df44378e3e2ed218dc6990b425dbc21584370e020c6c81151c584661abc013811485430a842d69422a35f1c0c19b8339233f3cd49b5517b82f230f2862c07b023a4314ac44ced8caa5fda561d21313b926c667689c2931726c44c583c3158526c61e483c1136145c665c896ea2df2e541c88b40a2a727141e48ad68fe7279c3f990e0a29f04ac1e9802106c244be216841b1e9942ce83c811f0ad6597427490b2969b570c5ad85931699445e835823b0456415287cc1450f9923f603d88fca18b0474a78506b87a6476c1b381271e99417e49e8364a0ab0f4c7a6893d06c1344e5c283c115612e7e39b845322e1269e4d385910b2e2e7a4eccd1313c6164c4ec4d138b2a165c63d4a5b934a16545c549719a26296c2c88970a06716542c989d2a02f01ec092856b02de05ac0e781fa9f0b0e4c51c4aa387920f0c5514f638b2e265a4d3c9a70b1e26aa66bc31304a125ce4b9859519ad0bee39b82fa9e8f30742cb89c294cf54dc8cf8ccc92eb25d4c2e8a669e730f141e4899292530f444944bb58e421c8c5da40e38432038a794d15305d5035e06b82ee9e071a94c084ee389d23c72734c6a31159393e56c83c5168539366108597138d38e62aa84e50b3e250469ad0d1248d341668f85a91a0533bebcc836099db0f2456a4cd18e7e3d9a5eecad907822f7265dc6e709f925d62ca858d12e932e61e48a12991b0f241e2899499030f24a7f4c758e320cd48279259045608ec0888b15a13645ea583c04303692bee05e832283470c540d1465da17e58f432e4af98c4a4d82572c101070d2aa6025804f036929664b78a3902e6292a4cfc99f133616445ad41358e0604d2161c1470585149e2158a58811f1644293406180c243a4215808e94b3158c9218c8909ce13a432e483d8b1e43e488340fb885601ec2b5918f0bde139c82f40e38c3a188438085ef0be21ddc868850e811f2964047865900c203ec9e8823d01c62d02047c06101f64f4411e808f01c62d0a099c3050222408a071c1330cb203ec03080e30d8a30ba071c1330cb203ec03080e3078a17b4c1086c515ad038e099865901c603ec52c9013107a1d4c3aa8d24907b0184874840f0d2617b4c108659084e1d145728aa9107a53fc2c98c8c95cb1a243438ae495532be434494ff19d91b1634986c48267018407d85ed3042023cb448c310e8a04cc071808f18d60184874840f01f61a4c2f69821011e5a1c24c842715522bec2c9859513aa01ec2b881f50cd12bee3a985ed30421a4c41e87ab98421a3c56c4133811e31ac03090e901f617b4c108a590266023c0718cbb081e1a4cb438753084e1eac554883d23ee21748018afb0b62441c314906a95f72c1c3478c9895532bec641868f29fe33ba099c08f01c632ecb43806106d2353c6828b151a6a04cc3478c7494b3018487480fb27a208fc349952f0e2a1ce4133936108b60fec7a291c4909f152461f483d89b6152441e92ed0bce515241ec70b2a011eae3d58cd10b1e31da3d5c58d2b95069e39d87150bda1a4c9e890e90f566084a97865d210a382c1ff833b1479038e0a380fb0e760184071823f045a474c03d97410abe05b43ff923116ca4132071c14701f61cec04780610e2a1cfc8e9807b2e82157c991816d0f1e40bc07192510d42482c23581a703f5197611f822d00550b7e199927c84bb1a4cbae42499e0e20f207dc08f01f6197455440fb80c21a4c12480610bd60c1412382330e7203ec30c85710d5e0bd40888c8084930924332808f16860e54124c08f155201843498cb901f615c40309333083a014c7a285eb0e721c54124825d05bd0926999841d00a6515c124884f08f65ae24b9ca590b2e25ca66bc59312e132e69e88060994f054c7614c75884e329a07dc08f01f6197463a4c898c3a) (q (ReplayFast.packedGroup 6 0x523c4fa450b8ada142c3b6906ca7470494bde822b0ad60d8438186ff0e0a1c6428593a30eee4eb451e53c9a9fe34aa662ccc51639255e45589b1262e255c98d51058ea64bac88252e78a8219e23f5d66f25e9196632c87eaa56f40bc1564ce3a02238da01bc03719c54a8e1e489c8a247105461951119ba634b2882c93319b941ae346868515b13d363a98757182139e634386851945252e2299101294d180e301894a99db3c1c9734caf9b4a33b46cf4be792ae2f3a5d2c6850d162e9465783db17cd23fe47f8360915b0cd47a686b11a89107e386949a81fb107c07e88ac9ba702ec1914d4d8306573a4a5c32312953526a898e369a8b1c0c4c58f4c97fb1d543ab8bfc8d5b27346028ce51a8e32b43568d3996320f245064d29889a612206ec0dd28a205b2693c4151ba5326664c854d18ed348e19a83b3076a4a7c06e816c8cb3352432c865f1a8933166958cb1198a2842688c2931a22197c6818d1ba246347a688c2930cbe48c25e5c2931319283e15f93a093131d1c88d88c5111a26220f4cce51792283469381e9181d26364c688df1822283c6948ce703d22f2a66cd66f21051cbe57e8b0915762c743978e78931711dc8e4498993124b044c54ccf8aa2106c225846c999b17e4340464d9a6633346889231220901e603c82aa8c4b113489886250c9933163aa825a9943336497e8d1a990328346a68d271aa634ec1e4872522a1302e6568c811a8e2b9e20a8ce4806f00dc667973f198918f631e916888a311442f992b695c72b9c34486870d0a2b8a573cae7161e1a3c6504ae78d161a345734bc5aeae194c32f8a091aa22f1469192a3181534169e48d4a92f325e46928653290e3412692c2a11a4a16a46844979996a194c4bc4cb5854234e2640ca0d19ca32046934b1b8d121a346a34991889a101c39e87068f2f32d43cb91110b52343a3eac99116362c4c3ea8ac8a0ab3edc13e8fce94f741ac117824120a9213653d884d13694f265018d1d180e4a8c5e048478a86055429c405180a2211a9e2c18930314f0e1e480892d994ee62f99169a84a45a4015510b83a6442a9dbc5090eee187a77ec6b51df94ed610f82d0a75b01441fe927aa75317047f7527b9e9a49ea9d1d6df0a19125e2cf849684f311dc9644005800a09e29d0c0030cf54e56404867aa57b423c95e538ba71609f41418e5aa717394c14a8f9ea51f4a3c1b8836d1e554a3e9478fa8886f10dc88d52bdae8e05aa69ec3c325790146028805306cd0ac66858d270b6a354a149c2b105250b3604482cc99f316542c389f4852733e469e85b505250ac6b0e82b105254e2607284d691a3234472549e393c6162c6655385985a152461d5357a6ae30642c589b89ef73dec4dd52a7938605cc6235051a54e426c82843e387c6446a9c1c7210a96446a9c0d741028e1cecb83826322961ffc5b2419d83c2067299dd33b163d2ee65c485971349238e38588e3223526ae4d5858b17714dfe2a68b9097472e8c88d4c63824a318a9bdc3db28214dde0928212a1cf04948735373911a217c9b7c60d26d31bac28053678a9215fa9b2c4db1bd54d86629854d185d4bc62ca92f0a6bf167c7424d158aaa139468a535da8622cea9adc3931489296652c88c0a6b33d5c8278f70a6af165c2c489bea6a750bc5a14c71a23631c438588a50cd6164c60d4b67a80615fc6d54b5b99ba152468149f99a22162c4fc4b5796ce2d5c2a58b5aa5e3161c4df51e58d3e10c4c0f95a108654046b009010a1df159c9db816f02d613a40f8814e9dc70f348f24c638862318c8778ee327294b5e092856b085614349ab8ee325ad490603d9750a3cb0d0415b83b91ae61f4a026c76f079e0132890c21917553a8e60b8de9184d04ae010812a9cf73d341af442391b201aa010c0210846045208bc129022e408a5d9c9b113862b547a38ea3183904ae890812b0042014c8f24bafaa1e616c10f8aa4975739ec0354ba98b32614201bcbab175e2ecc01b8ba8a43f3c1c15b935c98c74904631938299eb0cd467a47ed8ace1fb231ec6fb0c79018e2a68062a22b152c88a50658a964192646c3c119192a763428a9c9d0f0f347434ddb87fe376a752c0331d49110603f8440908b1c2c42250ef89ce43ba85cc5850ba13a0e38890b89bd7163490f47b78eae37aa3dac54d1d051b6e3da867a86431cdc190430f861e093a1d8c75325e10eae1d583b080b7016c3db425f8b2e097a1f1c6db07c519ae2c6866a8fe31c643f84dd989463762005c303001523ceb8988f2833b165c0ce41df83be60e29a8c6972f6d4d1e38894e6a68b45bc632534386665b7285dc68f2175045608a906aa6830994154533b878a2ac2997c78d2aa54ca60959384a64f26941e48ab0a64b2b3c1e489bca63b2e141e189a497f72fec5e9531b959a0f244dd531793720f24565530f93960f2456e4bcf979e0f0c4dc452d8d3a14b229bc4190a6d4c360288438a60f07bc0d752fb8e0a13a42738f4106c54bce6d2868d1b414b9e96f9242a5c75a5c61a484f909e30c2663ccc718a927c62c2859113e14b864e1858b188d40468088c26a5933d3496447f5a29e1fd4055c1250ad602aa96fc42d083621bc96ccf072e894b5e288877b06cd4b56284851109ce21ba967ca1f078a284a966d54d168148761538e8b855201e41914ac5a9922cda536d21d2aee) (ReplayFast.packedGroup 6 0xc9c02b8da51b3e2e94a6092e309e65fdc6578bc70c7217a45e783c3082a2f5426e8a8689e74b8ca608ba51b3e015c03d8705264634a422681a306121a94899846d21f2103c279920b0a922e34c198bd2883300dc9208187006e261435192c92e9a1064381870504f21034224844d1ab9261601b82350d2e52bc01b8697046a5ef43c785a504b1238e3f58ce88fdf383488d46038d0a1a2c61044f39b3e2e94971850310c61e74a2590011e9a20ea081caed0d1e31ca01bc103099e00da081c039020501b602b859525c500e60c3827900724b2411585f900d9114667c8cc90b162782162d2f11ef5040e40380370ae611441f4818701460b146d28103006e0ffc5618ae310a2211445f900318c23174a088c5a88a300dc2b9803707fe21141f4818701460b146d2810315c6214438c857109a21294115860306c20424088807b0be62b0c3e0886109e61fbc39b8451081e33ac28044f397e6277466e8cc322862eb2162c03707fe53041628ae3030e028c01b83ff10a20fa42b988e304322464081870d0f82223c2798bc5193e19644a984150c2617a45038c091a42450c5e1495392a63392279c70d0f82223c824841f251a1b7c3768ca9223613cc6174919afee32bc2f49757083d238e03d82c506be211e19b943c89e713cc20a8847263e307a423ccab19521cb45d346398e1a1f044478d9f2fee4b8c5e385e911c64dd21ffc56707fd0b1601b82c507fe530401b82c5030e0ffc03d84d1094a180c1b08111021208ac10c90370e1a17cc57180a310a21c64bab87c1111e21843f7884708a2103c82486130dd6140438688512eae2e2c3a28ce919922fd48a189e088a31cdc37e903708da264431c82bf08a1211e38697570f8221841f488ff1b3e211cbd592fd189523fe03d862304ea3b4473080c9005e4b24226846d1faa3dfc9018fdc908f4f3c6cf47ef8e0e189421c930b09dd180e03d870506b649240f891bb29aa4af2252c32326450ffe09288fe858b15c401bc0a9006d061e11d92d2815301ecab085752b8e200c88893c701ca3a2201cc36706be048438286ff0e064eb201bc037007208ec115827900da17e48034037807245249d189cd00f608f411d822b043221441f48275006e367c2d780a9200e01ec01385f9108e27346608851108a16bc45f90030f82223c6cf807b07d234140c3844d08da171420783ff057e184c4c68ccd0dbe1e5c2e09101208a3b4c7e28fdf1f960b146bd41878b5e33044228d05139a1f0444787ef19022f1482592c1195102a62af9007004e061c3cb85c11c0e3d747318ed302be468c7bb4037807208ec1159007136e01ec01c823b0456009c2fc88470e324e8c01c822b047a08ec03d8919136e0fa48a484a50206214401b80a9177e180a054c07b04ea144c22584eb131a36a44e68845117e400c7688e6117463f54502802f1bb236ba01bc719274600e4115823d047601ec48c89b707d245242528103139a086442880a9006e1134236840f07fe41244c68984806f211445f90030f82223c3a2928d18a6153401b498d9efa40a4a6a40a9820621144e689190f82231c13a8ed11cc2180cbd594bb1f46144c225898d0f4202a47ea49b787d200e48a484a5274601ec11d823d0456214438c85450abe401c301d583020627342fc8919223616944c2926f0d221b5c30149858b8227344228bcb1a22197c66c8a051da524662fc868315c6169436b926f0c070aac36790190cf512969d189cd00f600e411e8845047608ac10c885100ae129480392f31b42009c2fc8603108f42f47bf840308d9180e6d286030ea61d5c61a8c1117d6300c32f80628c07369442287c1111e180cbfb8caf2519180e3e0888f089a11b420793012092184c32f86eb19324bb463b44a5a5e636946d0805710a215142af97ab2b064bac65792c9089a5d5c8ab886b07f65a4435a90190c950fee61f8c4b0526137c48c852306de2e1a081c7530eae362c4db8beb01122b22036c2bf239100e601c835f066e01ec15482ad04e60d9c09086d31a52401a01cc0391b3e4e8c0868807108a27a41af87030dfe1c141b3812110a20fa49d680a315c601b42e087971fbe33647698d7b196202245084039a746201c422807b13d20d7c38186ff0e0a0d9c090810910a209d49d689cd01462b8c0818d9b007200b4036c80706be1bfc3828367024201b421c83fb108e40a429f406d80f60d7c19b86ff0e0a0d9c090930b0c064b24225884680735d5c4288ae30f8221841f48f951eb63b44730803900aa01b406487a127aa3284502871d11be4bd425286ab13094f56bab93cf10764bf420a8c18a79f5d5c5c587232236197c6184d9ba79e366c6be53cf900e3694bab8845114a231437f870529764f54bfb90f929aa114c9aa85c693d30d7c19b8367024204249d1854502c2057c2af89e905520afcb48827293d31c0c37f83270e0a201c4f493ad1b3e3304086884510a20fa40518ae30ece20cc9e787970b823b4c66c8f77031e28424f4c807108a1c0c37f870510a20fa4ac193ad139a028c5719757020617049ea87c122362f2c4308d110cbe3d747698f77031e27a29eac8071b4a560c4229757114a1f0488d88e510c232bc32f92c91a52312c61f86a525fa55b461a53cf874e2f7a9d6c71904f21a5451e4e078f2e17047038f5d1dea3b4c0c889eb1422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201c05480ab0ef601ec2528359043201b41ae83e90abe10da252c125248e15ac0b7816b039e389a055c07b006e0f44055857109a212941ae91cf02dd02ae01b835904760f4c055880702020f441e5877911fe122e1fe848b08710d6601b83d1140d040601b83d107a602a403d803707960f443bc83590a1e0d7411581010ae205ac2988a0f0bf2463a298c5710ef208ec0a08f4110121124236450f86b21f5403d803706b204043bc83d10796044409084c507f600a42fd888508f635721acc07b006e040439783d10e32143c1ac8571249205acafc846d039e0aac29886448e5f0f441ae807b0a1f1e0c156410180f6040401b872f07a64924965816a820300dc3bc902d0ef60404397850f07960fa41e883d3077a157c03d87d5043201b421bc43702ca18ee8178d2c886f15141a391f102b25d5c4e885c10f861e5c31d829312f210da3e1cef51eee3d743e18e6280db3694979806d12311f5601b83d107961de44d6472f80f600dc080835d0e5e006ca1e472f806e0d74080877907a20f2c08883fb0bf622146ae89b713b90fee4048a0e820301ec51e810108da12a492482fd82d603960729178820317cc01b8779147a40b41e583e907a20f4c3bd83bd0e32151447e8219045608ec1ac88ff0aee4ee4422807b2bf20aac80c867b0d4a0bf4204915d1e825d5c080810502ca0fec4e881e10e5e381c3f592b11796560c3f7865f1a651cbe1f487d512962c6c397494b8b820fa46dd8d111dea3d740c88ed287f75d5c42280571b4a4bcc0368d9f2f56560c3e0886d07f523f601b8a3d07a20d8c19c807b0be64adc1568dd3129623f251ec03707a20d74503c07b2bf20ab2502d2db055926b64d6836293d35acc9e349dd8cf64064afc82a4936f19c433a8002935b1c0c19b8a0e8a1f4bec28748ff8be65b5a31dc2930c761a2457f47d58ec217047f187972b061e5c1498d110e8e1a1434488c524621f5247ec14f02c9221605e93a10646083415247cb8f965a7a0c3cf0106e23daa01bc18711fa00da41dc3c117bd1f2e04f80bb0311061e01b95ed030d18ee149886321ee48c211ac44b0a75061e01b9117030e18ec00e802700521a449ca82bf2e9a08d418b8d2904e60a9a31dc18712da18ea0bac1750e9d1b4e31586291f4d1ae61b692828c7700a40c385f90c7619e46668697057d1ac607084d68c7700dcc1e863a8c7f39e44c28d468c7700dc0c3863b08f217e40138029091a135c50780bb01ca4f1231dcd2924fd061e01b9117006e061c31d8029080e4acc31f90bd046a0c5c153463f830e12dc22686ba8c77100c88b44f7917220ec976889109ed1036358898a830f18ec2068037258e061a206c037081a49fa31dc187006e11dc88b44f3817a1aea0c3c03724fe1c0cc1e84f3066e42f401b983d030e01ec31d418789e601ec2af803724fe1c0c37f8705023a60f40c38719147a18fc3bb929f2b5518fe31f81650d723f6a320c5f9217910363828703081a445a31dc4f3006e1c64236863f221e12b488084d70f960ab496180e50c76190433f911722621ddc1ad81b48c7f1aec57d8d2c89e700dc88b801d096660f4933901683d3310c5c683db17a500de01b8cf509e625b401b84f319ea07a438c833523ba18fc25b84c70d7507a627984c503d114de03a81f902d90a8e3a995c083d300dc67a97430a6e1b4c151807b03d11b4e01383351a990a8e01b85370da613cc67a85f905461bf48c348639a4a32d2151c03719ea5d0c2fc84f312da1a9483b833513a249642a28109209e0864af987190e0e136405484c705461e5c61984ff10be220c2e88c56854721144e8958311fe4c3c4c68d111322577c44285d10546218a4c8cce72f5633724c6c7470bea231442f924d19ce1a2457948ffab0623fc688878111ce23acaef88870ba230aa47fc747214a23149dd8cb28a6f13cc01b853719e91b4e279818704f113ce01b84f30da615c403d8cf5004e5d0c19a81e91a991f2e32586d5a2020aaa369ccf5004e0cd42f08d4c8c731d4c3aa8cca8beb441488d44f3806e5d0c054803719ea0cd438c84f3089610144c844f389e601ec01b8cf500520cd438c85f508da13041fe913121ca09cc39e82ab0bc2429a2fac4f300f600dc67a8029066a1c642af85f504e61cf4155840b0da61b548de45f5806e49642af854509e657cc83b8845139a0424827821919ea5d0c2fa86b50c8e119437e840d2d2211bc15786390f96140c4318cc52a261d4c71b486390c6493443288d511c71d54627450393624c5c20a95b10a05218e3a98ce28f974c6c3e58753196643f461547cb99aa32fcabf8cca8c7318e42d7464da5fa5fbc3e58c7c8c73040c92c81090b5619349388d032afe347a081c1030d161a3456f45e1889647b2279c03719ea009c19a8d4d083302ecafa41e99a4607447754037806e24a401b974d0dfe587c20c84c5006e08d4913807b006e08d4ba6833703d250f2224c40308923572158d3bd0a922fea0f4c0372e9a08d4bde89ad021210642b88697030e4b2419b84f3070201ec42283390e0a0b041f4871904ea4c8c694844d03460c24bc186a5226611b42f088ff21f2103c31c87450fee218c3b18e79056207a2431d75711c6544c280886310ca1e7446a86c92001238e9de88e2930b1a143458cac8c733d7c7bc8e65236a3b52279d757108a) (ReplayFast.packedGroup 6 0x8ec1ae82bf02224b0c1ac42bf908a22e44488c5f0c820b5c9608650830b00dc163811923a21de403d91ab02224c8c8d68809057e440433d41198fea00dc1638807066600e438c908f248a08ac11d8709023211e43808809027e45d48c081cd030911e62fa87f70b5e21143bc975710a242f42a082bf0cf61a9435b847b08161c6c03d84cf08da1e5c2a290fd054634fa08cc7f5006e0b1c403908f248a08ec384822b04321de4bab885100720b1462f84790a8a0462384c76f29a11b86386915a8dab098c50744ed8dca13b233ecd0119b64a2c698465195ce32b2320c8d51172219444886130dd617a42808ce08a0b448c61145039a0e33842a38d3688f316bc42288b9112211e428192c105ad11e62d784788a07211445c88910c2a13dc485895289db1d543ab86e717fa2f8c3e18bee88f3302c58c4437908a31a462f872f1865089633d82250cf90fee3478689195900e601c82c7006d0a9e01587ff01ea14f2150c07b287901269a880490b7100e64038038853b14143834079a2624e3a01cc03900f247ac01b407980f2131c01c4103a11619ea03cc03702060a9c11d822b00f20494783856b059d040e1999255028e0fec013811109da041c67a90ca80f30a9c01b823b00720a840888103053a33d445084370d6e422c8538078886f202445086910cf211e48f7429d820619041508111054e08ec01c869125864e52081c2a102220a9c1ae8109202600dc01c865102061b3c14e437da63637a498b429d8e3249bc84884cf0b49040e11d880919ea00ec84880390d2201841998719053a4e5433c878d08de102c4e6837d076a03742a28747118a217c21b81032236140c98d4651854e0a84088835d006e424411d80390e3240641acc691272a133c36785a524dd0a861ac82a10c8301ec36a45f5a2fe10e4842864085430a9c01b8039007649641ac86a52122214403084cf054215140b79313039e414a1acc039006e0a9c92c908f0ede1a4436c92c506b10a7614e86d885435d5c9ab9013223617d485282a1246239cc3ea45f59b4e1faa153c039098e0a9a1fdd1ab06661c6418082630be90a9e01c80370d220fec01482630bf64094153867887f7413c01c8037248a46ac0888691057e0fec9ca42a7a2020a9a1fdd10126450b3ebcc908e81fb1d9c3ef8bd9254e2eca01cc037007203f42a28a00807300dc8e18719006e0ccc03080fd00720f2c827822b047608648488cf50bf21284167869513210b3e10a8ae3059e1d4c16283fa859f1c2c5ad8c350a9234246438cf31a4e343210ad31b0a924c9201cc03706661c648d5821504560b3c08880390beb20242504039859e08541ae8219006e424407e806100720b14571975710a20fee38587c1111e4e14824928d23b2307a167c215045600dc8d580fd0a8a423c3bc811982320fea10ac0372356424407e924523a204443bc87091012283c13182148233046437d8a0e842b00b403d84d1032f0c8c1524119827e1afc01d816a81fb00dc1998719059e03f439c85f30e0e049497d40fd806e0b3c94e8061066603f48279259043208ac11d81191012221499e90130e8e231444688ab26ae2b8c85a92eb18c103f601b82cf0bea08ac11d8219253a065c1ae821502324d5c07e802a842b018410a419784324a74030908f0ef615dc207819720261d1c462888d042a1d8430a92e0842b211c10a45f5806e0b3c9228119025a4a74030833310124cf43288ae30be91946922840d10de098c90e45f5a0264d5c3a388c510a21c2c45290b517fd0b3e01b9091059d08562fa821517fa446c38f8c5a8beb17d436f86dd0e3e01bc20f45f58e8e4bac462888d17ba0854960806e8a6317a431942cf806e0184199871923560b3c827925919ea086408481110bea1ce413393e718ea426c8ee83d90ca21a9445e8531261e1b844c687212d0e1a1468145f5806e46ac16792590212413c115821919ea0f2c03083330e3217e425090130e8e231444688ab058a17d43418ae3132309e44bcc96d095a3572370c5f513221b743708e36915726c445592c122a50b3e01b8333059e252e39c82670dc7517ca7290c303b617cc8998648859f211c162975710a200dc030870b0ece42d488d88330dc6404c38f82cf24aa303450583d926111c268d583330e320c04384826309422024380811122e914c64f185950a61246663888c491fb1a3455c4885879604b443780fd8d2a03f2423c8470d121a3462e484795b21a1456a483b8d6a1fbe2f995b88fd732943478b128fa71d4c3aa8d2a8c9b4a8c56d44a58e1a4592081c64d02050ee61dc84a50fa51f569188af50d162b823e1c41528ca11123d1c41526d21112397cc6518461054a2346458b26542231dcd3d1899040608090008c733f1c27d8ef08a63161c4fb450f87660fb4252c3b303ae0ee221bc6e709fe18e2080d3bd17ce26ca054cb1b16321a14588406d90762b6a01bc06d098e01b401b877900f602a469683d107960404962910106b319ec33e84c1044b17e423d410180f60404154811102423fec8809394815300dc036807b07a20f2c054822b268104064238362815708943d140a9857e5a42036c037079601b403d8a3d0ef61294055880702020f443bc87d5045608ec1fd84c522fd01b601b807b01560f441ac835d00da18ec0b7406d806e0ef41e583d307a2)) (q (ReplayFast.packedGroup 6 0x5a9a5dec07b04a5246648c8746976704c453c4bb1879e0cec0bf810f027e40240834badad92152cb534ba594a20e545a04ba389ca155481a42e984c60ba25c3c263147527962f686930cfe27947da4b5badfa2b3a5a8d68d16852c6e227921a95ff1c2c51588c50e8e1b74ad44a2b90be28aa57dcdbd168d2bd6184932295e30e545524aedad8a1524b6441178e02045cc0241358e0204d24ccc12f02dd26062d0801902525a7a417c981191a0f1c417497392e60e544cc4ae7a2d200ac38284550a8525c6a8e839512e12b8627285550e76051cafe4adf828e05a2556c70b0e3a4bd24cec2bd1fad215e465879d118a215c4ce4aa7954e2ab43478b5095b30f1c1e28982959315ac81a4ac38d0e1a245704aa78d0e1a245534aab87920f1c55546db879a0aec36d4a5d8b2e121a52cc16f02d6073e0e7814e945732ec452499d9fee392c426c46f10990bc697282f09323150491c484d8d4a48e2096c92911f604b420e81148fd709a4a729723242d04b652e812c8c133064ab68c16825b413c39f980700bf017c9e8803710a204b43a986091ece0e4c331847917162e242d58bb915621054b3a4609825a00dc7b3847912e621442d58a2b145a1d4c38587671066296223cd7bd0ef63a12096c03705cd01e63488efc80bf017c03c812d08f2367c42287f70b5e213401b8471291e313203ccc6d00bf11e409695830e1601e4193803710a218247ab8f6708e25304173832d0ea6152402f90b48c1300dc2d58f6688f31fac03c412d80f20ce419b8f3511f501e68b1803700f20d8c0849827025a267442687f719820fa46cf8ac3108a16bc4c888a50f8223944308f6708e21e1423c86091866136c28084cf058d18262d78845063e26b47c78fc70ca2182493444798b5e21143fb884d0212103c23c4991942232c458e899101123ab2561cd9f07d2609c01b95b5063e26b47638c231eae022456d499d825a0d8c03c94c1006e04244ce82e70ea62b0c39e835e958721443858ae30f82218423897ef0659267634993788c971ad4b4890e52fa6150432549919a962c7410f8a9e8e7b1ad44ce46b18a823e32196ca4707262e2a14eca71043e2bca03cc07906c61cf438c812d053a04844048ac2853b00dc54b831f15c60b143588991065904b6092836280f30d8c39e871900f21c64096902306be1de414e861e95871c1c2778eab081642f255fc1f130c207740b34ab985721b6a4d6c9ad14a901e634985ed00f12a1e123870894f31c846fb4a618f364354bdf4a5da48a04ce1f78132947b014caba4a1b8ede0d8250ac661141900460248010935b26b46344a0b88ea0312501c0372d8d28060888121005527e66b9818293ef2004ad543f987f20dda4f8ca6f19b61984672432d908a330451a8a4114c629bc5418a93065a2a624f1c9e318ee1a3c57849e38d121a1c56f49dd82e25162196c5e909ba1cb419689dc931b00dc09547ab8cde1eaa3eac7d5131a2a424eec415150d26de27297a6935b0c2c56d49a7881e5e9a4c8c70b148e294451c896f148a5d5c52783c300b926363438a5c92f30abc237919a92a728fc63448f5824a23d24a5ca41181e1984603490b921627d42c489d69217165c2c58c90917b269c1c98970916b00dc53c48ab8e1622d2442c21f083d21be01b8a5484df00dc13793d7304910362068c9a8d5b2ec43568bb6900f090cc03405d882a01723fac2431dd11fae382912f2f4d04ee09d83d106be08bc93d47d58d162972397cb8d2eee2e1238dc0371ecd1c2611985f48dab1a4c457826e807300e450d868f14c11ac601b82711f051ab62a38bbc8cdf1a243438aca8beb408c8cf440d8a8e32121fdc7550eae2afa1acc46d094e1ac215fc3fb15d21a1c58c40f593e227e201cc6890d0e285201bc039057e0f2c19a803704ce539484780f52c7a32da163ccd3082a326a15fc039006e0ccc4a54279a9ca5c8ca2f423baeee313206ec9c907862f7a01cc2bf0cde00e401b83cb23a208ec06e869519ea09e42fc8978847b28342c88d3a84570aec1dc4039845619bc06e8695006e0b1c01c81110242202436a840d1e82487201cc5f5007200dc1639245047a02a410c885106b119be26380dc80f301e430f45f5842603722beccf12516345a250ccbd19925ddc669447999821f044308c3308a3544c2804437ac521f021f2c41f0bd231921acc8451982317c2288c69208e599a16bd0cb21c606c206ec0dd0457424401b4119996233a46a88d5302ee34fa06ec0dd2b8e046401b833501ba413c1159259079608ec38c84a11012052c92983e50bf249ec1dc866f1e1a16943be90530f1d037606e82bfb08a00da06ec119066a5d3415f83590b4a00dc2b880dd07ca3c3215fc03902320cd4ba6904f047a16bc326925907960ee4157810904320d643fb8845006e1f4c16b8797198a0afc46a96830d2221e415190830d4a0f649e6817128a25ca406e86790a8a11bc6a4857d19910b5e01c87d30232413c11e83590fee0cd4ba6864d07961c643e88436857f21143fb85af057e22e446a86ad05ae224443292c10cf90d6683b811881bb0cd41e592590772413c9e6945101ba00ec1c142bf908a16bc3208ca31406096c5884119823200dc1f390e324a906162158c88823300dcc22811902121fd401b82c7100e5d5c42880390e3216bc3fb81850432) (q (ReplayFast.packedGroup 6 0x31cc1118c3f244a2b3a240c05d0d1600d4030870b0ea61f0444789c11872314c9468223190234f462242cd967a4e0c59c40a18e161a2c3a988a5113200d403090b50a8a051c05084e521da48b421d85a711be0f64b4d82551b32477c9828ba481431d4c02e868b006a018405096c5082a1ed2050c05d006a1a2c03090b509021c2c3a987c110c2223c45288b10a8a1f3c31982cd18e2007c91387ee80bb4d5c01a80a100ba4434030873f0e1651ec608868b18ce159c0cb840f085a106c8b28f4504921d5c2fd8b8717c1017602e80a1006a1a2c0308635073a30d49058afe8c6b1cfca3d405d814200d4030870b00ba3044161c0370d16018480982c3166e30bc2f484cf186240446148755083e0d2c3f342c38d161c2c57f8549167226f45a78c3c80bb238c2ad8c3500ba1f3c63340a1806a028488694c1014200d48e883d10ef2413c92283330e320fbc08882c3081317cc82887eb071700ac20496bc858700d4050839d00c247441e880370ea61a2c38587c1111e1e8c5668a4727b630ba0fcc4150a0102869ab81f9014200d41c5809100c2133c40541f9806a02841c5809118221d4c345870b0f82223c03090b50a8a065c207916516824dc456b40a1806a0e2c19d868b00c2530485a80a115da48fc1ec88df014e169c0fc8b1b0585028601a838b012202820cbc4cf00f6166428487af09a21c0438284e721a2098c174819687174d5c31a87530d1600d438587d70e460e2cb64896b072a25bc51c8d3d149525ae3a98997165e34f459d480b8ea61a2c38587c1111e41a4405839516f2284a405c997154a2d0c6068a1e8e471a2c01a8061216a151438e870b174a1ac439147d7806a304431a868b006a018485a85450e3a1d4c38586b10e4630f45ed89c51a7a3122391c7530f82223c45f85990bd24594946840f0a1213643cc834b132e2cbc59d8d3d16711ac63eb854e8c6b1a2c01a8061298242d43a9870b0c6a2bb4b62814700ba2e943e68453051a423416146358c6a00d460894c10d2e1a2c03090b50a8a202c0a385378e4614dc3828703029a1ac4c09480b8ea61c2c34588a51162133c3d187ef985e55ac61847a38ea61a2c38587c110c201748bd4723a47e438c05346358ea61a2c38594c10f82223c01a806127a20284b6284152092543cc2d93211549028601a80612982028460882cd8ea61c2c1668acd00ba2b5a166c7530d161c2c3e090690c66088c1669543083d18ce59b805d16810b363a9810b17de30ba050c7530d161c2c3e0888f00c226ec4cb8987082a4dc2048c33b26a248ec90a80192939017e59c8b3b20ca2cf201ac73f006a017c01b935880bf00d4a6f8bc527f100d69e8873f0e1600d413a866329620e4c827809117122ee45c2805f0eae235445c83d110ca22441b397bd02121e8c1964035806a291401a94b10e7e0b9c7ab868b209e1c2c5168a3917fe292a01ac73f0e1600dc3f7951f22b21a2c01a865f0caa373c8b79691055e371c3a98767101602841c889a5264631d418b8ab081435a441578037132e4c8c1848317059a2a9201ac73f006e456434587ef2a3e1c2c01a83910142373c31a8bc50c662e1231ac73f006e45641c880a11b9e26943458ab10c6a458463b40a1934a4c8c18b80a112d62ac201ac0370e7e1fbc8ac951f006a1c8a319c7570c651c8e39f80371b9e1a2c63e86358e1618ce57a9268806b1cfc01b87ef2e5a456403194772a3e15ac03d8b1f0e46265c345870b26460c5c05082a9154a09540448ee51b2e38ec2a588a51156226441d93450bd2459431a8633094600d2640cbd7178a2b4a63ac089129123c601b8b468fdf00dc39f84cf0fde31d41c88bb91b8e1cfc01b88f098eb1cfc01b91591ec61cfc01b8c751b8d31f63aa8b3a98eb1cfc01b87ef11e316646e788f122de01ecb2382651c46139427390d121dd23c63428c748fdf00dc39f8dcf0d0a197c8ac947729822bfc2a487ef115723c459c47ef806e1fbc3aa94748fdf1a1432f80370e1601748b793230fde0c2435288aa94771d4c3e0489b8bd2223c44d946725191f5651d83950fa931de1118d7e98eb1c2c3a988a518e722c4ab5474184465ea236ec70b0e8239f436e9060969f17a402e810b169d31c62a68415088a270437598549823099cb234aff882a2bfa5e7d7a9216a088c5754b5596ee2d8c0318b5494772f3c51d4c0f8216507a606c30b276918c6a2085190c612de61119371083e103c37695070f5d25ae11180891d6106567cb8f811c5a3b940ca896a969f1b9c3e14a3b96f21a1c5a742cb8596092a05fc243017d22d62fd8a3a8bef0ccc45a429f8bee0a7a499c75b12652fe600d8bf8981700dc9a14c09806e5eb24ffc0372155262e2fc898a9283139c4a0497f92fe27fa313c7270c4d301e07c8eba90832104b534a6d8ad629b2601c6872b012ffe3ab914297f71d548ea4bf38e4e39d23ebc7d721d92fbe32a8e8297d71674983492d8bd624b2165c35b059526562d18ef88bff1c342ff40bf806e02fa3dbc3c30f6d0a7e1a089948383070414f4be7a956308a5eec33d2181036606c907295572aac4e0430d8d0a0c325e7c68b22f92f2e1578948978f0c2c1684bc585764d4400c801d16161c0c4fc923a961705246e0847a95e75bbc2e44aeb96162bac0318af2978756d4bfa82671d151ed639f96c50f6a) (ReplayFast.packedGroup 6 0x264cadd8aa0902f1a1447e460ba7f21c743a9866b0a9a4cdc462881710be4fe458f8b85134a042c6ea832b0c160d5a4e0cfd90c5e3eb24dcc59f0ad648324d5c3cd0576260c4d588f0936f1c343468223202926ae4c58343008126a65a38b2f167a0b5459d4983879a0aec9cc85b91316025c79e901d291603624b5d4df0d4a1a9c73392968e5f2e3c39789a487570aec4c583cd233a48541db86cd0755237e62c8c3515f64a2c62148bd8bd24d1a38dc2bd20390fee38688a525d21f8411183fa8d7326ac2c88585135116de4c18ab715662ad42a685b71fd6063492f464b8d4a0abc957405f8bfa017c01b87ef00be1ae432f80372456192c55146b98e361cfc02f8037002208647ab88bd11be0ef435c8f71120f0cd4478c2bb0a1d237e01b82e70e3a1d4c345911b20923fd42078415136e0cb2405c5b12ef11c6e38d805f006e1fbe9ad8b888e37017c01b871b0cbe133c551471b8d161cfc02f80370022086438d822f07a209047ab82e7200e0ffc2cb87530bf20cb420a90490c663dc238dc73f00be1a2c01b801104323d5c17385970ea61ae4bd490490a8a103c20a832d0b32049428846b98e7e3d5c9938393197118ce19a82bb24762c2c6b980270305067692c8a03066a0ee202fc05f2f850246207927c80bf1a2c39f94190b2e017c32f86550e8a02441e38dcf22de133c41d8dc72e5a22ac385926c8123017c33186550cbe50642cb868b0022086439f870b163e2d0c5a08a1f099e20ecb4888f12e5a2ce4157875304b62a9423193f917e62cba02fc73f1b8e50642cb868b0022086439f870b0ea652c402f83c72f52412420f87c10a8a103c20a86ed0bd241a4a3b916f06ae01ec98581090a1a13a452c405f80220864a5887530b2e1a2c39f8b1f0d7218ccb96807b0e36532c11b82291e0e388ca3a819d22de024402f419da51a222c801819d30224d4c352831723fd1c6ea5882cd2092107c20785e9261645ba35ccb1f00220864a5885970e7e1ae4a6593f9046e08a438d94770ace4b647838915022649e47bf81488e374fe41de868b082a1ed430a88ab1116133c8019353033a45bc5cf8f0c8d731d4c34582190e7e4ba4bd49049083e23942a2840f082a179ca3b859924f2153c59d926309ce3c1c59c9025040e4c44ab6419d8d72504207ec07b13d1024638b84e5199e60ec39b90431cb200aa01ac46f265900469e88035183a00449e880350122413c4d94011a7a200d4048803701fa00447a38cd1032f318403090b5221a4e12048c0fd002200d49e88197192a024403089c3187631448e6819d2705065e01a93d113862cfc8e68091072a293c00893d1006a3d1c07e819718c106763aa8c46832f01843a990b50a8a4e14608819700f6316c267842d0836317412486a72dc6098cbb940fd81fa1a3c008803527a2067438d8c610676018401a93d118762b5462892150a9616c4802471b833a03f40308011006a4f444e18c3b18a22f64390854b0e8e231429bc8732eee311a0cec687006a4f442678c5c81fb4f4401a873f0e364ffa048d3d1006a4ffa008c091006e004401a93d10e7e44347b340e784c658e2048d3d1006a2cfc00893ff072a477c5274011812200d49e880e7136600444d840e7a7a200d439f809118c21d4c01b8c2d13863d1c7b391d1248a01841e88109073a2b546d4868f07c502469e880351e8e039c9ff8c610ea603f40488ad481fb2cfc4e191cd185a1c2c34787670fbe067405340e7a7a200d459f89c3239a3d1c616810b17b21d5c9ff839500c2293c02e80e70d2e03f46d483e30d0e489c62e40fd828e156c29b40e7a7a200d45ec8757138630b459f810b239a3d1c3858ad50d1e03f202ec01f07ad00d602e83bd006a474407347d78a961f3e2d890628f6b1c849b3472396720f1c4de40e780ba4fe4a6f80910069017601a80e7221a5304073803500ba4434922810900c21c8c3d1cc17184a507c60a472381ce00d48e883d10ef2413c92a8301028e157c80c908d28da40ec2a0867e81cf4d5c0734635920e4cfa073c0e7006a0174a558c1120261c8c03089b918362cd460b8c1f0a964cfc462885f255a30542b5863518421a1488d8755183118d699183171f2e088c56540e78e460174a55803500f60f9cba082e30c6a0424a558c1100c2305460d8c1f1832153438f80e68e470174a55803500c2304426784ed8e16309460f8c210ea61a1435392f8890326e460a8b35182e40440858e8e853b26e460a8b35182e303c61240a18696107a02ec05d2a3e017401a8061014200dc8e89245221a0f44c138481005a1a2c57f90b5053a5ea2240d245021247441e8910d209e00dc345806127a21c2c92a83012dd2095480c908d09da22943e0889910c251b4919843b08a613646cc81f900ce2bba050c05d014212043918c590a96310a391c03501421204345872311c601849c18c428e4700d4030868b2f5201742408b3d1872088c390911b0eae3202240c0a10e7e51ec01a805d07ce01ecba082e3090218d6876922d3076048c2258f2f160200aa240c05d01421cfc6be84808c672cf40318b36890300d402e83e703c21a2c0308aff2f5230ac59b82230dba2b34618801f244d028602e868b006a018439f875301420b3424094b927065b22240c03518221a2c38587530f82223c452803500c212049c18c3d251a)))) (q (q (ReplayFast.packedGroup 6 0x184166899f0f9e51ea166c06104aa1cfcb5396c90a96404c3a388c5111a110c461886920060b32221c73f17ce25c4008868b04322c02166d47b220e1e142d886a507b22a3c4b68e6d21a2110c015813f018d0a7634b85a1023e0f54abb965d085a106c38084e91e0e182c55c4255859a131c03082cd062e095401694b5118a2234809875b053a4c8c10c834b0d1613048298fdb0286460408487a286974a3460f857f185d0b3614e83d504aa00b480980610e8e2314465888d10e61e74166809911321a141a5863124ba103c5d582192582183c375961b08ee010408781b318910b3680980610eb6180c2768afa853b0b3412a8061098e2744565868b05390b3612a802d202601843868747118a223442f89c7133618dc19d9215059a0f6494b935328a650aa31bc02d00c21d1c462885f138e1f8212ac2550c135834550409381262602166c8e32a62229212ad01300c201ec2b582e92a3e004410c8229046e49447838ab3062e134c15591ff298a414c12a86a5028605ac283846d087627cc9fc82cd0d162adc60f8637113a23a43044ab79926327488a8c8695670ba4008823704523c1c10c856b15662ada5b2cf4f21c927664ec8b6496f342a41c44b7393a22d9c6594b6d93da27440168747118a230c42f900316ca2d9c91186a512d92d9e97e97ef186d2d969268c3496bf051c2db83131e8a5bfa5aec0990e361cfcb6496a72d8a1c845aad3650e8d25ae5aa899f0e36018439f96c92d4e1c843a388c510be271ca3d90b50b6242944b5935296ab1c6c030873f2d925a9cb6293f90e421d1c462885f138e1f849d3499f92ea0e544cf4b4f87b2485a3eac02d0e7e086403085fd27b25b24b5396c50e42136c2c68747118a217c3ea83d5013237aa3eac061138e5ea49fc833b08d6060c91d41018e7e086403087d516964244b4c83d10f1e27345a7868305ba00b45b685fd02025ea25a7c3d121221c642d2877c96971cfc5f396a700c65b123eac7d5024a5a623eac73f043201842fe8be70b6e5b24b5387d50e42152c2c797a90e8e17cc462888d16161854b2093f89637180cbd4475b8eca1d843ad8b1a8a5f050c2974b2f879a0aec8db4b01af524a3494b4affae820f9c08d8aeb83da07cc0a3873b270203145b2828d87d60a3244ccc5518624d9461f434ba02600b43a388c5119622343ce834b16e22c04946858d04322eac5b9434b918a2234461875b0e1a18c42c68c53187217a494684db06961e62318c8cb0f3a23144468c2f15fe30c228ac70d185e2bac61385e9069618c445d85150a2e35d2318c89911ca18c258dc02d12312c065af8b5d15ff44849464afba02601840168b3715eb15fc59a4aef8eaa2d2a575cc2f2ab2309a47ed11b2f520d4c49944eda02601840168747118a217c75188fd0f6a5fbc1a884ec91fb30bc61a88fd18612b6601b80a700f62b64b4d8f250549271e4e88685138e2d0a3f0c9d127f200b43a388c510be446c3ab87e106a62f4c5eb928b17a1271e4e38c3f255a30c24cdd28d252e266cbd44723806e53040308723058613b2391cdab28061ed43914ad98e7600dcba086bf277d2b2ea6080110432404c0168b672f51035686380d495430f5403d95770ad65974216841b0e021c142748f550082098c10b82a5243e4b4455042e98b3e10942b582130a12250408987010e0a10cc02082e8956f238c00882192a3e0184276868b2092103c166c0610a1a1424084877b059a0cec11542cd8e1a5d5c20f87c10dda41a41ab82cc956b01ec3f64ab3a8564d4c94b95590e452aae207904911c71d4c4714aa18ad6047c8704a458be61ad487289e908ea3f6a4f4c3cf0b4627a251cc477005501aea1c806a941730a42c28c2a93d3025440b872e8d73132435c49a98f82551420f499795d62d541e28bce926f17cc89995b891fb4cdc465879d2ad5205e0bf810f035d112622684488e5f25b495782bd00551ae689986b8812b046c04a471b926e0e545ab46b98d2a282c33c460b8d2e2c2cb4f82db192e19fa2dbc02928f1124e3ab83bf11490dae38d8ff080bf017c1b5865f092600dc2638aa289270dac32f805f0e7e131c6e7436b86d60eae39f82e7006e371a1b5c05f0e7e1c342fe836b006e3d5c0ce83ab1ee20e4c7c296af14962ffc09b8685149a132c55143ab8bfa0dac0ce80370e7e3d5c38e875300be4c7447e86b907564d7c7fa911b0d1a439c55843ab865a4dfc99b88c510e62e3c5c289c5172106761e5819c86d7017c34a873f0e1a51d447e972d0b5a16141d58391132e26a41b594770e5e1d4c99b90a5257e231435283d922ae4674552436b8b5a1c743a9854d20e2137499b90a5257e11bc46286a506d6124c33c43aba8ea1cfc47e972d0b0a16b4a58805f0bfa16dc305872f214a4afc1d586a507b2467440b43ab8bfa017c39f88fd2e5a16dc305859f0e2e51d42c285ad0ea64cdc95f88c507b20eac4d291571561182ea3a85850b5a4fe4305872f8a9646c4455460b8e3a1d4c99b90a5257e446c46286a525e621cc5478e390e5d16dea3a873f11fa5cb42d694770a9a41c499b92bf08de16dc1ec8e870c1523f6262805e8143028498f48858d1a22122dbc8cd110e2314439885f13a21d4c2db951522ae3ce240bc70d102e23f24e2c1731fd5264e13e928291fb00dc38e8753266e446c4628ad91556) (q (ReplayFast.packedGroup 6 0xd3c11188fd159903be2d5802d01de2d34bd440ef8b5600b45e78d190e3a1d6a003c06b0bfa1c5c07785670b32040c01b8333221a41dc09283ff0c9e5d14288876f0dfa001c55f83eb0709040e07784cf01de17f4035812b042e0044a6f85ab00c20bc4081810900220864a6f85ab0e1a4d5c47187c1083e41a437685e906ae2d0210bc59903ea047c58387ec825703bc035804d07ae00442cc856724c6095410288a11e19040e00882190f5e4d5c55540ef80d601840778037066604ac4f6910d20ee049410c885106c21decbab95310b56446cb22904881df1c5c03585fd01de15ac1528217049601ec18684d3020610cc0278251005208148c782ab0a0e1b5a219c16f02d6050c86241038ad6047c2d095772cba27dc3f992630c2e106c807899d0d22040a10bc2a500d616ac030873f0022085c08f85a12aee5974b5396c917ce103c20d842d20f613a4390854b0b1e1f2c3a38e71133a4074461957d10822382152c56b01de01ac2fe877b054a092c931807b04a2081421983d71142414a219c56b023e59741e783fb82de438c90b42a581de0c34809877b077a01ac030873f002255dc1e7842d24a20a945de8bac861b1ce425842a58b561d1c462953907f503be077877b077a1cfc03585fd15c6018421980112aee103c2169251054a5a9cb648be70a96163c3908e70854b15ac03d8263061a0a92219c56b01de1dec3bc92630bfa01ac1288207041600a40128379a72a0c3ebdc867e861b047c817816e81df03bc03585fd05e2004408f85a12aee5974216907b0e0a13a478387cb04d222d2178c24b058b01ecafc9846856b0ab4191902f12d103be39f806b0bfa2b8c03080ef0432004410b95772d4e5b245d2840f0a9618d2077c56b00d6018439f80ef1f2e085c5d640ef8ad601ac2fe824b00f603bc0b5816f02864314abb81f32f6a0ac61318323055503be030806b0bfa092c03d856b15c60424027811f04a2537ca8f80291636463c20790490ea603ba10bc011023e1684abb965d2bae106c21687010e0a13a478387cb04c6267410b40ef98ce17a4946841f112a1ba440f835716ee152c5b5406b85e21314035969902220f448e8804f1012178c17883330e3215c418784cf0d2e01acb4c811107a2474402788090bc61124178857121221734117803700c217f41b482b5210a11b4158819d070205740a994391e923d947c080ef1f9d0ad625f8d5c85630184035969907a24744117843306f2482c3a98111009e202434b803704da178c22482f10ae2424410c85fd08da054c8f99439033a0e0c89d82c505620f64157843b0d0a1a2c15a830d19063a4c4ea443b8e1a1d9c20f88330dda17a41d28bda86f30bc403583d123a208bcb4c804f19d90c3e39c862485e31a5c03583d123a25a640929091045e042403085e308662db403583d123a20de416996990222013c39f8719061e4e5417886cd0f1d10ce088804f06661c6458a8c0886f301ac1e885e30e7e5a64088812521224744117804f02120ccc01b871900c22024af4802d061e1e3c5b2901304da1d1c462885f16da170401689cd13b22d9c5b98fd31f7609f4523430f80d65a6408883d123a2013c40485e306661c64af4812521220424030825916da0bc60359699024a42442d242b78e2e14441bc80068203113c255946c80d701ac08091a5020238840354101856e133c08042b785e21cfc035947b2d920184b53854b0b62429495f86a507b20c3c15b96c4861f01843908747118621a439c84db2ee229e421d8131240d0ade2b593a88203040426281010ae20bc4b64806b00c21cfc2fe8be70f6a5b142cc84d1061e00441ea81f52aee047c3f68169085a44d496c8a6d06f60adcc0b430fa4121ce42db9263061e3d141348389070a5eecb8b410185e20184b6487210e7e5a9c2a58747118621a4462885f00d61ce408084330faa5b144b5842328d64a2a219c59f0ad6427c90484d9086609a476185252e2d0406178806100d62d2c080829d00210bc603580a78e72099c35f963d00823042035c0a7099e13b42fe80a705e2156c5af81470e7615540fa806b2f7e1ff40b480cd00e6043c35d8697101219e22aac4c5002113b605391d305e3029c26784ed2d92029c17884c5014e018439f8be70f6a5b14abb84670fd913b605382f103ea15c403d816d02863c32178c2f1014e13142b896c900c21cfc2fe8be70022180c3da82190b6e5b142cc926324a20814a3d875309da103c5d2955926a6393482444eda4861ebc653918e85e3029c2628011046e08a4053872304ab166492840a780c20954053907905e22d2c26380a700c2095483c82f1169617f4035855f16bd0bce57583e685e3095457f80a784aa13b42aa84c709da09542aa91b10bfa1a8c00f855f014e2d7c17188d905e20bccb4d81d11e3d155603085fd169600442aa8b5e89db18c412a84ed0fc2095427686310abe12ec05397410c162b623f0c55f0976029c99186379e5e18da305c26306fe1cec11b860a8c6f3c94b9a463184aa13b439d8011045208dc2af80a72e820dfc305d02b054d13b68d8844380220b3691690ed096a155457093c103a65a6c01d97be84ab018412a82cd07aa110c5ae8b4a88870b3439f82552d4e5b242a5806120261d1c4618869200651ec3c285b107b239b4b2e42cd8e7e0954b5396c90a96) (ReplayFast.packedGroup 6 0xbc62b5807b0d2e2454178841b089211b2178c113024643440208f4505fd0b0e15682c2854b098c90f82f08417082c2b5807b042610948d88941054a463a1b4d15d092d0d362b690368697321464d8be913ae5ddc648420baade0ab410580370bfa0b0c0898123069609441038029204a1b421a5c07b024615ac9918bbd21a2494420d877708da44042a084070cf1082e00382ad006e537c2fe82b52a460b0c15287d30e1a22fc8018123069619645038251040e00a481282cd04165a0c98880ac8697001c156803729be17f415a95230586042415287d3069a0d2c56d434d8e1a22e4448928d01d22df21a5c22316890a96089812305490b0e03d856b08650ade38682c322ca2c5a156c6090bfa001c156960d056b2b8c93b85ae855b5834ab78007006e569408f870d15b60ab410c95470fa622e445f88912c4221c4003956f2a8e41e43cb811f0b420ad41e789f702e215ec62642b5acba13a437e811f0b4215ac03d82b707f50ab6ab780072cba1c1438084d9023e41e42d08717006e1c34ad295470f2e1f4c1a583cf170e3c1c03882ad056a0c2436686910cf219ec23782af17ee26dc5b7434bacba0bc4783842d2aed0bc613192172e463b0a161c70d00d645945be4137ac824122076c75301d9040e111806b2c8603a2076c22301d31c344d440778e72099cbd0406b8d1a556a003c00700d617f403b925506020b641e583eb01d217f40358077000e0c0416c925507960f64848803d020603b4346898715a62b7455e813715a103b684889d1060217f416c83cb203200dc39f92552dd20fac1de814700c203b41619245129e442403342d9806e233a161d0b52f52087c56e4103806e040c3468a12820700dc01e909112ea45c41809255028e0184076904f248a0b64b749019215a019c50940ef8e76426c1348ae681db17f410c810322e501de03b84c500d6001c01e80ed2d8a1cfcb53858d0a9a0184077821b0d1a5ea40d083c506762d1c99b89af1675086e5788a1281db001c8e9806b01da001c03b803d00c227441f397410abe0b8c0848ad904ce18dc263906b29be1cfc10d93611afa17a43a99191083d086ea6f821b216a24cc1f189ca84372b1459b874115990676a818a0a832b051c39d97410abe043c08d802b0ffe112c29f414d96ee16345b140778bfa01ac003803d028e1cec030819504962d2c008855b03ea1ff4bdf8169019a010c022810f099e469403b86bb018a202433c814d201e60620cac06b0b5617f4003803d028e018407380ed29be0044a60821904a2040ebd48545062503b657f800681cf0cf4073403da36241e43588442800f001c01e80ed098a040a095c7eb20a1040e4f69091066601ac030802d0e8e2314461885f200621a408187610d1a2b345698acf15ba4a2c2d884db032a0424a44852306c60784098911e820701843a388c500d617f408189d1033a1c3410c821f209e2af44148986820700dc8b8897522365ea485a87570432413c52140ed807a4ddc003403d800e131401e96c90e4201840958aed0e8e231442f96c500d61cfcb53858d251603b4081868d1549040e030806b007a04ac57696c50e7e5a9c2c696c90e421d1c462885f251603b4446800701de0d2cbd487390be6068423586b881db0e541a9835114261a34bd4403d8256001c035806106d209d416184c5202600b43a388c5111a217c439810316822cf44848b39154a24141cb8b370bd24a2c346882305e2183c01e841304361e5407691251675040e809802d0e8e231442f870d02061d643468acd15a62b5c567928b0bd2136c1a688ba82071d1c462888d02064a3430792cd185e314c372866a8207040c11196ea86974a349668b712f510bc6446937516e24972161c06b0e72099c1a5807b308e0c2460882190256001c161802d05e10d2e2fe8f89108d0bc603094b511961e74462888d0e72183c2f386eb0c921a9436386b500c252d4461900318d631540ca8c3e858701ecc2384cb0f05065603087850b620f64b248a788257001c263806b0256537c00380610e7e17f483582f104965b24390856b042610944a082c3231e1e6c0ae81950a961314b5342c3800e15ac907833d04d20b0ca7242f1800e15ac907909f04c63b0c161c1431e85085619d90508257583400340ef8bfa2eba003c06b00c2001c077812b2122133c01b94c1002208642d5870d0586085490587532092213c1788549082a305a178c9bb159a3054af882d0833b5ea40ce88508587004410c85fd12ae5ea2095c06b0b56001c077806102560bc4a6f801129820864bd48743061a0b0c240430d899e01ec3c1984685e30184003812b01de01ac0fa82f10ae201ec0b7866902360a94809812b00f607d42b8816f0212133c186884f1692482c3d187530a2a152420a827b18790c3680985ab296a2314446834b02062cdc6f48b34854b01ec15242f1800e5be2152c73904ce426cc2391010c9104ae39f96c917ce1ed4b6240ef80d60184077909113da00b42d58011139a1d1c10c97a906fa2312077c12b054a086403585ab005a01845a5873904ce03bcbd481a127ce17cc4cb83d92f361922077c061054a0864035876501dd0a960308b4b182204ae809806b0b5600b4030875b0e8e2314446834b020604ac57a8ac4825701843ad802d00d616ac48c8e710eaa2bbc20a8b588207))) (q (ReplayFast.packedGroup 6 0x1c63486850a0a088497488e50d2e485415d947b07b21d4c1eb42638e2e1684c2283d50f1e31fa0d9d845014214442408007092603fca3f8c690d0a1c3466088d510f2098c074841f20960424375840f186610545f381b31899098ea3f8c690d0a08641108a6f077e098c211841517cd124e05098452d4e120428884930a4b163cb068be689276114050800728fe5a9c634868509262f7c3ab8136892741e4512811f0b4231a4342870d044229043ab8a8311aa21e41ea85a9224a05c40d781e120f90efe3868a6f14820efc249876704c622c440f841514c62eac89e92988a236114050800718d21444a3d868528ba1d4c265851584422952288c0a1308a5a9c00389c90b2231a4342945d09021c342fe8511079a51ec3c787531cd222945f388b11c961b2c3528309151e1a5c15d91288a23001cc2289c90b226114003945d0d0a1c3466080a128f6141411080e920922f7c084840f24fa18ec5124505b08a02840038a5489ef13dc2c88a1107fe282227bcd3f07fe34da279ca8b0b2225f2276c9fd142227ac4fa80ad0d2e10047fc44e998021edc68b44e798261edc69544cb821a256c0744497a71a5502240d845000e17f4050824b09022dfc5148aaf0616087c18f8f928903611400385fd014211fe125967d063e26b47c944438e725a4480c8f8888271a2c20941bb89ba151423281bb290110ee2a38a7088670ccc5bc4413882a098a206d56116810ffe34283fe880f295c87a8a4887ff198439286a7113622cc363828913250fee392872714ed05de386817687c70c043a4876f05b10f5e3c9841e872f0ccc4f7812514350df62d68a7c86a70efc5a24349960633044c78b1d158e34f457e430d867e5cea17fd4bf25810bceb41904485e31c9c2da858705450b0eb158c4c856f1c3434282ac856313742d687250eae1c348a880b307424c7a105c4df17f5028605084cf000e0ac4050966b18ca31a41058c3318da09ec20a82b685630ac405041018d1a040215bc4c518450ac6053830c84c71c3482487c106a6223c430936e84ab095455783c1166509561e283bf158d02861058037000e028493b82552b4a51746198c57062e14ac053932305e6319410c85e905621054263826316a50ac63b18607056d098e2f487650eba0d246118c41082a151c1614255841600dc12a873b028e039cba083e70abe0654171863726460c4c74b87b103a657f212ac0a124ee082c0038255062e029c991821901fe30cc1588d3f04c634dc2f487530dc21a2c2638c9a85630e5c18b80ff26460864158868b2c650b1e23f910685631c340bb85470a06343c2f487530dc109560509277041600dc003870d05e20bfc12a8b7519f62c2469f84db0d1a088c3a987270f8221848f58d370bd20ac41be81f9098e1032131c4c7058d0956003820b014200dc93b82f105fe0f5c13182551689098e93b8415098e001c6114255806e098c2f482550d1a2b6a12ac70d04aa1d4c6878b1d0a8e088c0bb42558e1a22e43e0889110c2095430943d7a3d602821cbc4152c650bfe93b80fe85631c34a7c42a786764852131c58d162e1a3415840a1806e001c050826301ce61140ca945c84c7001c0508263006e6114ad28c57014e31941538c6c856b0cec19f961b08ee47a44ca42a7a20616c46204263b08a31a2050d84501410406111841e8143040410580370bfa02840a380e707ce157c0ca82e30c6e098c66b87e084c7039c0ca80372e820dfc2af83e70e764c8c11b91bb054d028610582ff006e001c1cb868507ae098c5ba8d3719f6194c26d872b01fe1f4c2f480a084c70e5c00382630fa600dc0038b450b1a1a1438688d510ca17a4329841f000e0d4c15a43d78d0a001c3868cd3197a338407f8ce9055b1cac35382ac84ab088c1a98254872f001c634437d89b653ec49742ff820201ec05398471ba63d0a178c00718650b0e26d872b21910ade62b8c330eca0adc15291f716d10ade1a882b5a5163102158c70d2cfe140c0bbc4f70dca1b9c98a86128203082c00398450a0a040208cc7530d4e20f2080c007308a0464053820b006e0404a2e8c6918ca315c57f8176820361141058119014e040400396f304c61f4c53f4263800e3192080c007308a2614b7980370562098c60283e702024e22158c7531aa50ab62d882a282ef3104619817718450a965ba93f516c1098e38688b90f82224443082a5153a098a152cb7f28de339208cc007308a082c282811884ab4a2c57e411984160b140038037308a5694b79807b0bfa0ad438682550232039cba083e7032a042417187d30c6e35e43204119ade604642818c0514fe1d4c6878d3f0a8e33a212ac5450abe046612a87530232343a12ad6f30e1a0adc45c87c104aa224443096730ca6098e670946f16f90956b79870d11aa13dc4438ce919a631e44058cbc84a713cc191420b8416133c129414382864802129c20b04c601ec124812304a60952124c5670b325d1428884e909ce10b402082a50491098e10582ad024601ec12a82632bf20aaa156c5670b32144403d84d1085a0ac496c420b855a00dc003870d04160b0c0848123022615ac174807b2c2a5174a9182ff05e20c5c2699323013a0864829814302da07844f987d30f2e0df43458c2286fb1f0483e90691a5d0bc610582f105850bfe07390ed089600aa129c22904a5) (q (ReplayFast.packedGroup 6 0x1c050807901de043410c864d025649640848adb0d1a1f4c035412b8c9a04340d940ef8432424419985fd20ee04941b0877b01de040e51e813681df5494660864d020501e6c22800700ba424432680ad0e3202848279245221a0fbc6608111021a01e40a3925506024234077812b15b61a3410f841f209217a42638ca882572a2c54f8a1d14de2a645418a410d1a0ac203cd84500ba4244003910d021a49140888109209e33041f7864d015a0ccc38c80a114aa2b6c346821f00d61ce409590511402101403c41b39982040e56d868d07c902b602e80a10bfa02b40a3810307a2178c8e884eb0f9a3022081d2550602051c39d83330e320b643bc83cb211a4064871810304d258d431e8a0122ee0fba081c135274102b60819845014202b209bc7391dee08441c2410380ba4244c22805d0f1e0ccc00381372d320f4408491d1043209040b987390222049484d8c690d0a040c23583b905ba09647a185a4820754443cb87d3021a1c3406e8bdf25d222fc3e0841f11ca21c443086df09da040c2be84e7138a13a20b9d8450142001c6368c6914aa0ffc632413780ba1c6405085fd026e48d432781730e7206cc09281bba07a3c6a0d9c5fd014204dc0b9805d066649640d98211008e06ec10bc37b2e3508468b981bba1fe53920d9c05d06664964c2280070bfa02844d6831f026e05cc39c9095070a47c48b9901900963b2c7798fc11f9a3d641d18191136905ce2fe80a1026e086418f8007308a26b4054864d1c020f9427984f7047904de02e83330e32474482792450ef204dc08883ef0256426c1c587f0826f01748e887790142001cc22831f026e4b941368211274104de7c18a54820727842508bf480d71c3420f87c10dd617a44308ce10a0613fa02ec007308a2d1402e98450142001c2678c69147e6114050800700ba01ac2678c690d0a51ec3a98103026e30cc2628be70b261054209827b069e0d446328615234a224c512886509b607e209bd60d0539040ec2280a1000e017426785fd08fd03feb0680e9809a085a035c05d099e0284c22806b015b001c4a9406b80ba001c050984513925174a3d806b186602442ca810b0ea6611405080070d0a1454074406b800e0284c22947b00ba01ac048c4cf18d101ae02e85990ae2001c0509845139251743a98685098a2f9c2cb806b01d2590c825406bb08a001c050851480bb611402e80071689017603580910142611402e80070bfa141433086571d7e319439c8a450961024e23786d081230284c22805d000e0244003984528fe0284a3d87532d4e01ac02e8a25015a03fc63485050cae31940498c3309b6151c322813681270f54b2e80930e0a1fac78340ff80ba198428240ad81426114003805d12a6141432b80ac81232954c228007020501ae03580a1308a51ec00389c92d4e017407f85050cc2024463440ff8ea61c34b3e8adb14aa198414b80ff18d101ae02e9845000e01ac28281038cae3884632406b8142611402e947b2d4e01ac34b810280d76114050947b0ea6001c4e4945d0e1a17f4125967d15b601ac52a829701ff0b4409b406b80d62a2c3308d3a80d759f4660870d0bfa252c054806b0b221d9c46a881f10f22864084810b13e2084c1a485c10f2e0d2c8b080891d5d01ae50a897c80bb61140038b4500ba6114050947b00d65a9c0d9800701fe0cec23182bb247648540b883d9189a1614b158a252e0e5b7485480290bf637d458540ff80ba0284c22947b0ea601ac0d9800728fe03fc83c817317ce5bcc2098c3282e70f5404c85a305ae051c929969b067a0cfc15a826d132a439408d8f7e81ff61140508a25000e51fc02e947b0366295411080ff0d1604de2638be681ff611400380a12d4e16c43a9870d026e30cc07f854721f904de05098452d4e001cb2c8753026d01760509845036601acb53805d01230f3419d8007014261144e4947b08c60aeca5080912dba00945974091a42a0f6491d81710b220b0c512405d800e0284c2289c928f65a9c28a805d17be30cc4ad8c4d143250844e2405d800e0284c2281b300d614544e4945d28f61a74b5380910d162f9c2cf810300ba0b349238d150a6a245455c4103800e0284c2289c90e1a28945ef8c4d06561c9c2c8875302e6137c95c97770d4a21d443d88a71066179cbbe40918b221d4c38688d5012221e4512823b17bd01aec228007168a06cc05098452d4e001c56d967d2b4a51ec081806b01fe1a4419d87530d1a6114050800725d2107c47285e70dd606ec5129707247e0f643c9883b25c906ee34687530e1a235443c81bb220d040e050984528f606cc00395a500d603fc3a980070142611456d868d2cfa107c2f480ad88863192035c0a1308a51ecb5380ad000e2b6cb3e95a520f2047c51285b10a4a1c9c2d087530d1a1c34974806b0206420c435840f0a8a0f647369804815b001c050984515b659f4ad281b30d2251ecb5389c90b221a3497488e50e1a1d4c46a841f099621e42f386df0dd6024405681bb8d4a19e4237932d189902460749049021202420d9d845000e2d142409845000e14440d9826301fe61140508007077e29541318c3318d251ec3c783ff18ca0284c22947b06a20d3c34296a7000e3134b4a84dd03762f9c20a960303f106eec2280a10b46377c0dd9021232a28942e085471c510efe19d98450142) (ReplayFast.packedGroup 6 0xf407d966b099e51ec3a989c915b60c7c4d684c517ce45840448d8305a208649e840018002474c01e40018002133c01e400181f61c54000873904ce2f0c2f5865c800305cc0a6803d01f659aca0995a50ae201ec26282bf018233946a98cad0b261d4c3e08861000207d49498693093100066568ce50b26342c26d8b19141a50548b080890001030601e80fb2cd605340a180c11881050e03d8571028616740fa929309321dac2f284bf0b950306262807b0ae203048b0941315b630cc4ad8c6d1392308c26d87531bba02244308001800214041bf840f231d05ce01e966b1689053607d8527007903ee01e80e3800e15cc62f40c1898a1fda01ec007308a00f407180612d4e08840a596c90e42152c3a388c510be030411384c72d8a1d6c15840c1807a038cc2280070442052cb538b5101825b142c6814c8183038c01e98452d4e001c110814b2d92152c03087210e8e231c38580fb2af62f9ca6f80c128f9053610d8b510d125a9cb64854b00c21c843a3947b216a0f140e540e3b08a00f4071800718be052e2af88f927a1038e01e9845000e5a9cad28adb18be052c071887f044e504c61984c717ce1a3c0a68b4511aa219434c8a250a8e524473f872b254a31920a6c75328f5052eb5395250b1a56fa071d845007a038c619941315b631a434496a7168a56945128c4d0a8e16a40dd40e3b08a00f456d831f135a001c62f842b2af603ec4e48be722c202246c18d8701c60b4207dc56b08561a7c1308213240a44b42b582130b3e14249078123242e3b0c10393950992469a01ec007007a03ec0a5823f18a1052e116803d000e31440c28c2b005a30e40ce8061034e52d207dc0fb047a03ec0c2819d045a03ec01e81850d8a01840168c552a9606cc3a388c50e1643a40a5840f216a28ac66a414b868a2b0a07dc03d000e314201ec03d02e61a64a97814b007a08b403080fb03262dac2a58185296a30d40a681a7918a136c42f84fd081e43a20c9c03d01f6064c11680fb00c21f5c59c40fb807a05cc34c822d00c203ec621887f093206142a58c351a3252d426d88c510be21cc46f8e7f2a32313c0b8962e81f708b401e81730d3221fc24c91eb01f6067403080fb005a52d403d813f034e42d411d825921d2109c5ad42598e3a16c4a0f936d291108ee3e78c26834f068456283c5135e2b420b9c173034e00f20b9c03d045a01840b9825916d62e042a58185296a053411d425982e600f412c8193832643a212cc753045a00f40b982590d8a404c0308185005a52d40e5911a84b30d1455341cb877a068459c833b03962cea0b9c22d007a1b14809806102e6310c635854b030a1d1c68c823a82e708b401e86c504b216340c28cc702e6309a12cc753045a00f4362901300c2061401694b5118a217c12c911b053a30fc61882b1836e43a214ec3450cdd096601694b51186400c5628351283e3fb211dc8c510be43a42078427085647dc42b8c7a8327109c2158b4c82e7152c03085b1214a1a9c0c28192807b08b40b9823b01ce051c01e855f032a335c3f080108477001c0308c611876152c2d894b5119a221c2e8858f098e30720b9c22d00c2001c5608c6118ba1d4c38e8ad50d1219ac162817318c22b0411d82590b22163c5da89c32c1a307212cc2590d122cc467f82638a96418a12cc7530e1622949c18cff18e633f211dcb0f16262bdc9fb8b0c845b08b4c228c56845b08ec1168137047f1a64a97814b8932134c00c8027029623741f381951e1508eec228b45045a611409b869909320614874840f084e2b6c11f8d0f19621a3c11d423fa1d2109c56d823f0d1e308a11fc13f0ea643a421396f3081e4f4410c807b2b4a1c44452876711aa239440f8865047e32f4a5b810902d650142a287972c9d08fe88386a50b8a48e2116c22d308a04ac11ec3e701ce5d040ca902f264608fc3ff91bb246508b6c228b45026e1b14c228c410e2204dc0c298452b4a43a42078427057e5bcc11d822d18c908eead28ce90a8e4f22116c2ad18d106162b580fb030a58f421f85eb045a199a110ca4f072a2cfa108c7c711ad06ee3aa90fc83671c8438f8cf682e7001c01e8c2c826f6114095c00718bd01e6344865b0d4e01e2050c68900f34bbcaf5405d8b6217449429440800f01742fe800700f20e741908c0880f30174003807901421ce4095846b1e1904ae1e891d1066615c413c803b01df050c78640a180f2017405080ef0bfa48d438c8739066617cc383812b024a40f2095c5fd246a193c38c8739066617cc383925906c21de447f9025042613ba077c05d00f20ccc38c91d1209e49141f7877902221022056d0190cfd01e600384cf02e501ae19997250865001e02e871900d65a641e891d1048208bc00387ff0bc6051c92a8c0908aa52948469256800f017403583d12d320424c228333000e4244092822b18ae31044e48c3317be4a2c42e891d189901ae056805d014217f4035814724aa0c0416c83cb2dd20fac84690192442008c9ef406b80ba02b438c80a10bfa01ac39c80790c9e48d4077844303764962077c0ad00d6017483b844280f30174050873d23a101ae03580070142611452a865718c901ae02e80a10bfa01e491a806b24aa0c04102803b05b228041e5821680d717f40508079246a0174056806b08860f2c6df82072d2101aec22805d2122))))) (q (q (q (ReplayFast.packedGroup 6 0x1862073c00100220ccc1b0877906c6091c1198037026e1074ac740a793da446a051c3d104864742035ca9300c2045a016c00714ce317c0308c611876507c61640118022039c267800718be01844e18c5118c230ec2c887d6802300040738037000e2a5c00896990212049409589c318c230ec0868c2c8023000401b80e7152e001c18f806b014600440848121022e45cc72e81610261004601b80a30432001c56a831f152e49645fe802d014e15c40088131a0aa031e9c28c5e802329d45498a690a922ff454b8977152a2a4c5348a9107f6165400840a7800e49645fe802d006e028c91a91730076014c2b8918e805b21144d88037152e299c05389ed005a211c88d40a3800e00dc56a831f152e49141f78109018e045c7c192e500ce1314051411794ea25dc54a8a9314d204362ca941e81f747443bc9245006e0ccc38c815501f60e2497293a0818f491408480071362299c0638847032d01ae0008037066641dc886812506c21dec2b59263059e3bdc37e806a81cf1cd493a80012cd6001c1cb8a6718c2316c6288c3b18ba30b402ec54700b9031e6988d431a9619f46808d472aae2172053cd311a86352c6808d4701520ab2008c6891311000600380010022029cb3580c70ae2039c0fa810d0d421ce499993790bd60bd43348b04821b0044053966b000e031c0738001021a07d41ea859d0ae25c4479a810f176244d2073c0a70ae20004003966b0022031c09880e7022d04c6350873926664de42f59711085e0bd4582813f180e05aa08bc011014e59ac0008007018e04c408b810c8263133c05341178022029cb35811717ce001c063842b034a164c0d384db081e51ec0b98001029604c4b888f3504da04fca02838302120f64a0d85008263000400880a72cd6069c0b9811717ce51ec2078007018e10ac0a58131079a18b2098c687034a164c26d94130ea64fe46e287c110c2256c28041178022029cb358007018e0004213810c81f71bec09a40c78442317a053c0110002029c0638e2101cf5c4435080e70c421864122813081cf03ec79a40c78002029c3508715018e039c39c85eb2e224de430c8f3505ea043c09f8185280a116c0f681f322664eca073c001014e1a8406380112e22043420798452d4e039c217841d1e6a06940ca8137021e04fcb9881a3108205c4b02410d8d420c4431040e78856045c30c40c7818e38840638011014e039c000887f2e225b72063c011014e039c93b96a700021a840d3822710fe0b940ca81a5027e24b49b596f1018e1ce417a8387032651ea063c011014e039c93b8227032a069408681a700021a84172813f125a4dac20791f710ba400cb8896a728f616c417983d9018d069eb648c4081cf000405397110002029c350871501ce1ce42f5937926662c1417a846503090696b628c32834751f46264185827e07f2073c001014e1a8400880e717ba5b72073c011308a039c0c28195ad4e1c6c0d28c40830b004405398450296039c08696a7030a43a20c9c3d90c4d0616008984502e6109c5f3868728f64aec02e8c4081cf029c00086a101ce10acb978ac882e72e94632414b96a231a20a1c15904da203a098c7150e0217bc098410d933e043209bc02b04da1afa098c73b1e8a323c01540fb84da04c207ac6a10be208c430f40e78e02505c78340d781ae3ca2053c011000e088409b4011814e133c0738aff0021039e00080a7062e00440a380e70abe5d0403d932302960dfc11b93bf11ba134c07d40a78022474c0008fbd02860184008800701ce029cba083e7032a31746289287183a052c0f08c2d0a9a1b72053c01101ce050c0308001000e38e4053974107ce065407a8c5b18a230b408481e10e3e15343cf948909b2177a0a1c0010022050c0a386a1047212642af807b03464c8c07d972a829743b422590d08287001c62f95c7002104c639d830c8023004426780011f7a0004003813118a216342c88c2d0c12270a098c131000e30ec0308c510fae3182098c1311f7a0002098c01124ee04aa008c0011f7a004207dd29302d6074408781fa81c70d4ca3f8b328023001c6308007000204c40088c2d1876317407d80a718b6038c60e85490d0e4aea008c1310b32001cb35800101f61824124812324a208a40088c5e826361140038c3b18a2317c623806120c903ee2628001014e001c07d83d50132583461d8c5b18a21cac09b8061005a2d5461640fb8002029cc22800701ea0ba461d8c5b0e56317c03089c3005a30b426d879f02162cfa01ec4db04b216c45d9401395ca1c1a000c0070002004c07d814b0441004e01e84cf000203ecb648721000e0884030803d0ae2050ca5581730b3a55ec0fa96c515da164c26d879f0e8e0424461816f02d221a4021813100265c742914173800203ec0a1803d04362d44344873f28f6537cb64806102e62bb44b990b482e7537c003822127a215c438585991d0210ac896935728fa49e45a7948e81f700f42b8807b01dd03060a680e88003030407d8001007a05cc2ac87d32b4a2b6c267855b028e23e40fa907918d25efc6268169282630cc344804509ba161c084810f11aa2194280840f0b8505ce06080fb000200f4b3584cf2b4a2b6c6208c690d12050c0748be7282630cc2c9966b28f6313426d85b505e221345fb414d8b3a047c218979e8287131401e40c18002) (q (ReplayFast.packedGroup 6 0x3dc19a800d145a4a3c0ea927f030502fe92c904f009e00cc9e680f727ba081c0158219055e0cd41cf8347001a3ea46f68df105f2071c100927f1f6e1ee47ab80bf305a0a5c2108a1304b61fba0e3c73f041e00cc0068fa9251e3c4c0e383e1106e20941cc420f81ee4bdc0ea91a90e661ffc6eb420194aa2e649c58153251d06fe82a8181852e0a147cf403380660fa419a83cb0a1e0fa40199259022206fc50140df87964d8c12140338346200c019978f0346522c006829502a6558435d81810402037c353820f071e2e520c0d78f001a060452886a71f723d2c1b88a2c852b02ac9ce8168841f5e3c10086a7034640dc5a04201a85a2d0a06fcfb904ee037a0c0d42d144d037e7cc93b11f7209f47e840ab83a20fb201dc59b28e500ce1f6939d03a205b2006c00d206e09c2006d0ab001a5f4ca3082cf27ba3b24acd95e105b23d5c01d8e61006609ac00d80250052083c73d83d1270e44ac8378181119100ce0198fc304023f24b1280ab1b8500eea30800d2fa60b3c9ee8ec900765894135801b005239ec1e88a12807709ac06f801b00520c741e88e7a801b0034a30803b279609ac00d80291cf60f44a66403bafa60034a3082cf27ba0a5416b8289052e0b6401d8e6a85b351847ca82d91b3e04b47b342d9abc23e5402f8d9e85af5f4ca3082cf27ba396c7e4803b1b3e578409682d180be3d9a14ac29505363f3a006c00d05a20b5a006c2710e6246344bd906d063e1dac3b7800c85af0b5c16c829105123f3a16cc03b1f220a5c7cb42d79cb60a5c73542d1852a0a3c14d8fcf27963e5a167c3e92156413a166c00105f50b1616295c7059a187431087030ef20d7c0d142cd858a571c217841d059a1de473d81a2859b11a4217845d058a186c8b59022858b43a420e82c51e3a571c0d142458e3e0912162d0e908ba009c01295c702824f7c0d18115140246eca02406980aa42bc034409b80320d0c91d809a81933c74097408da37e032404642a596ae0a92161c35b277d06068ed904f03010ad6457826a85631c3434288be853b0004a3b803706590a366db827993ca43a2136c72907b64542134c7530e1a3032133c5ad28521004151426182865a4212cc0011ecd09267fd93a0848b1cb43928bcc84870cd4287423f800251da053c0a717d908f600093fe847716c4a469106846f00044558c40820f1c04381810684634acc0148a9a845b3a6c433422182865bc210dd7ed04363504b3e8aae84372a4c6a08b10842f125c9c689a2841b1a9c3949003112e50441b68530834f04940d3850a83fb16dc23d41fb8ac22b7a0f9c6a10bda1b6c47d41cb848604b20ddc00107d106ceb4083248357146428f8f48834f1c1437e801306c1069600094b083470004a304197850a0a6c7284195a1d2129c9a741939f62146c78840cf819e44da0c2c6b521ca5a442f985a12aee4994216820d08ca3cda0b5c00100bd050e2638142815b02b49188d0282874b0c0b58143009e012c2eb81ab02fa414a0b9d22b0fde15fc196416b840e43a479a980d2d4a414a0a5c753155905267d282831cbd051e00093448287081c1288037275504fe3428436826f192c80a4135a4761c0c0a441338e220f1c45c41318bda36b4a2b869f022f12ec6ae403f89b61c942c685b10a8e441c163967111ca239c475885f10da221c94585210ba600fc46b843d082d040e38794ea81f7088c10f8b2b006e28d2077c2232381039e08f979e818f15b4b0b950c81730eb495540ada462346a053c7ad017101ae05d832480cf1e2c782402d881611ea009c76f20d90046012801904a1001e2d098508003001c0088001002617ac4b183048027004400083330e32001cb1a92550602178c13482d914020f2c0538362800f00440008007181630242f88304800f004439d8001006e1c640038c0b1812495418081470052083484e91d1209e178cb74828d211a51b40119220800f004439d8001006e001c8488c0b18120c04014820d248a178c18f83e301f62a5c56a8a6100cd00460088739005a17ac00083330e3201acada952b04664a947058ddb217e004c92c80a78076085a016c001002201aca699091014e042409284cf0059029e0008037002201ac199925906c60d84b4c80a70076085c90c40a78e7253941c290c32dd216f2035c0a700d600440008333254a376c87440a780020ccc1b0877900d60d8c1199259002217ac39c87192666107417a8f35113e085c009406b8002029c0089091066601ac1e880ad045609e2056c0012122029c092810901ce00b403583d123a200ec0779091024a04242b8802c80d700040538125021242440088333006e001c18f80e700d600b42b880ad29ca054c06340ad800204440088121213609a416c8a010ef20f2c7a780ac814f0004199925900221ce405386e2818f031c9c540a7800242440738103014e0ccc1b1803b0a5e3c32053c0072d3249645fe89b314ce317c0308bbf108e029a081c001006e5a64199836324b200441b0877b0205039eab080118002424400886930002004408b80e7048e08cc095c1110d5d045e073800102660042086c70f05a22722073c00101ce0434199836324b205a40b5803b101d039e000801106660d843bc83630466496401b814301ce1bec08694050c31043600080110666039c37d836304660d843bc813f1e6a) (ReplayFast.packedGroup 6 0xfe2f482e8801f0f0c2c885b10e4e1d4c01f847d0d0e018435386a90d56015417a9083105222fc46a8bf320fa0f7c435885b03ca484400783a1031e07040788fff09c211cc42989250f7d003e2d88591007e1a1c39383c308fa018435486ab0ea60154601908317e641f41ef88d510b6079490886a70fba20a443585470a8a0bd40078fff0912066c20783f307ea0424075852908e61364429850d129a1efa007c5b10b2200fc34385cd0e4e0f0c23e80610d521aac3a980551806420c5f9907d07be22fc41588d510b6079490886bd0d4e023c414886b0f82062c1cf808701121ecc034800f01c2016c078851701e647c472184611ec103ce79d84611c7d03c629483f90f31016e3a985b10d561a9c39386ef065e14a41f9805b033d0386271833101e5003e3de90d9100a003c07882b30751023e23e851325b901562e685130b820f0c01f847d0d0e018435586a90d4e17342d885910d7a01546e885d52712220c25484a710e63874712977707ee176a02ac5cd03ca078c02a84a9094e387471283f701060dda02ac4d725b6038406d8dff1ada364c02a91bf0f4a4d32030c08f0d7a16442d887270a26173488382a320ce23a4386879d0d924b7471984ad0d76135c31180e11ada1fe414c95d30f5100fe030803f04c6558412e426398b61c3434282f5189109761e1808f007e16c412e88e5223a098c386868505ea09da131c001178109761e1808f0b221d4c439835f2eee3472030c03f07861644aec82b70a6e239201fc345007e307cab083c3011e097401f8c6504c6018463c4263878616442d887530a8e48bc42f97f123ee1a0ca27425d8786023c35e8ca30c7e1c3417a8c90811f16442d88753011e098a030c03f078616440c5839f0ea60184bbb8875118e0e0c12e8c6480c316c41bd8c9100c2098a01fc3c30ea6576447288e710e6231cbbb838319221a9c2c883c3056e5764472882d10be23ac443803f182a25fc60e403f878616442d8854709b600fc27f91470ba50dee2d885cd2a3e5d5c5ce8be3139e0f6c88e83c311ca239c1af88c706f60e0c1c08c9087071c9c2a5808f0e8d0e062e685130b8225fc2ba8c6f07d24cc21bdc9d3191632945d082d517c90dce4c589db203904062f4810086bf1c348c1435b87aa31fa06ac56b01a90d4e2cc92df25a908061e2820086a3154c3b6874c811b00047fa402f805e02320dec001037903be34680ee86970f3c40b41f98b2607e21a4c0010fdd0cfe19f9518865b0004196433d800245ba199c00115450b9e00082e686430004238431d80023d5a188c0011b8d0c3600097c285870004a0040f981f20b0a182c5872e3d039e2d080e6853f00041d5422984520a7a181c02517f10c06000959a83af02fc5bf40b983ae02e217dc0011e61023e2a5808e85f31a5c55c42f78cb6234217ac7551a790bce3a9883c85e317e422442e98b261f0a141caf92b79065e0cb8e6505063eb2172c3cd11e1097e12d879104bd0b7620e933285b30004b9642d7949a0004bea8b9085a31c441e2868911a90a5653c836f257d069e2b681a6851f01ec0d1427780022eea07dc0fb157508d62f7861e841f00048ac42018d1e1f020f5c74b034503ee07d8bc0838f1c4c38c81a2837f0994b2341b9823a57841e981f50b3a2aa48f1418180022e6209cd1331ccd033e0008b8e8197151c387926c8193119c69640bf8e7e01660008dce808b1c343468bf6806700a400e8250800b047401980bf008a3b2400280cb1cc10016019800d017e01147648fa900b200147e482f701a204e47ba8a2d14ae23dc4b7928f06e604948f88a471eb616540dc80cf0f421e9c44487e503d616ccba94005808a00cc006800502a20322002c0650066003405f80451d923ea41a38f75000a06fc0c0873f1eae05b48f888c8837f3b44035831f24e60b04464808a837b1cfc1684181808a02fc7648033068e00347d48f75000a3b447d187a7104e0604947839a83033b240198ed123e223240c0808b21120b0489591a8800b43cca9d8f9505820014752413981a20bdc0a891e71e56462c7ad40cb806600340a980c9a51e28b2022c033001a01149c580c9038e0544947811d11b2200c5cc805f1ece072c83740c9801a00cc02281bd017e04740f0938b00ae0324729828f1f0e43cc0b68eb523e2063c7a840c984ee0db41418b851c924b1472b83a31c8247c40b64045806600340228fa9050a3f82022c15d019201147c040c9837e0474019800d02a64a3c05f8b85050a0a447c392c51f360e8c1c08f50808b00cc0068153251e01140df811d134a04e406480cb03ca2e4477284c52f05032605f8033001a054c9478b8517360f7c1ee8045024a2e2c08e8a5b022224444868109068e3d2410084a3019104e62308fe6819300cc006928f1716296c5cd8109068e04e41cc873f00be4294a0f8f670b4e11c40968235019104e641088250f8e1f8c09c823b03d506fe00681be8403437c444941f10420e620e3cf6d050639120decfa9050639820c0c0331eae367c46440bf80664f748279259279a013c07b80bf05a660b4384831e817f00cc00680bf1f923e7c1b68a2d006602fc7e4800d1f3e0c0c1b6925902120cd41cf8347271606040ae81531ee63c8c5cd81bd07c220dc83b927f21ba20945c58a5b0272507c1cc40bf817e09f492c8033279a))) (q (ReplayFast.packedGroup 6 0x32a079c0b9005a02640798e9f028637d4995817902f606120a1c08100fa3a7c8588e8d1d8215040b981430f7506161ea869b08ee01040354179831243c4790802701ee236494c847a8293026474f802d2196026405c8209128503ce05c802d013201f433a80f30e661cd439883e9126a5f447fd808d019642c40a440f3805a19d438980f307d6023495593a522bd023605c809900fe01f40468ea681e719d4079818507aa25b45478099039a05ec9cb811b005505260e981ba81e702e4016809900fa5b842a0847b004e052485896e702e606ec49181d301e624ac4a28179110217420e9c92300fa033476d851f1d3906ee03e8ed31d9a3a4428f895912ba16b44aa4149817200b404c807f00fa3a9c754943b019a06ec75040cd8efe248c4b285a912c102e604c90410172030c0ec81d303ba11048aa85c10aba033205cc02d01322684820871308824aac9f587070b8e01f404180811d7a12e425a85f3029224d2016c02d017205f40c2c1ed22a902e67a1802d805a020c03e809901020aec75e402d8576026474f817d0002061405c948b0e2660dc016420980fa02047628ec10efe3ae20c2c5b913e610d415d919d2ec23a7c33884b302fa2c2c87885b6829347d40a48eb2813302640c287891cee08244a184351236098c345893084c724c40ce807f010601f4131895f185607dc20a926084c7249c03f808300fa48a443b8859090e105448f420992860f540c287891cee0674495817910ba249c3c4807f010648a42d6887b10f220cc4758917123e251c88e84dd12123bec48841858132020c03e892b02f2215449c8fff123505e6493887100fe020c914894282e742c42a087130e664df42a1802d01864e920a4c0011ff5050e28f892281973adc773862f1db1023675094951d5101be74389db0269014601b81d6807b0004037873f00a208fc16c854d034a067414f875300be01ec046840f082a0c342d180cb266e00f446282370abe4c2c19e85e9098e02fc3c7835f1aaa0ef48b640cb80a201bc39f823f011a1054186865f098e0162046c0510e7e01bc11f82d90a9a067414f808d0caa197c0a380591076299411b408d80a21cfc037823f05b2153414f9337118a217c9c882fa80a301bc000829f0e3a1cfc02f80630e3200dc1e995ed2bc249fc19683e90e0a1bfc19c80cb0a8a02343a2854d1b3a2f5c0a1817311ca41142d394d50a7209bc225805114f6433c0a48a1682e7000402f927f064e578410c8037111a20b430a87630d061a2c1d283a706920abc0b8901f04123512065c73f006e05e4190806f065a067414f871d028605cc19980cb0d0a60a20b9c001006e17f441d84c702e505e60378001006e0cb402f927f2bc2067414f85fd09b6050c27e8865119a4cdc91580cb0bee090413041438e7e000402f8037082a0d2434a84c7228901be000805f229e000402f873f20f201ba065c6630cbe294a031c06305821cfc000805f20f22634037c2d9046e01bc83282fa80df000402f873f0caa197c0a3818500b1018e13182c10bfa1cfc15880cb006e0a7c38e800100c60cb4190831d2bc257b493f84db04320984193814300de48ac3af40cb8e7e0c44000827700be0ac439f80cb054a2cf438e8063034a08fc11b85b109b62c7c14a8655028e291403d830d0c4e53840bc40cb8562067434683c50002032a13bc2b1033a1a3416081a1000209dc065c39117222e2c0658b8c84ef067439f875305820684000805f05620a947398277028e197c02c81a500f65a44130901905510ac600082b300c509de39f819d0d1a42d4188406384ee197c39f805f033a1a3416085fd053e1d4c38e806322360ac401b83d32bda49fcaf0811d063e0cb41f48d9d059608649d395c90c710ac639f82d90cd608fa031c29f04ee197c39f878f00be0b041e283c105620684aa58ac500c6153459a933712261be44d782fa8567017c160883b02860f141e082b1259a552c562865500c6592a158c0372bda3e146894143853e1d4c348805f033a1a3416085fd2a2a239415880372bda5784915814304321d4c0ce873f2f52107c6ce879285630a7c3a9819d0e7e0b6411f833d0a9a39ca149cb3512ce2b1213bc0bf006e0cca131c18b02d5097611e82c316f506a62fd82f8820f1544aaf40d789ca035cbd381072b8a06a4112c317034506a606b927d2362089400f8915174657bc9f0825d0cea06a489d425d81ae041c8ff93e0844b00a412e410781ae15448d884e5020e097481a410781ae153c2a891b1089649f448a83592bdd035e2728e5920f246c420d82630b32141c12e810701ae5014171904c820f050401540d789ca1544a6a80d70d2e46c481d93df0a82113c6ae40d7a362106c131825d0a0e139472c8551005605040b4841b09ca39648d8826304ba00ac0a085070b321a5c83c855105c64d3c06b82bb020e19e48859026820f40ecc2f810681af1a5c00f9199044a035c7fe903a84bb1a5c2fd825c84c7491c20d89151a6a1a5c20d91b104bb0ae4187867a803300640299805030508263b6876f100107062f486571109067e1e28100831f0a4c32d886281e73a6428e8ed881e3082410389f920b903ae22286eb03f103863878bc680f31d4c03c408f84460bfa043d7a3069e1d4c10682b080d3160c284819c80c30c2c9e1405b806e0c8202ac65f18c9) (q (ReplayFast.packedGroup 6 0x136c2d883b081e31bfc382800123fa114c2268321219e22a2051c08d1cde00841c98c5701be06746198c6d0e52017462f8275000227240518bdf24b2413c4ff8109024204440788c65213656cc19084db0b62151ca7190f481e3496419a83cb139231b43a9807d04562b6a051ce6f00420e4c62b8c6d05aa028a06fc021072631b483b914f17be028c16a89c881970fa4b4080de811b09d473781a280bb00841c980a500ba39bc5a2405d86ca4f440108e6f072609d4000823300ba032c9eb808d140249641f48d9f058a065a065c2330599017613a8e6f064200841c9805c811b009c543405d95b631b43a984cf18ae089c8d78c33033a49fc387808d139236e4b19402184ea01740658181004203c4000812d04321a640e5870b053e2ac48d787530bda43a493f8dad081e269412f834881e30084065818100022e4c033c4cf0079008613a80cb030201740108001037a2e4c1e9811d2bda00f42b891348043019c13a80cb03021c2c02e8001039603c414f8b97063a2ac41a48693004257b408a82dd065a344c5ca859300f103c613a80cb03020174033812d048e072c18e88ad24fd019e13a80cb03021c2c02e800103160a7c5cb81bd0ea64f442f686650396086455893270d122f1c1a48c6314b6019a070c47702610336213983f0df61d3a065c0010aea017405782750ae6571c818874f0ede1bfc1b0939f00090176052800101962cacab08575164e200c5968b2907fe2c944bf95c70ae606745908b2300ba2cf2065c275034902e61e8831e815f15b40d381250dfa1bfc67740a5814a02bc2e6838f00022e6c00096d32ac215d45ca95c71006236c5cb83ff0cb62e4c7f7897f273d02be1a382750ae60b5a052c2750601018610e8060814700045c780a3071e2cec6278393189a55842ba8c4908ae311c1ff88031895028e1c98c4d2c3e08641c78b3b189e0e4c62686ff0df649fc4df80a3188e1fd456887530aea25fc40198571852312c0708c1881470e4c62687311892313c1ff80a19cde312a04cc6230cd9020e79991fa8103069451a407f8e1e468203ec3c90381019e1858137014100ee5a989a301122aba016c43121d1007e11c81f28017002c000801f122224241c9803711ed007e005800107222442005c943001600b401d80a5003e24041e4893f00fe01f4aa4834d127224d435389270b164ae40cd892302120d42016c93f00fe1f6443895c70ae6248c4959125124d002e0058911003e240403f8083128600b43ec887110565b5448b9077123e07dc493402d805a24ac2b9893e805b250c49f800b1222029400f8901079201fc03e85910336042483f891705aa249a005c0a5003e24041e4893f00fe01f4b35892b0b2200b40cc819b03c204240fd8923001600ec83f8943122e003c033400b927e029400f8901079201fc03e966b12561644016819b021206640f081fb001615b40b4816f12861704ab994510f363a9a016c9430fb221c449f966b125601fc041802c80cf49dc49c403b801601fc03e88ef1212416c48f401f9286020449580a5127e002c03f808300fa007c26785ed124e24e42c5803b03ee21ec43c87df11d6416c48480a300ce608c3198911126a4dec48b403b899e24e4493893f0f1601fc48f80af0aca4ae46f086a71269007e49380a50102007c01d807f010601f449880af0d1607dc20a80b910ed00ee2c5893f0f161c4c03f808300fa160443b8859007631fc2cc893124b6247a01dc07f0106160443d883307a20f34a4b8908803f1a5c49f807f0106246c01d83cd003e0264491883110f21602057c93f0f16247c3a689228103002c477800b015e0ef41e183c7122e250c4938909066a5d8411583d9211e020448840af9286032c9f180af0b2224fc005807f010601f448489270e2248a443b887b10f221643ef883311aa416c0cd8947123e042448b856d0576033448d92110d1624e413c8930819b483cbf9802501e206a2065c591127e01fc041807d07a2250c493922910f61f7c0cd8109211e41fc48882d5122d02e642c8a5c815f1dbc1e883cd003e24fc005807f00fa23bc48489171246251c41888330fba23b482d9139123e27bc48840a5801623ba04cc93f122e246c495894700ce2422046c5472bb5002e49f85730015020603f808324524464b9f400b924e24ac0058901011a42042c2807f010601f404089091206026448f81f710ea21dc43081ad129224c4ae3892321d2151c0db40998b0a1d541e7807f01061684935893912860b4443c9228811b0004005807f0106240448b8943125624441e088c1106221e4016d229124d002e0658099011a110403e8083005a002c76790c3216d002e041808d00fa026400580cd1dc1002e065802d0132023422090b10172020c03e90cb1d9e03cc005855d0a75002e289808300fa11048588e950016571435d400b814a02bc041807d0c46190c0058eb281e7026403e8083011a00b422090b11d2a02e476f89230a3615d476e40cd8172525476f40cb805a026404680b90d2e01f404180811d7a11040618189020a4aac8588e951dbe1c4c8658ecf019612dc3398ed70e0e147c399892281971104858808300fa3b7c7708679019a157481d408d817200b404c871300fa03cc06184b3095e0fac0a4808d21624aac9d284750cee1c1c0b987350e6206ec49a8ffb03a6) (ReplayFast.packedGroup 6 0x421c33c4003800615c426784d100f61dcc3b4832321e207c4b5998608007000c85390f12bf1000e00080bb00061c5437c87750e2600540e88f2f21a60ed405687150e261c64704825d007a367a00ac07b000600540b081318e2a1be43ba87130e2e1c640b9823704ba08fc1888547007a1d4c3138d9f15e60ed40be8e3102e20becb028b451732180409841738e261c6416c41618e261c6404082d8815b1e5c01e80ac81031c4c38c82370b620c4200ac0bb00f6472c0b2810907b21c5c3898719046e08fc16c90f50621000e001801500061bd437b95b92b6643e425c914c802b1bdc95a400382e605d4389871900020584632801506121bd437987710dee020418880590d4e38d435d9295000612dc124825327261f14a1a408180420004389871918d2020454f8685041a1a9c86641758e261c640b08c65002a194c02c41618e261c640a3816102e71c54389871904b9058600a865502c2475c71a4161802a1c4c38c80bf0d4e0c4200ac6f30ed21c6400a816103d6429c25588d32725058600a80dd0de61bdc0e390a711a612ac3e24015802a44ac03d80dc8277069410d40dd8abe414c511971481230244611859f084a037447a8ada81bb024461191b11882453c4e492d718be1c34636868d05ea3132048d14f012254944e492d718be1c34636803714aa1d5c06e8adb043e09a403e825b18d23194157969081bb4b5c62f809118ae0e7c8a780dd0d1654943868c6d07a2035c6208bf305be2e62048d14f0ac613141a98029066e024409d8ada81234b5c62f8c23139231b401b8a5504d202420aec5ad2171056e91b915081bf24a406f415786822a120a4c03d0479050e5608b350f6a2ce209bc59d06b504c6a098c4112b6136c9fe86f0825b17a419486f10bfe1f9c4328355251504863aa95e282334a4c4cc41158362444c0da410d806e2a7c10f8d4a820b088414640f38a322fc2053c0a7187a02de05b849c81e30654b6c40df8fb6068a065cb2b04ae28a205cc5ed2f822c1205bc6d313810236000808c814b0f3c1b5408d971602346188021148e00dc59b823f186a5584ae385730aea30bc613819d18561d3c37d80a5185a5e8c1a782b6814b15cc61595c7184e00dc8c4808d18620334c108c1513c62b1408c408d9cde30cc1968e6f0119005eb9790d10be2186400b861a81471cdc98584532caa5ed2046c037047d002e00587be80af002c05b4047868e08da010c02100ae011c13a800100bb42acc12826a804309d4000804700ae1c6401087050dfe4d2a010c2750002011c135805704ea000402397d3059e4f740108393040a0d8c02e8d9f008e09d40008073aac209c202ec047040a023402b83d1000209d4167807300ba00841c982712ac226b441a408d80ae0f441e9876f0002011c13a82cf00e65f4c010839302c21e6c0a980a305920dbc97f808c814740c456d408d80e609d400080472fa63efc1448f8a80e7015c023805d04ea00049e5826b003600a405c8e7a80cb60bc6324057804202945a3805d16860e4c5a2804704ea0004ab08b4107fe1b5459f404780ba008413a8057050a09f41b68065008e0c7c7e6404780ba015c142802100ca01cc1b8827d04ea00040518e5d1e4e054c023920524b20fa2023c057050a09f4010837101463c9c02e806500e6397402382570726000441f95c7011a3192051c05d00ca09d418f407384ea3e0c85086b280cb017413a80651f064ebc35940658042015c1b8836d04ae029413a806503462d04ae38573206e2d1c59c8b3d0ada603c59b40658042015c1b8827d050a09d400083d100ca032c4088e5d02a63c9a032c02100ae0db413e828500ba09d40cb93af1f99015e02b80651cba017413a800100d60fb402b80651c8e397413a805d063e0b4c170802107260294000819700e62d141218d9e80e7015c0328021053608b413a8e5d00ba4504035831f1c8e0294ae3857301be2ce42e48b3d168e16c47dd4057814a09d403980570346571c2b98b4716722cf42d885c11f75015e03980210002015c05189db0459028e02b80731caa00841c9800102a64a7c92c95c707d2367c7d6405780e63954010839300023d4c051815702a63dbc92c8eef07d206347d68d9f00ae056c0ba40a380e63954010839304ea00041168f1707d20f2c19a9259209e4174b8195cf024204440b0800500563dbcb7785e11f76146c2e78c410ae630e2046c55f2b66114c8b5909a80e70234051802107260a5c148805d014a09d45a28c690cc2196c636825918ca1d4c96b80731252515c2fb8c3315b6308c93f810c8147017405280f10522017401082750002028c8278f8307d20c7c43e83d102a60d9a051c2970ae6571c02e802104ea00042ba95610e9e40c437f876f06c2054c0ae8005014601ac8a080cb0b92063c78a40a380ba00847878f6906de3e740ef91851f4102360108e471cba02340cb836f1c7a028c02e80a504ea0c7c03580df01e32d0c32d840c81bf0b84000822f0482571cbf59006814702340cb82751cba391c02e802107260294000831f168a484c6cf408d9cba017413a800103650176267805d00420e4c7378c5f0e1a023463687290ea61c6413a800118ae037c61980a307a60474af0927f2bda204410c83270672367c0788c6504de095c2f486571dda03cc620855f1f5213ec27a861081e7)))) (q (q (ReplayFast.packedGroup 6 0x4cba067c0031225031600190928187000c3e840bd8006433a058c0032495011e00193488083000c3be402d80422932011c0230ad2585c99c40238d2a008c10981250ad613140a491e50345008e1098125168a15ac263802323ca0c02011c59f084a15ac284802d04260494b0680230e221314a92812306d211bc41784d9001e46c405482d917ee16a4023402d884a26e41098125098a00048d880f502922d14b3b8023098a084c0928425137203d40a48bdf001e008cb0684c5042604944dc842501ea052412e952527f2167c2b5850909b2250408987550656068c263804100b206fc3f38c648047583426286952362003c3aa84250b3e008ca928797005a15ac10981231372142477184d906d211bc2bc88790162049410b948511a902c626380a88047109401e90e9004502b6aee939108de217491c90031e05028639f820f006e0d2204ac693115e09ca040c693056900c60108ec8801f0254ae38095001e25fc6278c37011a00c40ce8c450a8e08ec04a8e6f1896313c35286a71892515c4c89432801f313c04a800f188e02042b78c492502133c2d39103189502060408001188e2cec04a80a1012a15d461b8c4f188a1c9c5c7870d0ea6003c81b80c718920234808819d0259026608f913480cb17b408240338d4a1a9c032400f801e00c6040857305f5003e04a8e6f189631140188bd5137e020417d8c4f001e02b2018cc450066026462780cf06521c444df859100621d4c0588c4b0bda1a4c00f90e927a22b4420782191bba097c8348c1906ae10c4085808c8163311c4df80950b22312c38880310d0a571c61b82ad2ac23122056d5c7186d02660408b3a812b020417d408b82160d5c10c807b2b7a0c0ca1e4081806e00ce0108a4a806300849ae8037149500be01282bd0682527c0ab40238e7e097401b81bc802b000c2ce87d103ea156c04a84bd014a25b427591670d75002620a86e08007000c3898719051d000e000800909a600bc25580030de61bdc00a855f0a7e077406240158012133c01784ab0b4e465c0b181308007000c018802f096a002437986f90e261c5c6b884cf09a6117c01991e11ad635646b180231abe0e3400a837505561fa2011c02f096a002400187690ee2134c36c91e100661bcc37c905300460e1c8064031805e12d400486bd00061da43b884d308b21b648f080811c0637e40688031226e1ea4409902b2016372a018c2990061020604c8008806700bc29981dd09860022018c27504fe0a2c6f98a891bc500be01780010012000c3b487130ee21c6426984cf09820b6436c91a720a603740408130805f1bcc37b802f011614f2017c009005e00c471484c708ca00ca018c02f001200c470f845901323852018c7190e2602c2017c0090e261c640178031015a36cc058c1ff046d02b622c8db10133131c0564031805e00246da84c708ca02b46d8402f805e002400187690ee2072404c851b0a3e00040188dfd1c361fec6f782310db100c6263845f08ca02b4707402f8de61bdc6b780311ab200bc6b5853d0a3602663898719046d00be00484c708ca00ba045c45f272500c66b787730ed21c4c38c808b1ad6026428980311aae05446ad85e50b9e0b6204cc08b000235bc3b987690132355c8d4986102c10266004808b09820424072816e811700043b987150eea1c4c38b871902aa05646ab825d0abe4a7c0d7805f12b5020e05f967280ab008452940538ca60152004c00900061c4c38c9323034500ce0568e14805f02b46b2401580060a1c1408d608013005400481c7043200cc0458e0f0e3200846b280031bf2034489b87a110861c5438987170c464c2cbee8e1708da38442a28571033a123416c805904ba08fc11b8d8d2b5e1b0c0178a6b079205da019c021002a00246b280031bf2034489b87a91146071c000845f09f20aac709820525661d1470c86c1013202f2004c1c70002000c38a871900a611640418d67001200a40138033058202c413982aa816311646b380031bf603440108465226e53d43d387a9095a1f94409811903163f6c0588dcc8107014c0618459038e1c6401080030e2a1bcc38b80831ac235a409e862308ca5f74a7a96551ad6212442584ad2f6a1f9440982c102e645fc08c818b1fb6356c06980b1a24e02c40f341738e261c6438b823f098a10a416c8547046d04f60e3808b8002000c9cd82aa8107071c00080031a5a071c38a84650e32002401982c107e2009c02980c308b200843b8862329ea12b408c818b0116020c16d91b282331c5c38c8a5f05fa0462041c0031b0a363c6ca80d109364162004c0530e32000400187150eea1c4c38b87710872119423e84910992131425d82ab040a5ed416082ef008229ac0048ffb0106452c09e8d91085236246bb874506de1ab2061c7150e2e122a00ac1c7081e1c543898719002a02b412e84c505b200f438987190e2e08fc38a825d00b2000c15580c31c6a194c632930b29ea08dc22f85471c5d030e38987190e2e08fc02c8001000602f498594f5046e117c2a38dfd0d8238aa05ec6f50ee23fec33d401580060aac10280150d4a103c38987170e320004139846d0ae24c2c2a2819d05b208dc11d8310815b1c5438987170e32097411f8415041d005600182ab040a000495940038006071a004cd7114d63652001c003018602f437a87710012) (q (ReplayFast.packedGroup 6 0x540194091802a0242065c0150195043600a810c8077005401d4195802a59da07dc01501f5060600a8180831f005463240e3802a038a0c6c01504a9062e00a8c328313005410b4185802a242a0bfc0150c9905ee00a865082f3005415f4177802a34e2036c01500d905d600a85ae82e700546cf416b802a256a0b1c0152cc9058600a969482b30054ad24155802a53da0a8c0152899052e00a954682930054a2e4147802a24ea0a2c0150735050e00a8d0a827b00545db4137802a2f7a098c01518ad04b600a8c68825700545d34123802a2ba208dc01516a5046600a8c22822b00546564113802a326a088c01512f9043e00a8b4481fb00545cc40f1802a2a2a076c015153d03ae00a8b1881c3005456d40db802a2c72068c0151a75030e00a8c6c817f00546a940b1802a32c2056c0151a1d02a600a8d3e814300545c14099802a2aea049c0151791022e00a89c8810b00545084071802a298a033c015155d018e00a8a1c80bf00545144043802a2952020c015146900f643890032ae222da01cc7112602103c04540158002005439f870b018e1a4c2f693d10432010c01c834521d20284207829f0ea600f412f9418807b00e401e80988073010c01e8001002a1cfc06393d104320084385803705ce45c418e87530072133c5298447053a165402092591d92017c344814b0d4a1a9c7da82af04b60284a2b8a5080bf00f40108a1280831cfc00a80c727a208cc1238693025500e600a873f018e4f44119824700861a4c01c8951022204941ae80e10bea1e3c2d28040807300f400a873f018e4f442f69259007236b40784039a4b21cfc00a80c727a208cc01e85ed0d2600e4a2b8a0e8073000439f8015018e4f441238233007a010c01b831d24b20084764805f004e401c3bd8e81033a0b9c3a9917104321c2c050803902961a947da82af04b6284a02fc233048e17b434985f51e6a4ccc5074043802a1cfc06393d10d26010c12391c480871cfc00a80c72af60a7c14e8693034643a424c840f021e353c16c854d015a003a01ec0150e7e031c0e58fbd0345005600a8001007a017c2b883d50086241c08e80708087000402f803d053e1cfc26781f50ae2068c05f804300f6277c32f87ed02da042414e84c5014210542c987b526e608dc458814509a255ac49b814680a3167c2bb401581261a34031816b00ce005439f8085017e13140fa80ff0346197c050829d13be0a7c0288593021203b2049c09301332a9400094e8812705ac042c347007a014604280150e7e1c2c010829f0ea607d407f84cf053a014432f84c50142040c20a85931122185430687c104321bac43095e103f227ec0d140858e7e1a1401084cf00a101360b8817f075e024c0fb403f8d16083a00ac00100be00f400a85fd006e06e200ac099077a1cfc0d094df2afa1c7401e859d010a00040d1804d0e8e151403d81f501b600540b68109028a003c262803f09a224da026c03d118a131442f888d0bfa537c01e859d077a021404c8ac50152013459a81430e6e114c075855726aa04240f781691e122faa054c00107224cea04cc099007a02a42b1835281530cdc000927f00bd0266a6f80ff007902161de865f0186393a038c3d3226901460288a52809b0a4c966403f8e7e028411f814709ba00fa001c3470602000c55a823e800715c4026807103ea000c8aa817d0999000e0638347041e10542c9804d00e20c442ce80d100b2010c1ea81f504f6051c001817d077606c45cf8109010a4c64228400380e201341808347018e083c20a859d01a20164000831104f6051c114807b03ea05bc9e3811b0ffe3f9422a94690bba000a038c0c7068e013402183d5013201c411f40998ace0262021c685008501c60008b990002367c1a38311198251fc02680c70e1a2f7c26780590e521a5c04f91c7117e070c019404d868e07d42ce8071077a1dbc1e7804d047e0d1c188800117321ca40638adb0d1a367c38685710bca169c841809f8b0e003a03ac6df0dc101c604f8075018e15c41a383012a7e01c203ac683016202a2038c00101fa0052021c4cf00b100562ce81f5069647e40d7816902de05f494f807500e2010c1b9880913d20af494d903f002903f6007811f047e042418887530e1a13742c387c110c207e4262820e813f0d1c00080c70e1a0954180809f0f1a0c446608d9f00b202a42b88099047e44d408480fd001e161c45287c111ca2184a0883052552051a07ec0010ae20c0406dc1f50b3a277c03d811b02da134494f84c52cb5027e04f8001060207d42ce85710bca16fc07e409f8ae2167402081f50b3a045489a80db092a046c04f403589be441c95c88e502e221cc01a8134819b0cd4bb081c52475031e12c803704b9025602d857300b630e404a819d0b22031c4de409580b604640008b8d0042292402d809518861ca40898c3f187200dc59c87110ca61a9c61d961f0aea1bec06698210f562b3c1e295730545025661c8113187e00845248037167200045c6800f0b0a048c61e80951876021c621409580022e3461c800f024630f43968585022630fc0108a49006e2ce43888c430b8255cc7de8095159e3eec1e2868906da420a091d56100b50466ab08c3c822739bc02dc05b046d000e0018136820b000c10a40f580064ee2072c00322d10376001963681a7000ca1240d18006) (ReplayFast.packedGroup 6 0xccaf681590012003c3aa80030036052c01a80c70d1a062c015804d008e1b8411181150275011e346870d008e0c42026c18b0036031c20a8118808f1d5446a8879025500260148009024e4962004c03302b2002400187770052006c0a58035018e1a3438683cf001e02a403a823707b2137c0908171101a0ed40f0833b0622043cab481590ea608dc2d8907c8013003caf68035018e000c00d814b00661a443aa815920f2545447281a3008e17ccadc91b90d4a0c4410780090f0216b416c4029809a17ccaf681a300b200a407282652b6500a60198003005202941ec95ed0036052c01a80c70d1a1c34007807582b208dca47831080530f3c02c8033000601d4af68159009a006c0a58035018e1a343868029004e037403b800f1e0e1d54054810511aa21e411b984302e2574203bc059009a0374af68033000601d40d181590036052c01a80c70d1a1c341e7963d0a1e01dc1da8171001e02a40b1812080ef522cb408cdf1e664cd202cc00f0e0a57b4019800300ea1ddc0ac801b029600d4063868d0e1a0f3c3aa87c111aa218443c831100ee0164375907902b21a3438680a9024255dc0b8907a80ef083c16c823f1fd613744ee81f880131b7c3aa8159018e1a34394823f01f6002203ac0332bda0564001804d0be6006c0a58035018e1a34386800f0eaa235443c80770dfe3cf410780b303461e3c05a818b022a030c0158415044601d413340b38be6439435a84030c8d01de01a80c70d1a00ccaf681590e1a000c00d814b001e1d5446a8879004a013407a80a900ee02d43c790e508de553c04a40778066000c00d800f004a013407a8077032a00d4063868d029657b40ac870d0eaa235443c85f30316030c133802a80ef00cc01a80c70006006c0a5804d2bda003c01280f50152068c0ac87552a2a23949f3807707b21a943c380c2809b006c0198035018e063c02680b3006e09340128691018604b42ec80428167013410c80c7031e17a4001801b029600cc01a868d0e1a0f3c0ac825102ae05c40078755004a235409f86e10eee1a4443c80d1081e05ec89293e1028501360c780030036052c0198035018e1a3438683cf209e05640268691001e1d5446a8879004a03540c584dd01861c9498f802b1fd60c9c0ad402b800604c2012c025005217ec01540598eaa0c9c86b810e809b413c02c818f0006006c0a580c7006a014c08788e3033d011e0d381590226063a00dc0330006008c023801b019e063c026817d049a02ca067c01b0006003c06980a90046062c26e819d019e1e3c0198035018e1a3438685f304c25a4487286b50e5e0af423784770686064c09e401b8006003c06980a90046062c26e819d019e1e3c0198035018e1a34386801b04c2439426a846f027b05645fb401b803a006c0d240d382ba25b4069801b027a06960c7817d127a49620bec0030046011c0ce800f0eaa031c01a803302b20704021413d8006033c41d878e81a705744b6813d1e7a17cc069872e82bb000c06786cf0f1d04f60c7804d0006008c0238033049a3cf40c981a2809b000c011818b008e003c067878f006a031c1e7801b0052055c052804d10ea223c9ed8042808f1a540234003abda000a09ac6a7031d00ae01582bd06f104ae2f386df04cd02ce19a91da808f00dc16c80330166045401b9413033a08fc0708033008e1e3c0ac8311079e00cc03280c7001e1d547f9868d2a2a220c3e084dd02ae06940ae87010bce17e4404854721463f9419f813c816700dc0b882d9047e00cc023878f00ca031c01b8159001e038401b868d0166046e2d68310822b00dc087411381c204b40878223027d00d60708033806a045490a8033086a044a01ac03303ea0f3c019859d036200cc21a803502270cd40014035886a00cc82b82db23b6000e001810e8067003c1e7811b00660aec1db803f025900ce35e812b0226030c08d83cf0d2e0aec09a923b076e00cc381833506763704087847b27da55a4201939d006a4df404a411b823604c2095c78f019d046e00080c30b5a05c408a8e87233a11bc352922910f223ac3c0872901f90456000817d07d902b605480ad032a082a028c123022a014408d83c500020bfc194812a82ab294c35380ec816302c4042808901b502a60aa80a90b5202b2089c5850b12044a0d2c753117e21c413394290e4a11bc872818e83270f4c82f41858e220802002c0370009037e73780de8033013c00c400d80020032066c54701990516010814482c300dc529413f8e1a04fa079c3cb048503362c682c6817302e40c24071806e01c205cc023011a1654045409b807e5d8201ec3cb066a1d4c26f80cd007a05fc45f406f813602e40378f3e817318a40d5409b81e63cfc28d8fe880df064c28d862b1fcd014608d8223024500fe000803f0046522c028806f013611ea04ed4c51789026eb40801d07fa55dc04e4051807e522c15d8023079a27cc2dc82430a1e0c5c381919901be07f2017c3cd005e025c247802b00a203dc04d403f85760f3434e81a5007e0894175403f834a131c15d84cf07b202e4063803f02c1069e3a9831082c3030cb48818f018e17a410c87250232023420a86131116400c0b09044834b0aec00083cd0485065e010819683430084038419b804203b20ccd151001d00562da948f2bca610a001c0150005065e00a886e8067))) (q (ReplayFast.packedGroup 6 0x11bc20a848280671ca43ab88bf238e20ac3529809055e44fa015c4cf030200540cb9413018600ac0718137026209b4007402b81861d4c0cb808d0066005400c81590056025426d84cf033a3bfc0984033811a00cc2638118802b00e401d8021007e04b406f80c70d16005201fc02101c21a3c00a403b8072131c02a8037021e000401c84c71b9100e634480e10d0a031c3438039021e00dc40381a080731a140638fbd060100ce207841521d2031a017c1d5039a05b200dc40f0199006600c803f003600cc1e6809b05760a9c743919d242a0edc35b87050dfe0d0c01c803b005e02ec0e681d50082262c05e816480831a74794847b062e16da017d19d005e422a01dc6b705760f3417689830b720c6487d40398036031c00c8463031e17a401f82a7048a48548ce86a50066026c0a4810f1d0e1c341e680391306012201cc109064e11bc05c821901f20d5c003852d001e205405680a925210066000803b00725a0401982bb0d2e0f3400c93991e52012c4c58f3d05c9006601d8039291600cc00d8019057603cc06c90f301560fb41a1898303b6368c8f98164807700e4019801b00320aec2dc89f301560fb46b981db276203e40b2403980660aec1e68e87233a1f241db84b3068600ec35d80410b7227cc9e5803880770aec3e483410686467474384b3005e43ec04b8a38805f0aec3e48343079a01041db401985761a5c1e682e50e060d0c33f803b076e006401780418176060a00cc2bb0e06243c6e08341066a1c142dc89f327961aec00c8039864a26ac01c401981760c5400c824e80731c0c15d8697007219fa01dc2bb05ca1c0c4878dc10d2e19fcb4086bb027200bc2dc89f3279601ac4d580398a824f4a017c09d08ee00ba00dc01b247a043a00dc347003500ae004802a806b1bb4370402b800203f400b8347000e05ac00b8329005600041a381890172068c07083110ea600d4107818520d20d5c10c8223018e5c34ada82a0806b131c015c12d00020384003801701160d1c0c480fd06521a243888347017208fc0d1831102161d4c51d906906ae086411180c70072601c1074025818e43a49e8840f0432207200bc197021d001e0038227002e379c2728551260a077400384cf0982171a00bc107002e154499480d702fe005c012821908f100962a880172652009408380c7031e17a401180d702ea13944d380b90dc21d4c0cd4017802e0096083818f006e41e41888001020e001c01180d702ea031c3868245006e016c08780b90aa21d4c0158173004a169c15186a50d2200d43bd91ff0982429c0ee96ef0e064b9c49040258002041c06b803700b602e4011810f005605cc1ec87530aa2139401a87770ef6396403d8025199e2b24bc89026806b041c06b805b018e1c3401181750f82223c9f0840f01de0382015c107018e1c3401180d702ea00040038245099e0664ab4400781ae008c0838179006a0424003854f1752103c063803b031e00ac01b805b008e013407480b88077001c0838e050346001c86d84530e6e1664b2a9250800f1544003873708a600ec2158282807700d42a884e5000e049498281531bce035c011802b014612ac502402b806a049400bc1070345001e01a810701ae008c0bc85510002063c00b8007018e2a5c2f4803b265202e4c138041005605dc02886a700a6018c09182f70131014e2ec83c90221014605c80ed01b601f404240418ea602c46cb402b848a031c2f4870d117e107c44b802b01f6003c02081550d4e07040754041ac1e0a8c2d680f08077041c063870d0276092c02d860f1bca41e444880b91171001e00b8107031e00d4084855101ae008c00084e525ae10ac003985100d2609c0c48777001e1d5401d871100a6010410c93b7046a206a020c35700420ca4020403b831205e40eb805f00ce032c01d865b061649a40408d80802f00d42a8805130a21ddc101801680a71d5408380d7004605e440c4051806e041c06b805b290a031c0c780350212008c0bc85510002139402c8047081e01a43e0906900a2020c0eb94c7012501460bc818f018e016c023948511721e7402980511c961a9c06d81010141016e0c680030311016608380c7031e00d408480d7004605e4023804d20f202e2023c7530dd2036c05f808f014100d608380d7004605e42a884e521d6493cb3180c7081e02e40078755006a00dc0c48047031e01362f486e114fe020a023c55109ca4c0c98290291bcd00d62a8800f0eaa041c27296630172493c20790eb01ae008c0bc817f006a031c0c78a97094900d62a8924f085a00042728453260a47f40a080c48057043406d402981c600cc0ac400980061a4c004401f91724f4442c8219217625e412d401b803e068a00ac071041d002601480030bda006c000800f0012062c2c3870f0eaa00d4061812d01fa1a2439488bf10e2099c098859d002a010c0fa834b0931005600787550012062c3878587006a006c0968689117e21c400080fd0186000c1c78079021e063c19a94dd23b6005411980f500b500a601995ed02b1006e01980650005002605a800300660c6c3c780e9016a000c18d814d0f1d000e01a8033079e031c001801b029600a400795ed02b2002401582d90d1a04a438687550f82223cb10811b025216843aa88d5110e04840b8880d15020784b0389e68057031c111810e8013) (q (ReplayFast.packedGroup 6 0x5401280070002000c008800b000a008404a8a13003e0b5c9678a530d1216c48818017001200740ce8a2124d900060008025000a002c003801f0042004452986a7001a005c00a82d7003216140074019803e194c0108018801b0014001800b012a004400486a1001a005404686fb05ae006c30c401f8042294200ec0050006002c04a8009002a02342a382d68033287c0108a2d010e294200bc021149d0046018800b803a13c400c876f0eda007c00b800b00220094002807b278e05bc01792930832008c24881b114bd008e0128017083202ec00e84f1003e002c0088007000a01ec0b7802f231e34b41bf91550645007600686fd00321db400f801700160044012808d0046142420c90328023007c00a802500f60044859802305c64e22008c01f004a001c00a8003002201ec00280292fa21164254918f2712009c00e961b025e2962014c003002a170400f8025000e00ac016807b08da00cc20c917f23ae053c52c802920ea4c32019c025000e00643b5800d00f611b42e286fb022d00b600f80190ede003437f80110156001c1d98ffb00f650d2008c0252bf2007c001802b000a4c8c00881cf000a00ac1898251040a4262015c01f001a006401280070df61dac30c98212bf20322014c3e9014e5fdc0f4806f1f65000eaaf8002804b200c001401fac2a000a00ac7510005004e2ba8002801b1d3c001400bab8e000a002c0010006571c002800300160fa492c8109002e008400f80370ad200b4203808c800b000c005801707d2496400280af006e008404680950a8e2932005c0031cde004c006800b0042007c01b8025002a11648eb80b714a10096001857502a61d3c81886ff1435005600185751cde004c818846d231e1dac1784013aac2000a006c003006e01ca005c003006e002c006800b0a8a000c01b8271004a1cc4009400d8aea0032005c003003e002c01a80030052078401b8021015e007c00b80148053000c00f800b005600a41b086ff006600d62ba8f2a8067503400140318042295a015c0030066002c00f8f01006e00840578017023a057c1718005207200c4796802b087629f2015c0030b6239bcab081610d7600ac61e4033806e008400b8a4c80571a9c78c4029802e008400f800b1e020f4c17190390051002e0058003006e0084057801f002e0d1c0f0802b006600562a281690212005452640338066000a00ac015011a43d404a402b804228c45198a37028a28bc410821121e9002e0018017006e0084057819d003e002c0158003001600ce2ba928e8017000c0058037004202bc00f80170062061c0018037002e0084057803106e2007c17190391e2a146c53e8e6f2ac2058435d8c3d0d4e3eba018ca311466151c517400b800649fc37f940d0006005c01b8021015e067400f800b005700ac519400b802e007c0108371001e17040058faa805728c49448a3680533cb4005800e804b00dc02e401f800200dc01880030aea000c8279259009e0f649ee8207279a03dc00f8f352046562c818401f87b2280c9ee4019a062000a00bc5730005005601b8a56801700dc005837d14e5002e01b85a90b6a2a32004c97f0005001e81b8003800e000c00a92d72542068a003c197002a001c0118118800f005c07081590032022c003858f0015001e0ac80e10032022c061868f021e1c4400a8007012a002409b80010066002a00cc12d01861d4c347810f0e2200540018597026606b403080430032149c09840198ea61a3c2cb801f0005005e00182270029002e001801501820b62001c0030032002c063801702321a2c01c800e801700540018019005600540038095018604c400b81190b1e000c00c8137018e1a2c386809101c600a2001c0c7002e046434580c3002a001c04a870d0016000c09b806d004a04c42c7802997e60602012c0350017038406380170232030c045800b004a00dc0218269099e04b2012c0c70186005c08c800b01c205fc08780c70446005404580b9002e046434580c30ea61c3412d82af0052031c00b81190d16030c3a9870d017222fc4388015000e0254382800f2b3216d401c94d93085002e0458131002a001c04a870d02fe1a2c3a980b905e61c9c2d89083060e235442d80e10112051c242907d093e078c0f280571072002c0878091001e04dc01e83e0801704c43458015000e02542d8870d0ea641f40f1814703ca0bcc3939083060e022446a885b090a127c02b88390016214c98084110b76137c17a802506520f8201cc0c70e1a005400380950116030c17a8136806b03fc00a403397e603f2015c5a1023e039c0fa8567077623cc0ea816680531c343e090690ace5d1493c8109081e00d41ab402584461a343a9870d11721f0402282a30242406c0d6906908de1a942f383570d0206445e5401780460056015812d005202e400a801702a20234045834702d600cc0708711000203f419488e31bba41a41ab8223004900ce4718017000203f41948347034600a40b5808d02a21c4405c80150ece22fc46a87c1103e21941ab80330a02103c7de80c7117a18140c7909726160252019c08d09ba003a014c0010012005c1a3823f002a00ac00b8347005204dc0b98711025a03f406187290072046404f8729006604d48e340398eae1c442c9807f0206471c41988590d4a1a9c8c9818f055e17cc7da8681018e) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39679 : (runProg 6 (evenMask 217) (s39679,get4 s39679 0) p39679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h87 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39679 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z5042,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5570,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2563,(R Z6527 u116 116),Z2563,Z2563⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3758,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z977,(R Z5169 u109 109),Z977,Z977⟩,⟨Z1934,Z5720,Z1934,Z1934⟩,⟨(R (R u117 Z2771 117) u125 125),Z6895,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4203 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R Z5286 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,Z5805,Z2161,Z2161⟩,⟨(R u121 Z2961 121),Z7193,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z646 u69 69),Z4921,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1387,(R Z5416 u127 127),Z1387,Z1387⟩,⟨Z2321,Z6049,Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R Z7484 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,Z5078,Z879,Z879⟩,⟨Z1744,(R (R Z5605 u32 32) u96 96),Z1744,Z1744⟩,⟨(R Z2612 u116 116),(R Z6646 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3795,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1002,Z5193,Z1002,Z1002⟩,⟨(R u7 Z1995 7),Z5740,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),Z6923,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4434 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1231 u87 87),Z5317,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2210,(R Z5829 u109 109),Z2210,Z2210⟩,⟨(R u57 Z3021 57),Z7242,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z680,Z4946,Z680,Z680⟩,⟨Z1459,Z5458,Z1459,Z1459⟩,⟨(R u126 Z2393 126),Z6134,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3351,Z7585,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z5113,Z907,Z907⟩,⟨(R Z1788 u36 36),(R (R Z5623 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2657,Z6775,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z3854,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z5229,Z1076,Z1076⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5761 u109 109),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2885,Z6979,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1279 121),(R (R Z5347 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z5854,Z2240,Z2240⟩,⟨(R u28 Z3080 28),Z7279,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4984 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1509 62),Z5497,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6277,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3405,(R Z7641 u116 116),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3710,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z5145,Z943,Z943⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2679,Z6852,Z2679,Z2679⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3880,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1113,Z5261,Z1113,Z1113⟩,⟨(R u57 Z2097 57),Z5781,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2940 57),Z7026,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4647 u109 109) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1337 u92 92),Z5380,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u76 Z2278 76),Z5986,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3191 62),Z7380,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z758,Z5019,Z758,Z758⟩,⟨(R Z1574 u32 32),(R (R (R Z5520 u32 32) u96 96) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u104 Z2495 104),Z6390,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3470,(R Z7792 u116 116),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z5049,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5578,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6590,Z2576,Z2576⟩⟩,⟨⟨Z267,Z3763,Z267,Z267⟩,⟨(R u28 Z981 28),Z5173,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1950 u40 40),(R Z5725 u109 109),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z2787 62),Z6900,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z440,(R (R Z4263 u32 32) u96 96),Z440,Z440⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨Z2183,(R Z5810 u127 127),Z2183,Z2183⟩,⟨Z2965,Z7203,Z2965,Z2965⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z4931,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1391 u92 92),(R (R Z5432 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2356 62),Z6066,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3301 126),(R Z7499 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z891,Z5086,Z891,Z891⟩,⟨(R u100 Z1751 100),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2619,Z6690,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z305 7),Z3822,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5198,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5745,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2833,Z6931,Z2833,Z2833⟩⟩,⟨⟨Z484,(R (R Z4442 u32 32) u96 96),Z484,Z484⟩,⟨(R u57 Z1239 57),Z5324,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2215,(R (R Z5836 u109 109) u127 127),Z2215,Z2215⟩,⟨(R u57 Z3031 57),Z7258,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z696,(R Z4958 u109 109),Z696,Z696⟩,⟨Z1472,(R Z5465 u109 109),Z1472,Z1472⟩,⟨Z2402,Z6166,Z2402,Z2402⟩,⟨Z3357,Z7601,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z911,(R (R Z5118 u32 32) u96 96),Z911,Z911⟩,⟨(R u100 Z1792 100),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2661 u116 116),Z6802,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R Z5234 u127 127),Z1088,Z1088⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5766 u109 109),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6988,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z531,Z4547,Z531,Z531⟩,⟨(R u28 Z1289 28),Z5363,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2245,(R Z5861 u127 127),Z2245,Z2245⟩,⟨(R Z3118 u116 116),(R Z7288 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4989 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1520 62),Z5506,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2452 u127 127),Z6294,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3424,Z7701,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3716,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z958,Z5151,Z958,Z958⟩,⟨(R u100 Z1859 100),(R (R Z5650 u32 32) u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2689 u36 36),Z6878,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,⟨Z1123,Z5266,Z1123,Z1123⟩,⟨(R u121 Z2119 121),(R Z5788 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2944 57),Z7064,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4722,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1341,Z5388,Z1341,Z1341⟩,⟨(R u100 Z2282 100),Z6006,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3200 126),Z7412,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z780 u12 12),Z5023,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5540,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6418,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3488,Z7829,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z5056 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1718,(R Z5585 u127 127),Z1718,Z1718⟩,⟨Z2584,Z6606,Z2584,Z2584⟩⟩,⟨⟨Z271,Z3780,Z271,Z271⟩,⟨(R u28 Z985 28),Z5180,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u104 Z1963 104),(R Z5730 u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6908,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4319 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1205,Z5301,Z1205,Z1205⟩,⟨Z2188,(R Z5817 u109 109),Z2188,Z2188⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7220,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z657,(R Z4936 u127 127),Z657,Z657⟩,⟨(R u28 Z1398 28),(R (R Z5436 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2364 62),Z6086,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3317,Z7518,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z5093,Z897,Z897⟩,⟨Z1755,(R (R Z5614 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2634,(R Z6702 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z314 7),Z3827,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,(R (R Z5209 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z5752 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2850,(R Z6957 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z493,(R (R Z4447 u32 32) u96 96),Z493,Z493⟩,⟨(R u57 Z1254 57),(R Z5332 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨(R u121 Z3046 121),Z7264,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z702,Z4974,Z702,Z702⟩,⟨Z1490,Z5471,Z1490,Z1490⟩,⟨Z2407,Z6202,Z2407,Z2407⟩,⟨Z3375,Z7614,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,(R (R Z5122 u32 32) u96 96),Z915,Z915⟩,⟨(R u100 Z1797 100),(R (R Z5632 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2665,Z6809,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),Z3868,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1102,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1102,Z1102⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5771,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2913,Z7005,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z573 76),Z4566,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1300 28),Z5370,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2270 100),(R Z5868 u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7328,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z739 71),Z5005,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1544 126),(R (R Z5511 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6337,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3430,Z7729,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3733,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z968 u87 87),(R Z5156 u127 127),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1893,Z5710,Z1893,Z1893⟩,⟨(R u117 Z2757 117),Z6886,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4086,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1127,Z5274,Z1127,Z1127⟩,⟨Z2136,(R Z5794 u109 109),Z2136,Z2136⟩,⟨(R u57 Z2948 57),Z7119,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z599,Z4910,Z599,Z599⟩,⟨(R u28 Z1349 28),Z5398,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6022 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u126 Z3204 126),Z7430,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z791 76),(R Z5030 u109 109),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1659,Z5544,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6435,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3495,(R Z7851 u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5067,Z864,Z864⟩,⟨(R u100 Z1739 100),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2607 u116 116),Z6626,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z293,Z3786,Z293,Z293⟩,⟨Z989,Z5185,Z989,Z989⟩,⟨Z1977,Z5735,Z1977,Z1977⟩,⟨(R u126 Z2809 126),Z6914,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z476,(R (R Z4426 u32 32) u96 96),Z476,Z476⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨Z2194,(R (R Z5822 u109 109) u127 127),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7226,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z676,Z4941,Z676,Z676⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R Z5441 u32 32) u96 96),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u126 Z2386 126),Z6106,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3323,Z7563,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3610,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z903,(R (R Z5102 u32 32) u96 96),Z903,Z903⟩,⟨Z1763,(R (R Z5618 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2651,Z6718,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z3833,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1056 117),Z5219,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2023 71),Z5756,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2863 117),Z6973,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4459 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1271 121),(R (R Z5343 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,(R Z5846 u127 127),Z2236,Z2236⟩,⟨(R u121 Z3059 121),Z7274,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4980 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1498 u125 125),(R Z5481 u109 109),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2425,(R Z6226 u116 116),Z2425,Z2425⟩,⟨Z3385,Z7629,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z5138,Z938,Z938⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2671,Z6830,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z363 71),Z3876,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1106,(R (R Z5244 u32 32) u96 96),Z1106,Z1106⟩,⟨Z2083,Z5776,Z2083,Z2083⟩,⟨(R Z2926 u116 116),Z7019,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z579 76),Z4595,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1319,(R Z5374 u109 109),Z1319,Z1319⟩,⟨Z2274,Z5962,Z2274,Z2274⟩,⟨(R u62 Z3181 62),(R Z7351 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5011 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,(R (R Z5515 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u104 Z2485 104),Z6370,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3451,(R Z7780 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3739,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z973,Z5162,Z973,Z973⟩,⟨(R u117 Z1909 117),Z5715,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6890,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4150,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),Z5280,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2149,Z5799,Z2149,Z2149⟩,⟨(R u121 Z2953 121),Z7181,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,Z4916,Z625,Z625⟩,⟨Z1381,Z5405,Z1381,Z1381⟩,⟨Z2316,Z6038,Z2316,Z2316⟩,⟨(R u126 Z3208 126),(R Z7459 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z802 76),Z5036,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1675 1),Z5552,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6502,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5045,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5571 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2567,Z6570,Z2567,Z2567⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3759,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z978 28),(R Z5170 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1945 u40 40),Z5722,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2772,Z6897,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z430 65),Z4211,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z5290 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,(R Z5806 u127 127),Z2162,Z2162⟩,⟨(R u121 Z2962 121),Z7195,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4922,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1388 u92 92),(R Z5417 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2348,Z6057,Z2348,Z2348⟩,⟨(R Z3233 u64 64),Z7490,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z5082,Z882,Z882⟩,⟨Z1746,(R (R Z5606 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2613,Z6650,Z2613,Z2613⟩⟩,⟨⟨(R Z298 u69 69),Z3799,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1008,Z5194,Z1008,Z1008⟩,⟨(R u7 Z1996 7),Z5741,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),Z6926,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4435 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5318,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2212,(R Z5830 u109 109),Z2212,Z2212⟩,⟨(R u57 Z3022 57),Z7244,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z683,Z4950,Z683,Z683⟩,⟨Z1461,Z5459,Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6138,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3352,(R Z7586 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,(R Z5114 u127 127),Z908,Z908⟩,⟨(R Z1789 u36 36),(R (R (R Z5624 u32 32) u96 96) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2658,Z6776,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z3858,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,Z5230,Z1077,Z1077⟩,⟨(R u104 Z2064 104),(R Z5762 u109 109),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2891,(R Z6980 u116 116),Z2891,Z2891⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1280 121),(R (R Z5349 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z5855,Z2241,Z2241⟩,⟨(R u28 Z3081 28),Z7280,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4985 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1510 62),Z5500,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2449 u109 109),Z6278,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3413,Z7656,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3712,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z5146,Z945,Z945⟩,⟨(R u100 Z1853 100),(R (R Z5644 u32 32) u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2681,Z6853,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z368 71),Z3881,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5262,Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z5782 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2941 57),Z7031,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4666,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1338 u92 92),(R Z5381 u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u100 Z2279 100),Z5994,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 Z3192 62),Z7392,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z762,(R Z5020 u127 127),Z762,Z762⟩,⟨(R Z1578 u32 32),(R Z5534 u109 109),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u104 Z2500 104),(R Z6394 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3471,(R Z7794 u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z5050 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5579,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,(R Z6594 u116 116),Z2579,Z2579⟩⟩,⟨⟨Z268,Z3775,Z268,Z268⟩,⟨Z982,Z5176,Z982,Z982⟩,⟨(R u104 Z1951 104),(R Z5726 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 Z2789 62),Z6903,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z459,Z4278,Z459,Z459⟩,⟨Z1195,(R Z5297 u127 127),Z1195,Z1195⟩,⟨Z2185,Z5814,Z2185,Z2185⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7204,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z652,Z4932,Z652,Z652⟩,⟨(R Z1392 u92 92),(R (R Z5433 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2358 62),Z6067,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3302 126),Z7503,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3589,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z5088,Z892,Z892⟩,⟨(R u100 Z1752 100),(R (R Z5610 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2620,(R Z6694 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5201,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5746 u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2834,Z6942,Z2834,Z2834⟩⟩,⟨⟨Z485,(R (R Z4443 u32 32) u96 96),Z485,Z485⟩,⟨(R u57 Z1242 57),Z5325,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,(R (R Z5837 u109 109) u127 127),Z2222,Z2222⟩,⟨(R u57 Z3032 57),Z7261,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z699,Z4959,Z699,Z699⟩,⟨Z1479,Z5466,Z1479,Z1479⟩,⟨Z2403,Z6170,Z2403,Z2403⟩,⟨Z3359,Z7602,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z912,(R (R (R Z5119 u32 32) u96 96) u109 109),Z912,Z912⟩,⟨(R u100 Z1793 100),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2662 u116 116),(R Z6804 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3862,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1098,(R (R Z5236 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u104 Z2070 104),(R (R Z5767 u109 109) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z6990 u116 116),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z535,Z4554,Z535,Z535⟩,⟨(R u28 Z1290 28),(R Z5365 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2248,(R Z5862 u127 127),Z2248,Z2248⟩,⟨(R (R Z3119 u92 92) u116 116),Z7289,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1533 126),(R Z5507 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6318,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3425,Z7702,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3718,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z964 u87 87),Z5152,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2690 u36 36),(R Z6879 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z3885,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1124,(R Z5267 u127 127),Z1124,Z1124⟩,⟨(R u121 Z2123 121),(R Z5790 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),Z7078,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4904,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1342 28),(R Z5389 u127 127),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6014,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3201 126),Z7414,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5027,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z5541 u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6422,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3489,(R Z7830 u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z5060 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,(R Z5586 u127 127),Z1720,Z1720⟩,⟨Z2585,Z6614,Z2585,Z2585⟩⟩,⟨⟨Z290,Z3782,Z290,Z290⟩,⟨Z986,Z5181,Z986,Z986⟩,⟨(R u104 Z1965 104),(R (R Z5731 u109 109) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6910,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4350,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1207 u32 32),(R Z5302 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,(R Z5818 u109 109),Z2189,Z2189⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7223,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z663,Z4937,Z663,Z663⟩,⟨(R u28 Z1403 28),(R (R Z5437 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2365 62),Z6089,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3318,(R Z7520 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,Z5095,Z899,Z899⟩,⟨Z1756,(R (R Z5615 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2635,Z6705,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z315 7),Z3828,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1046 u53 53),Z5212,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2019 71),(R Z5753 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2851 u53 53),Z6965,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4450 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1265 121),Z5338,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,(R Z5842 u127 127),Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z7268,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z703,Z4976,Z703,Z703⟩,⟨(R Z1495 u125 125),(R Z5472 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2409,Z6206,Z2409,Z2409⟩,⟨Z3376,Z7615,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z916,(R (R Z5124 u32 32) u96 96),Z916,Z916⟩,⟨(R u100 Z1799 100),(R (R Z5633 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2667,Z6814,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z342 7),Z3873,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,(R (R Z5240 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5772,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u104 Z2914 104),Z7006,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u76 Z574 76),Z4582,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1302 28),Z5371,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2271,(R Z5872 u127 127),Z2271,Z2271⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7330 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),Z5006,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1545 126),(R (R Z5512 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2477 u64 64),(R Z6342 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3445,(R Z7730 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3735,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z969 u87 87),Z5158,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1897 u53 53),Z5711,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2758 117),Z6887,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z410,Z4126,Z410,Z410⟩,⟨Z1128,(R Z5276 u127 127),Z1128,Z1128⟩,⟨Z2138,(R (R Z5795 u109 109) u127 127),Z2138,Z2138⟩,⟨(R u121 Z2949 121),(R Z7126 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z609,Z4911,Z609,Z609⟩,⟨(R u28 Z1350 28),Z5400,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u76 Z2287 76),Z6026,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3205 126),Z7440,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z795 76),(R Z5031 u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1663 1),Z5545,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6442 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R Z7852 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z871,Z5070,Z871,Z871⟩,⟨(R u100 Z1740 100),(R (R Z5601 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2608 u116 116),Z6638,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3787,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z990 28),Z5190,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2812 126),(R Z6915 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4427 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1227,(R Z5311 u127 127),Z1227,Z1227⟩,⟨Z2196,(R Z5825 u109 109),Z2196,Z2196⟩,⟨Z3018,Z7227,Z3018,Z3018⟩⟩,⟨⟨Z677,Z4942,Z677,Z677⟩,⟨(R u28 (R Z1418 u12 12) 28),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u126 Z2388 126),Z6110,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,Z7574,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3611,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,Z5106,Z904,Z904⟩,⟨Z1765,(R (R Z5619 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2652,(R Z6729 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z3835,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1058 117),Z5220,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5758,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6975,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z519,(R (R Z4461 u32 32) u96 96),Z519,Z519⟩,⟨(R u121 Z1274 121),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,Z5850,Z2237,Z2237⟩,⟨(R u121 Z3060 121),Z7275,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4981 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),(R Z5486 u109 109),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2427,Z6234,Z2427,Z2427⟩,⟨Z3386,(R Z7630 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z5141,Z940,Z940⟩,⟨(R u100 Z1846 100),(R (R Z5638 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2673,Z6835,Z2673,Z2673⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3877,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1108,(R (R Z5245 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z5777,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2933 57),Z7021,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4614,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1322,Z5375,Z1322,Z1322⟩,⟨(R u76 Z2275 76),Z5970,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3182 62),Z7366,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z748 71),Z5014,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1566,(R (R Z5516 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2487,Z6374,Z2487,Z2487⟩,⟨Z3454,Z7781,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3741,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z974,Z5163,Z974,Z974⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5716 u127 127),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6892,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4170,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),Z5282,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z5800,Z2151,Z2151⟩,⟨(R u121 Z2955 121),Z7184,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z626,Z4918,Z626,Z626⟩,⟨Z1384,Z5406,Z1384,Z1384⟩,⟨Z2318,Z6042,Z2318,Z2318⟩,⟨(R u126 Z3209 126),Z7464,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z808 u96 96),Z5037,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1689 65),(R Z5558 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6506,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z5046 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5574,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,Z6586,Z2570,Z2570⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R u28 Z979 28),(R (R Z5171 u109 109) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1948 u40 40),Z5723,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z2783 62),Z6898,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4261 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R (R Z5291 u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z5808,Z2171,Z2171⟩,⟨(R u121 Z2963 121),Z7198,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z4923,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R Z1389 u92 92),(R (R Z5418 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2351 62),Z6058,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3234 u64 64),Z7492,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3583,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,Z5083,Z885,Z885⟩,⟨(R u100 Z1749 100),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2614,Z6661,Z2614,Z2614⟩⟩,⟨⟨(R u7 Z302 7),Z3800,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1017 u92 92),(R (R Z5195 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1997 7),(R Z5742 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z6928,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5321,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2213,(R (R Z5831 u109 109) u127 127),Z2213,Z2213⟩,⟨(R u57 Z3029 57),Z7245,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z689,(R (R Z4953 u32 32) u96 96),Z689,Z689⟩,⟨Z1469,Z5461,Z1469,Z1469⟩,⟨(R Z2396 u109 109),Z6154,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3353,Z7597,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,(R (R Z5116 u32 32) u96 96),Z909,Z909⟩,⟨(R Z1790 u36 36),(R (R (R Z5625 u32 32) u96 96) u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2659,Z6789,Z2659,Z2659⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z3859,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1079,Z5232,Z1079,Z1079⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5763 u109 109),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6981,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4523 u109 109),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1282,(R (R Z5350 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2242,(R Z5856 u127 127),Z2242,Z2242⟩,⟨(R u28 Z3091 28),(R Z7281 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4986 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1518 62),Z5501,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6279,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3417,Z7657,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨Z947,Z5148,Z947,Z947⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5645 u32 32) u96 96),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2684,(R Z6854 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3882,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1116,Z5263,Z1116,Z1116⟩,⟨(R u121 Z2112 121),Z5786,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2942 57),(R Z7032 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4671 u127 127),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1339,(R Z5382 u109 109),Z1339,Z1339⟩,⟨Z2280,Z5998,Z2280,Z2280⟩,⟨(R u62 Z3193 62),(R Z7393 u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z773,(R Z5021 u109 109),Z773,Z773⟩,⟨Z1591,Z5536,Z1591,Z1591⟩,⟨Z2503,(R Z6395 u116 116),Z2503,Z2503⟩,⟨Z3472,(R Z7796 u116 116),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5054,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z5580 u127 127),Z1706,Z1706⟩,⟨Z2581,(R Z6595 u116 116),Z2581,Z2581⟩⟩,⟨⟨Z269,Z3776,Z269,Z269⟩,⟨Z983,(R Z5177 u127 127),Z983,Z983⟩,⟨(R u104 Z1954 104),(R Z5727 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 Z2790 62),Z6905,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4317 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1203 u32 32),Z5298,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2186,(R Z5815 u127 127),Z2186,Z2186⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7206,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z653,Z4934,Z653,Z653⟩,⟨Z1393,(R (R Z5434 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u62 Z2360 62),Z6070,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3304 126),(R Z7510 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z894,(R (R Z5089 u32 32) u96 96),Z894,Z894⟩,⟨(R u100 Z1753 100),(R (R Z5611 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2623,(R Z6695 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z3824,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5205,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5750,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2843,Z6950,Z2843,Z2843⟩⟩,⟨⟨Z486,(R (R Z4445 u32 32) u96 96),Z486,Z486⟩,⟨(R u57 Z1248 57),(R Z5326 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z5838,Z2224,Z2224⟩,⟨(R u57 Z3033 57),Z7262,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z700,(R (R Z4966 u32 32) u96 96),Z700,Z700⟩,⟨Z1485,Z5467,Z1485,Z1485⟩,⟨Z2404,Z6174,Z2404,Z2404⟩,⟨Z3372,(R Z7603 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z913,(R (R Z5120 u32 32) u96 96),Z913,Z913⟩,⟨(R u100 Z1794 100),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2663 u116 116),Z6806,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3863,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1100,(R (R Z5237 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u104 Z2071 104),Z5768,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2908,Z7002,Z2908,Z2908⟩⟩,⟨⟨Z538,(R Z4557 u109 109),Z538,Z538⟩,⟨(R u28 Z1291 28),Z5366,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2254,Z5866,Z2254,Z2254⟩,⟨(R Z3120 u92 92),Z7303,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u71 Z733 71),Z5002,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1535 126),(R Z5508 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6322,Z2454,Z2454⟩,⟨Z3427,(R Z7703 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3719,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z966 u87 87),Z5154,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2691 u36 36),Z6884,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u1 Z392 1),Z3886,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1125,Z5271,Z1125,Z1125⟩,⟨(R u121 Z2125 121),(R Z5791 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),Z7098,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4905,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1346 28),(R Z5390 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u76 Z2284 76),Z6017,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3202 126),Z7419,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z785 76),(R Z5028 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5542,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6433,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,Z7831,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5062,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,(R (R Z5598 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2586,Z6618,Z2586,Z2586⟩⟩,⟨⟨Z291,Z3783,Z291,Z291⟩,⟨(R u28 Z987 28),(R Z5182 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 Z1966 104),Z5732,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6911,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z472,(R (R Z4370 u32 32) u96 96),Z472,Z472⟩,⟨Z1220,Z5304,Z1220,Z1220⟩,⟨Z2190,(R Z5820 u109 109),Z2190,Z2190⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7224,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z667,Z4938,Z667,Z667⟩,⟨(R u28 Z1409 28),(R (R Z5438 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2367 62),(R Z6094 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3319,Z7535,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3606,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,Z5100,Z901,Z901⟩,⟨Z1757,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1757,Z1757⟩,⟨Z2637,(R Z6710 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z316 7),Z3829,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1049 u53 53),(R Z5214 u109 109),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2021 71),Z5754,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2852 117),Z6967,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4451 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1268 121),(R (R Z5341 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2234,Z5844,Z2234,Z2234⟩,⟨(R u121 Z3048 121),(R Z7270 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z704,Z4977,Z704,Z704⟩,⟨(R Z1496 u125 125),Z5476,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2413,Z6218,Z2413,Z2413⟩,⟨Z3382,Z7627,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3671,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R (R Z5125 u32 32) u96 96),Z917,Z917⟩,⟨Z1805,(R (R Z5635 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2668,(R Z6816 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z361 71),Z3874,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1104,(R (R Z5241 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u104 Z2076 104),(R Z5773 u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2920 104),(R Z7007 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4591 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1305,(R Z5372 u127 127),Z1305,Z1305⟩,⟨(R u76 Z2272 76),(R Z5947 u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7339,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),Z5009,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1546 126),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6350,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3446,Z7778,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3737,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z970,Z5159,Z970,Z970⟩,⟨(R u117 Z1900 117),Z5712,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),Z6888,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4138 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R Z5277 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2140,Z5796,Z2140,Z2140⟩,⟨(R u121 Z2951 121),Z7142,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z615,Z4914,Z615,Z615⟩,⟨Z1358,Z5401,Z1358,Z1358⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6030,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u126 Z3206 126),Z7457,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z797 76),(R Z5034 u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),Z5549,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6446,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z5071,Z875,Z875⟩,⟨(R u100 Z1741 100),(R (R Z5602 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2610 u116 116),Z6641,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3789,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z997,(R Z5191 u127 127),Z997,Z997⟩,⟨(R u7 Z1992 7),(R Z5737 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2813 126),Z6916,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4430 u32 32) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5312 u127 127),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2198,(R Z5826 u109 109),Z2198,Z2198⟩,⟨(R u57 Z3019 57),Z7240,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z678,(R Z4944 u109 109),Z678,Z678⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R Z5456 u109 109),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u126 Z2390 126),Z6118,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3335,Z7579,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,Z5109,Z905,Z905⟩,⟨Z1779,(R (R Z5620 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2655,Z6751,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),Z3837,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1067 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2058 104),Z5759,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2878,Z6976,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4462 u32 32) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1276 121),(R (R Z5345 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,(R Z5851 u127 127),Z2238,Z2238⟩,⟨(R Z3069 u127 127),(R Z7276 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4982 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1500,Z5492,Z1500,Z1500⟩,⟨Z2432,Z6238,Z2432,Z2432⟩,⟨Z3388,Z7631,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,Z5142,Z941,Z941⟩,⟨(R u100 Z1848 100),(R (R Z5640 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2675,(R Z6837 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z365 71),Z3878,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1109,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1109,Z1109⟩,⟨(R u57 Z2089 57),(R Z5778 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2938 57),Z7023,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4619 u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1331,Z5377,Z1331,Z1331⟩,⟨(R u100 Z2276 100),Z5974,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u62 Z3183 62),Z7367,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z749 71),Z5015,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1568,(R (R Z5518 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u104 Z2488 104),Z6378,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3456,Z7783,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z975 28),(R Z5164 u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1924,(R Z5717 u109 109),Z1924,Z1924⟩,⟨(R (R u117 Z2769 117) u125 125),Z6893,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4179,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),Z5283,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,Z5802,Z2157,Z2157⟩,⟨(R u121 Z2956 121),Z7185,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z628,Z4919,Z628,Z628⟩,⟨Z1385,Z5410,Z1385,Z1385⟩,⟨Z2319,Z6046,Z2319,Z2319⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7470,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z811,Z5040,Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5560 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6518,Z2560,Z2560⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3530,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5048,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5575,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2572,Z6589,Z2572,Z2572⟩⟩,⟨⟨Z265,Z3762,Z265,Z265⟩,⟨Z980,Z5172,Z980,Z980⟩,⟨Z1949,(R Z5724 u127 127),Z1949,Z1949⟩,⟨(R u62 Z2786 62),(R Z6899 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z436,(R (R Z4262 u32 32) u96 96),Z436,Z436⟩,⟨(R u7 Z1149 7),Z5295,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨(R (R u121 Z2964 121) u125 125),Z7202,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z4924 u32 32) u96 96),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1390 u92 92),Z5428,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2354 62),Z6059,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3235 u64 64),Z7497,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,Z5085,Z887,Z887⟩,⟨(R u100 Z1750 100),(R (R Z5608 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2616,(R Z6666 u116 116),Z2616,Z2616⟩⟩,⟨⟨(R u7 Z304 7),Z3818,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5197,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5744,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2830,Z6929,Z2830,Z2830⟩⟩,⟨⟨Z483,(R (R (R Z4439 u32 32) u96 96) u109 109),Z483,Z483⟩,⟨Z1235,Z5322,Z1235,Z1235⟩,⟨Z2214,(R Z5835 u109 109),Z2214,Z2214⟩,⟨(R u57 Z3030 57),(R Z7246 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z691,Z4955,Z691,Z691⟩,⟨Z1470,Z5462,Z1470,Z1470⟩,⟨Z2401,Z6158,Z2401,Z2401⟩,⟨Z3355,Z7598,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,(R (R Z5117 u32 32) u96 96),Z910,Z910⟩,⟨Z1791,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1791,Z1791⟩,⟨(R Z2660 u116 116),Z6793,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨Z1082,Z5233,Z1082,Z1082⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5765 u109 109),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R Z2900 u64 64),Z6983,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4543,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1288,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1288,Z1288⟩,⟨Z2243,Z5860,Z2243,Z2243⟩,⟨(R Z3092 u64 64),Z7287,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4988 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1519 62),(R Z5502 u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6286 u116 116),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3422,Z7697,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3715,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z952,Z5150,Z952,Z952⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2687 u36 36),Z6866,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3883,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1119,Z5265,Z1119,Z1119⟩,⟨(R u121 Z2117 121),(R Z5787 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),Z7035,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4702,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1340 u92 92),Z5383,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u76 Z2281 76),Z6002,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7407,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5022,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5539,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2507,Z6398,Z2507,Z2507⟩,⟨Z3473,(R Z7828 u116 116),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z5055 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5584,Z1712,Z1712⟩,⟨Z2582,Z6602,Z2582,Z2582⟩⟩,⟨⟨Z270,Z3778,Z270,Z270⟩,⟨(R u28 Z984 28),Z5178,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1957,(R Z5729 u109 109),Z1957,Z1957⟩,⟨(R u62 Z2792 62),Z6906,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4318 u32 32) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1204 u32 32),Z5300,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2187,(R Z5816 u127 127),Z2187,Z2187⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7216,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z654,Z4935,Z654,Z654⟩,⟨(R u28 Z1396 28),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2362 62),Z6078,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R Z3315 u96 96) u127 127),Z7513,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,Z5092,Z895,Z895⟩,⟨(R u100 Z1754 100),(R (R Z5612 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2632,Z6698,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),Z3826,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1023,Z5206,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z5751 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2848 u53 53),Z6956,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z491,(R (R Z4446 u32 32) u96 96),Z491,Z491⟩,⟨(R u57 Z1253 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2226,Z5840,Z2226,Z2226⟩,⟨(R u57 Z3034 57),(R Z7263 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z701,Z4973,Z701,Z701⟩,⟨Z1487,Z5468,Z1487,Z1487⟩,⟨Z2405,Z6178,Z2405,Z2405⟩,⟨Z3373,Z7604,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z914,(R (R Z5121 u32 32) u96 96),Z914,Z914⟩,⟨(R u100 Z1796 100),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2664 u116 116),Z6807,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3866,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1101,(R (R Z5238 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5769,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 Z2912 104),Z7003,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z545,Z4562,Z545,Z545⟩,⟨(R u28 Z1299 28),Z5367,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2269,(R Z5867 u127 127),Z2269,Z2269⟩,⟨(R (R Z3121 u92 92) u116 116),Z7316,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5004 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1536 126),(R (R Z5510 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2461,Z6334,Z2461,Z2461⟩,⟨Z3428,(R Z7728 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3722,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z967,Z5155,Z967,Z967⟩,⟨Z1871,(R Z5709 u109 109),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6885,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4071 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1126,Z5272,Z1126,Z1126⟩,⟨(R Z2131 u109 109),(R Z5793 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2947 57),(R Z7105 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4908 u32 32) u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1347 28),(R Z5395 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2285 100),Z6018,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3203 126),(R Z7421 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z788,(R Z5029 u109 109),Z788,Z788⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5543 u109 109),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2541 121),Z6434,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3493,(R Z7849 u116 116),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z5066,Z859,Z859⟩,⟨(R Z1735 u36 36),(R (R Z5599 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2596,(R Z6622 u116 116),Z2596,Z2596⟩⟩,⟨⟨Z292,Z3784,Z292,Z292⟩,⟨(R u28 Z988 28),Z5184,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1975,Z5733,Z1975,Z1975⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6913,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z473,(R (R Z4371 u32 32) u96 96),Z473,Z473⟩,⟨Z1221,Z5305,Z1221,Z1221⟩,⟨Z2191,(R Z5821 u109 109),Z2191,Z2191⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7225 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z675,(R (R Z4939 u32 32) u96 96),Z675,Z675⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R Z5440 u32 32) u96 96),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u62 Z2368 62),(R Z6095 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3322,(R Z7562 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3609,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z902,(R Z5101 u127 127),Z902,Z902⟩,⟨Z1758,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1758,Z1758⟩,⟨Z2638,Z6713,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z317 7),Z3830,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z5215,Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z5755,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2854 117),Z6968,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4458 u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1270 121),(R (R Z5342 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z5845,Z2235,Z2235⟩,⟨(R u121 Z3058 121),Z7272,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z705,(R Z4978 u127 127),Z705,Z705⟩,⟨(R Z1497 u125 125),Z5479,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2415,Z6222,Z2415,Z2415⟩,⟨Z3384,(R Z7628 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3672,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R (R (R Z5126 u32 32) u96 96) u127 127),Z926,Z926⟩,⟨Z1817,(R (R Z5636 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2670,Z6825,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z362 71),Z3875,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,(R (R Z5242 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u104 Z2080 104),Z5774,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u104 Z2924 104),Z7016,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u76 Z577 76),Z4594,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1313,Z5373,Z1313,Z1313⟩,⟨(R u100 Z2273 100),Z5958,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7349,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z5010,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1547 u96 96),(R (R Z5514 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6366,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3449,Z7779,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3738,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u28 Z972 28),Z5160,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u117 Z1903 117),Z5714,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2764 117),Z6889,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4139 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),Z5279,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z5797,Z2145,Z2145⟩,⟨(R u121 Z2952 121),Z7179,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z621,Z4915,Z621,Z621⟩,⟨Z1378,(R Z5402 u127 127),Z1378,Z1378⟩,⟨Z2310,Z6034,Z2310,Z2310⟩,⟨(R u126 Z3207 126),Z7458,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z799,(R (R Z5035 u109 109) u127 127),Z799,Z799⟩,⟨(R u1 Z1672 1),(R Z5551 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6478,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,(R (R Z5075 u32 32) u96 96),Z877,Z877⟩,⟨Z1743,(R (R Z5603 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2611,Z6642,Z2611,Z2611⟩⟩,⟨⟨(R Z296 u69 69),Z3793,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z999,(R Z5192 u127 127),Z999,Z999⟩,⟨(R u7 Z1993 7),Z5738,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2815 126),Z6920,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4431 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5314 u32 32) u96 96),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2207,(R (R Z5827 u109 109) u127 127),Z2207,Z2207⟩,⟨(R u57 Z3020 57),Z7241,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z679,Z4945,Z679,Z679⟩,⟨Z1447,Z5457,Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z6122,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z5112,Z906,Z906⟩,⟨(R Z1787 u36 36),(R (R Z5622 u32 32) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2656,Z6761,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z327 71),Z3840,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5227 u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5760 u127 127),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2879,Z6978,Z2879,Z2879⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4463 u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1277 121),(R (R Z5346 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,(R Z5852 u127 127),Z2239,Z2239⟩,⟨Z3071,Z7277,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1507 62),Z5494,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2434,Z6262,Z2434,Z2434⟩,⟨Z3390,Z7634,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3708,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z5143,Z942,Z942⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5641 u32 32) u96 96),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2677,Z6848,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z366 71),Z3879,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1110,Z5258,Z1110,Z1110⟩,⟨(R u57 Z2095 57),Z5780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),Z7024,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4623 u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1336 u92 92),Z5379,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5978,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u62 Z3190 62),(R Z7368 u116 116),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z751 71),Z5016,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1569,(R (R Z5519 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u104 Z2489 104),Z6386,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3458,Z7791,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R Z5166 u109 109),Z976,Z976⟩,⟨Z1931,Z5719,Z1931,Z1931⟩,⟨(R (R u117 Z2770 117) u125 125),Z6894,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4202 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R Z5284 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,Z5804,Z2159,Z2159⟩,⟨(R u121 Z2957 121),(R Z7186 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,(R Z4920 u127 127),Z631,Z631⟩,⟨Z1386,Z5415,Z1386,Z1386⟩,⟨Z2320,Z6047,Z2320,Z2320⟩,⟨Z3231,Z7475,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z814 1),(R Z5041 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5565 u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2561,Z6521,Z2561,Z2561⟩,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39679 ok39679)
