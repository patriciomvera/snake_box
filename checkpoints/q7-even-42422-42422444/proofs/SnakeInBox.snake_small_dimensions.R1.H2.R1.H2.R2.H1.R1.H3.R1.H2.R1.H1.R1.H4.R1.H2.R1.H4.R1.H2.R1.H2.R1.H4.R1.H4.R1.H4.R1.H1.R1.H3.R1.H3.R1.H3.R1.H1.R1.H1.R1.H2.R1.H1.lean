import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35490 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408231) (lf 828739301948194828) (lf 155653)) (node (lf 1026919682631049348) (lf 15704342592) (lf 855785088968278072) (lf 1026919682631049348)) (node (lf 58829979639883) (lf 1035945568885194824) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224435015574619766954) (lf 134701583482922) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 81000834017453136196747268) (lf 1026915282100977708) (lf 882786895523250196) (lf 81000834017453136196747268)) (node (lf 7449468971) (lf 1026915279751938092) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 1026943868799320160) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040053) (lf 1103503968053215306) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283269) (lf 1035951068658057312) (lf 6494001599448057430048) (lf 117110136283269)) (node (lf 135802505322663) (lf 8412553067204515938358) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733373595) (lf 1130507969470382092) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 1044923081459761160) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 981870489130188828) (lf 1044925280483328036) (lf 1302559)) (node (lf 35737953509409) (lf 8634112156672061128762) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772475619) (lf 1103473178908606496) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 122052099489800) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3252619) (lf 8560262104693537964044) (lf 1204359)) (node (lf 1400875) (lf 136353133035596) (lf 8191327247407931654200) (lf 1400875)) (node (lf 1495237412451287052) (lf 8265096220299510841420) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929871) (lf 1130522265537675312) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9961593105864873607178) (lf 1008908577555300363) (lf 8560262109091584475156) (lf 9961593105864873607178)) (node (lf 131953275011216) (lf 1035922480751755308) (lf 131953275011216) (lf 131953275011216)) (node (lf 52232775721031) (lf 134699569741832) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577650871) (lf 693631310173929480) (lf 16577650871) (lf 16577650871))) (node (node (lf 118759605141652) (lf 10469507100) (lf 8560081971703559094304) (lf 118759605141652)) (node (lf 34638576115755) (lf 100064014434358) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101304989) (lf 1130491477332590612) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 855775192826560520) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 11543314476) (lf 7969822193439333613606) (lf 14966841503)) (node (lf 14161633475) (lf 1026932871938015296) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 1103503965234642976) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408193) (lf 7231790286609372577804) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 819740903148535836) (lf 8191075026037589147668) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 14630764634) (lf 972885277557702724) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 8412724220483030745172) (lf 5302214727) (lf 5302214727)) (node (lf 16040935654) (lf 1130534360702631992) (lf 16040935654) (lf 16040935654))) (node (node (lf 1187981) (lf 8456241163) (lf 7969732114849716273178) (lf 1187981)) (node (lf 6863008549520194945170) (lf 1053941275965259828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106603593) (lf 134702522892296) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056429) (lf 738671705165299720) (lf 2056429) (lf 2056429))) (node (node (lf 6862900449933387776138) (lf 810733699129049116) (lf 1044923081460072480) (lf 6862900449933387776138)) (node (lf 9224218816401005428890) (lf 1116992771602710582) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105784551419033653416149022) (lf 1103500665894404116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 828759092217905160) (lf 3195163) (lf 3195163))) (node (node (lf 1008894837821505680) (lf 125356405981236) (lf 1044926379994955814) (lf 1008894837821505680)) (node (lf 1026937276964839618) (lf 1053962166686400576) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365787996386) (lf 134701180829732) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3440973) (lf 7010483400919983849484) (lf 3440973) (lf 3440973)))) (node (node (node (lf 145140366778372) (lf 14228185172) (lf 7231889370199221420052) (lf 145140366778372)) (node (lf 103915728511117) (lf 810742499382820908) (lf 8560289168072744091736) (lf 103915728511117)) (node (lf 6107603027) (lf 9150593984532266614870) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 1103503967650562116) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 116557561708628) (lf 8191183115727181119514) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8634085131775761973300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930391) (lf 134706147213320) (lf 136904298930391) (lf 136904298930391)) (node (lf 1040497) (lf 882790193923571720) (lf 1040497) (lf 1040497))) (node (node (lf 86322065875085) (lf 1008892084880932892) (lf 6789194542823244169252) (lf 86322065875085)) (node (lf 69823216705591) (lf 102263037689914) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321437) (lf 1130504671874973722) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 1071957873766367240) (lf 3211559) (lf 3211559))) (node (node (lf 55528894341157) (lf 136351656640566) (lf 8560118009296671146032) (lf 55528894341157)) (node (lf 48933166964805) (lf 1117019159478976576) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 134701315047462) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440987) (lf 7010510422517748121612) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3506539) (lf 855760899712466956) (lf 286731)) (node (lf 56628540203047) (lf 13690830920) (lf 882806686732550200) (lf 56628540203047)) (node (lf 120410282221763) (lf 1053962166686400584) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 1130522265135022122) (lf 15906726093) (lf 15906726093))) (node (node (lf 7526974222789667537028) (lf 94567060717612) (lf 8560172037099036901396) (lf 7526974222789667537028)) (node (lf 1450033) (lf 8486421102795223040044) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 1080987064327864416) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1103512764146368586) (lf 2023543) (lf 2023543))) (node (node (lf 152837887868946) (lf 1117019160485757030) (lf 747685503771656224) (lf 152837887868946)) (node (lf 1107989974287311014) (lf 837769594705231926) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410684874907) (lf 1103492968776024076) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 792723697592205320) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 1008892086894460956) (lf 8560262117887677497380) (lf 6375612447)) (node (lf 1597507) (lf 1080966173606936634) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 1103478676466827296) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 1044946171204288520) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3219847) (lf 7010456383720266088468) (lf 1335435)) (node (lf 58827026554915) (lf 136353669906516) (lf 882809985267433534) (lf 58827026554915)) (node (lf 15906480331) (lf 8634085144969901506636) (lf 15906480331) (lf 15906480331)) (node (lf 61030076833871) (lf 1130531061630828592) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302667) (lf 102263642112058) (lf 6051252716781923729434) (lf 1302667)) (node (lf 3959857203) (lf 7822239241346715402292) (lf 3959857203) (lf 3959857203)) (node (lf 6376054855) (lf 134700509380616) (lf 6376054855) (lf 6376054855)) (node (lf 13872496543862660726840) (lf 765688905285599240) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 50031738724379) (lf 123155772080156) (lf 8191183119025716002848) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 8265105215404137693238) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8265136760400524181660) (lf 1130494775867523092) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293455) (lf 972868784883023880) (lf 3293455) (lf 3293455))) (node (node (lf 53328528793629) (lf 123156845821996) (lf 7231979452087373643814) (lf 53328528793629)) (node (lf 46734143692867) (lf 1008922871206674496) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074085041039229092) (lf 1130534359092019232) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162439) (lf 8191020978444014092300) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 1035913685262712860) (lf 7231862348601457147924) (lf 4630814725)) (node (lf 26941055131661) (lf 15033417824) (lf 7969903274725300846660) (lf 26941055131661)) (node (lf 7449731143) (lf 1008922873220038740) (lf 7449731143) (lf 7449731143)) (node (lf 16175194345) (lf 1130514569895690302) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 123154362794056) (lf 7231871359099246788634) (lf 1204243)) (node (lf 1387139475112869908) (lf 954862082686779444) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426882121) (lf 134703328296968) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007261) (lf 855765297221763080) (lf 2007261) (lf 2007261))) (node (node (lf 8043618172539877081226) (lf 819740898383806492) (lf 8781623044573571514400) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 963872580610555962) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195735) (lf 1103512760522489876) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375389) (lf 909823886718533640) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 136351522422836) (lf 8560262118987189125158) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 1026943867054456896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 1103503965503078436) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375445) (lf 8191075021639542636556) (lf 3375445) (lf 3375445)))) (node (node (node (lf 221195) (lf 15301927012) (lf 7231916391796985692180) (lf 221195)) (node (lf 6936768500368374268044) (lf 8043618180232095678508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698586323) (lf 1117010363788755030) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 1130534361507938372) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645083369476) (lf 1035945568885194763) (lf 972862187813519386) (lf 10182981059645083369476)) (node (lf 34638441930791) (lf 1026919679543509044) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272277) (lf 1130488178260787212) (lf 15101272277) (lf 15101272277)) (node (lf 991329) (lf 1044919782924828680) (lf 991329) (lf 991329))) (node (node (lf 88521223348365) (lf 85770363207708) (lf 7969786163542802956324) (lf 88521223348365)) (node (lf 96114251522628260181950494) (lf 8043744288718243676218) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305049) (lf 1130511268944838682) (lf 15101305049) (lf 15101305049)) (node (lf 3326247) (lf 972881979022753800) (lf 3326247) (lf 3326247))) (node (node (lf 10773348927598900822020) (lf 123157785346106) (lf 8191210149419573297200) (lf 10773348927598900822020)) (node (lf 48933166964745) (lf 128651317035072) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549880550) (lf 1130522264866586662) (lf 136355549880550) (lf 136355549880550)) (node (lf 3162463) (lf 7969741114352389636108) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 8191237151226128269324) (lf 548899)) (node (lf 1324114369164197927) (lf 15435874376) (lf 8560172056890246201400) (lf 1324114369164197927)) (node (lf 981896882577490058) (lf 1053965465221333064) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175177901) (lf 1130534359763107882) (lf 16175177901) (lf 16175177901))) (node (node (lf 253969) (lf 1053941275965161483) (lf 999880487445512212) (lf 253969)) (node (lf 11215908654132681342992) (lf 963864886713696300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 1080989263351119972) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 1103509466550960216) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942549) (lf 1080992562489983082) (lf 765699902281170976) (lf 14563942549)) (node (lf 66524279136309) (lf 981884780365217846) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224362949183415074970) (lf 1130525561656688652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 909817289648668680) (lf 3293449) (lf 3293449))) (node (node (lf 516127) (lf 9150638988642703196188) (lf 6789194543922755797030) (lf 516127)) (node (lf 5570617411) (lf 117653516124224) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 1103486373048336416) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 1071975465952673800) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 1105931) (lf 8191048004439824875540) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 125358687682646) (lf 999903577189695550) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 1026932873683042380) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438291503) (lf 134702523007032) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1140957193) (lf 117656804573248) (lf 720660607472500762) (lf 1140957193)) (node (lf 12550840499) (lf 837768491032854580) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568621101266) (lf 134701180551176) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136904835801273) (lf 76970511663112) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590957989897477251082) (lf 774704902110019612) (lf 882793492593016864) (lf 85232590957989897477251082)) (node (lf 103916399648939) (lf 9150566945342316298294) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690001999) (lf 1130500273425743892) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227925) (lf 792726996127137800) (lf 3227925) (lf 3227925))) (node (node (lf 10625612834976808796176) (lf 11543756844) (lf 8781505954281794551846) (lf 10625612834976808796176)) (node (lf 55531042054213) (lf 1117009263874179136) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 1130496975964553252) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 6272586616372495335436) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 11543830572) (lf 6789149498030877360148) (lf 11074183301)) (node (lf 103915728511147) (lf 15436071014) (lf 972888576092618822) (lf 103915728511147)) (node (lf 16174915729) (lf 9150666041026793046100) (lf 16174915729) (lf 16174915729)) (node (lf 132507057856689) (lf 1103509464806129726) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 417811) (lf 954875280248963148) (lf 7969759136447480545306) (lf 417811)) (node (lf 103915996995733) (lf 8265096207105371308084) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769417) (lf 134703730999304) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 972858889278226440) (lf 1810621) (lf 1810621))) (node (node (lf 15944730714125) (lf 837755297430192156) (lf 7010510435711887654948) (lf 15944730714125)) (node (lf 851282596235411612) (lf 1035930175722225722) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 123160269373654) (lf 1103472078994309146) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522845) (lf 1071953475719790600) (lf 3522845) (lf 3522845))) (node (node (lf 15235063971) (lf 12214403126) (lf 7969849217236121141290) (lf 15235063971)) (node (lf 47834058006599) (lf 1117015860944044096) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 1130534359360454692) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 7010501415318493364236) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1269899) (lf 16644104312) (lf 8560081965106489327636) (lf 1269899)) (node (lf 8707709974640019669132) (lf 918828887084367916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 8855473103149164445786) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 138003205521478) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626131) (lf 1035947770123173978) (lf 6125057710773940551712) (lf 99516339626131)) (node (lf 4228309031) (lf 1080962875072053300) (lf 4228309031) (lf 4228309031)) (node (lf 1794139) (lf 1130493675819008012) (lf 1794139) (lf 1794139)) (node (lf 794689) (lf 792721498568917000) (lf 794689) (lf 794689))) (node (node (lf 103914386137229) (lf 85770363273244) (lf 7231979450987862016036) (lf 103914386137229)) (node (lf 12819316894) (lf 8486484160886587736122) (lf 12819316894) (lf 12819316894)) (node (lf 1859683) (lf 1130514567479771162) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 107756837699592) (lf 3260715) (lf 3260715))) (node (node (lf 125906229502117) (lf 589888) (lf 972874282441424944) (lf 125906229502117)) (node (lf 57729259970569) (lf 1008918473160097864) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098570) (lf 1103512761730449446) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3514795) (lf 765688907164893196) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 999876089399001100) (lf 1204357)) (node (lf 126455045701766) (lf 116561923440716) (lf 999900278654812216) (lf 126455045701766)) (node (lf 1053962173196812426) (lf 1117018059967332424) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855504637150434525356) (lf 134701986136112) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 647179) (lf 102263641604154) (lf 8191264177221939052564) (lf 647179)) (node (lf 132503030833297) (lf 8486529189186280128556) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002017000365523092) (lf 9150666053121420951658) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 1103512765488545886) (lf 16712130775) (lf 16712130775))) (node (node (lf 14496825492) (lf 136348771008632) (lf 7010555469509138186272) (lf 14496825492)) (node (lf 16711622839) (lf 1053942375476887606) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 1130534357749841932) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 1071946878649925640) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 1116978477951549468) (lf 7010591501604692099110) (lf 12819112095)) (node (lf 97322144410151951708749891) (lf 136347495497792) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1603336999258325028) (lf 134700912394272) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244351) (lf 6124985642184786214924) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 123154362793995) (lf 7010483405318030360596) (lf 1409359877)) (node (lf 129205167022243) (lf 136353804124246) (lf 8191327250706466537534) (lf 129205167022243)) (node (lf 14832738445) (lf 8265105231896812109908) (lf 14832738445) (lf 14832738445)) (node (lf 132507192090855) (lf 1103503966845255736) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473609) (lf 131950455947328) (lf 6493992588950267789338) (lf 3288473609)) (node (lf 12282388643) (lf 954862082686713908) (lf 12282388643) (lf 12282388643)) (node (lf 135254830153943) (lf 134701583253512) (lf 135254830153943) (lf 135254830153943)) (node (lf 1121530463204868280) (lf 1044912086343319560) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 120409073885339) (lf 8486276978811053899804) (lf 8560172043696106668064) (lf 120409073885339)) (node (lf 102816351084699) (lf 1026920779055136822) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 1103489670777962516) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 909820588183601160) (lf 3277079) (lf 3277079))) (node (node (lf 10805829789) (lf 112162266251316) (lf 8191237165519779430438) (lf 10805829789)) (node (lf 125908377182403) (lf 1080981565829988416) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 1103486373316771876) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 6051252709085342334988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 1105984) (lf 7969741118750436147220) (lf 1368199)) (node (lf 130303739125925) (lf 16107159664) (lf 1071975465952673862) (lf 130303739125925)) (node (lf 16107798672) (lf 9150566962934502342742) (lf 16107798672) (lf 16107798672)) (node (lf 811091) (lf 138001863196740) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1026937272333533268) (lf 7969786158045244817434) (lf 14161191059)) (node (lf 101716973625493) (lf 954862085505450036) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449987481672) (lf 134705073340424) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 8523604031) (lf 720660604922314760) (lf 8523604031) (lf 8523604031))) (node (node (lf 1279038238836817932) (lf 85766739329052) (lf 6789167521225479897124) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 102263037624378) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610177982622) (lf 1103475377529241626) (lf 122610177982622) (lf 122610177982622)) (node (lf 3277089) (lf 909828284765110280) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 123157516910646) (lf 7231952435987167510576) (lf 12013887651)) (node (lf 12027736546106405347394) (lf 1117018059967332416) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66528037642313) (lf 1130504672680280102) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178841) (lf 8191093036038052151308) (lf 3178841) (lf 3178841)))) (node (node (node (lf 42334217805837) (lf 837764098019508268) (lf 8560117993903508357140) (lf 42334217805837)) (node (lf 4228259887) (lf 1053936877918748716) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1117012562812010586) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 138004279394374) (lf 1859795) (lf 1859795))) (node (node (lf 12147925125) (lf 119855828156506) (lf 7010501426313609642016) (lf 12147925125)) (node (lf 101717107957927) (lf 7822257256844736544822) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224209946) (lf 1103478675124649996) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3219847) (lf 87965628104712) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939732) (lf 8265105201110486532124) (lf 7453367401470543560740) (lf 8117414157133615939732)) (node (lf 35738356228129) (lf 8634085135074296856634) (lf 35738356228129) (lf 35738356228129)) (node (lf 15504023779) (lf 1130531060154433562) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 1044942872669356040) (lf 3244337) (lf 3244337))) (node (node (lf 1026919682631049378) (lf 14630469696) (lf 8191327243009885143088) (lf 1026919682631049378)) (node (lf 1663051) (lf 1026937269984591944) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 1130504672948715562) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457381) (lf 792710504929165324) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 7969822179145682452492) (lf 286725)) (node (lf 1368103) (lf 16107044928) (lf 7969849224932702535736) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1053959967663112264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444022773874507946) (lf 138000118366250) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 112710479126669) (lf 1035922481355735084) (lf 7453367392674450538516) (lf 112710479126669)) (node (lf 4228243495) (lf 94566456295468) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 1035951068054077536) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007269) (lf 1130525565817438282) (lf 2007269) (lf 2007269))) (node (node (lf 7822230220957683957892) (lf 1053965465221333003) (lf 6789149504627947126816) (lf 7822230220957683957892)) (node (lf 855785096552530086) (lf 8486340043499488362550) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245066955) (lf 1103489670241091596) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 1071944679626637320) (lf 3293443) (lf 3293443))) (node (node (lf 2214846491) (lf 8634085118581622439964) (lf 1071946878650204196) (lf 2214846491)) (node (lf 4362543153) (lf 1035930177333149754) (lf 4362543153) (lf 4362543153)) (node (lf 15504007363) (lf 1130494776672829472) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 127550328717320) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3375481) (lf 8560289126291302236172) (lf 1335431)) (node (lf 32438747504683) (lf 13691240524) (lf 8560262128882793775160) (lf 32438747504683)) (node (lf 182524098150412) (lf 9150539935839179931724) (lf 182524098150412) (lf 182524098150412)) (node (lf 69826572574823) (lf 1103503966308384816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187979) (lf 1053944576446644282) (lf 8781623037976501747732) (lf 1187979)) (node (lf 16107577488) (lf 1053936879261270060) (lf 16107577488) (lf 16107577488)) (node (lf 6376071255) (lf 137998104625160) (lf 6376071255) (lf 6376071255)) (node (lf 1117028512710705334) (lf 720652908340805640) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1269787) (lf 10469572636) (lf 7010591498306157215776) (lf 1269787)) (node (lf 34638576050203) (lf 8265060179407863906358) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 1103472078591655956) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 882796790993436680) (lf 3211535) (lf 3211535))) (node (node (lf 999903581619609754) (lf 116559775957036) (lf 8191183122324250886182) (lf 999903581619609754)) (node (lf 15235375299) (lf 1053954470104891456) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132901) (lf 1130525562998865952) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 666609715362562060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 918820094950866972) (lf 8560009907512451268628) (lf 4630618117)) (node (lf 1053944578863022218) (lf 125359358771296) (lf 999906875724578884) (lf 1053944578863022218)) (node (lf 6375989323) (lf 8634085149367948017748) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 1103489673596534846) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 9329164352) (lf 6494001596149522546714) (lf 11879587985)) (node (lf 1482805) (lf 1080962874132135988) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 138001057775624) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056413) (lf 747678904554258440) (lf 2056413) (lf 2056413))) (node (node (lf 8043492070650799079562) (lf 7822230220953321111580) (lf 1071944679626948640) (lf 8043492070650799079562)) (node (lf 9224227823600260169882) (lf 102259413745722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658228184424664121374) (lf 1103503964429336596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 855780690384781320) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 126455917625396) (lf 8560199068592405823526) (lf 1335331)) (node (lf 954875284410613892) (lf 1080983764853276736) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071984270166999206) (lf 137999715713060) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457357) (lf 720652910891106316) (lf 3457357) (lf 3457357)))) (node (node (node (lf 145140366835721) (lf 14362402902) (lf 7969759133148945661972) (lf 145140366835721)) (node (lf 130304007577741) (lf 819749694476828716) (lf 8781695132953935151192) (lf 130304007577741)) (node (lf 5704933443) (lf 1008923972731666518) (lf 5704933443) (lf 5704933443)) (node (lf 2056437) (lf 1130525565414785092) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 981902375571374166) (lf 7969849208440028119066) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 8855446060660679245876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 138004682096648) (lf 15101272279) (lf 15101272279)) (node (lf 1040481) (lf 84667093172232) (lf 1040481) (lf 1040481))) (node (node (lf 103914386186389) (lf 1026906483658850332) (lf 7010555471708161441828) (lf 103914386186389)) (node (lf 96111964126363120197550110) (lf 8043699252721969889338) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321433) (lf 1103486372645683226) (lf 15101321433) (lf 15101321433)) (node (lf 3227943) (lf 882809985133166600) (lf 3227943) (lf 3227943))) (node (node (lf 55528894275589) (lf 12214845494) (lf 855780690921766960) (lf 55528894275589)) (node (lf 57729259987013) (lf 126452293746752) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465828) (lf 137999849930790) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473755) (lf 7231871351402665394188) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 7969849200743446724620) (lf 548875)) (node (lf 1324087980348203042) (lf 14227767368) (lf 7453367412465659838520) (lf 1324087980348203042)) (node (lf 129206375243971) (lf 1117012562409111624) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 1130525563669954602) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046280383705464964) (lf 837768490630152203) (lf 8781532965983954173972) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 918828890439909420) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 1117015861346893920) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800679) (lf 1130534361910591562) (lf 8523800679) (lf 8523800679))) (node (node (lf 152837888065566) (lf 1117019160754192486) (lf 7969741125347505913888) (lf 152837888065566)) (node (lf 1107989974220161190) (lf 100060390490166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675210) (lf 1130514566540247052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 828752495148040200) (lf 3211529) (lf 3211529))) (node (node (lf 253979) (lf 8634103132980131954716) (lf 8781623046772594769956) (lf 253979)) (node (lf 4765294659) (lf 1116994970625966138) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 1130500274231050272) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359031) (lf 1071967769371164680) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3416479) (lf 7231817312605183361044) (lf 1597579)) (node (lf 58827831894059) (lf 14228111444) (lf 7969876249829001691198) (lf 58827831894059)) (node (lf 13758980237) (lf 1008918475173527628) (lf 13758980237) (lf 13758980237)) (node (lf 61030076833839) (lf 1130534360165761072) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302663) (lf 102263910547514) (lf 6125039693076896153626) (lf 1302663)) (node (lf 3557187619) (lf 8043600170231632674868) (lf 3557187619) (lf 3557187619)) (node (lf 7986733143) (lf 137999044263944) (lf 7986733143) (lf 7986733143)) (node (lf 136905775456473) (lf 792710503452475400) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738707987) (lf 125354795368476) (lf 855771894828744736) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 963870384271835190) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 1103475377126588436) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 999890383049900040) (lf 3326223) (lf 3326223))) (node (node (lf 35736342732817) (lf 126455380754476) (lf 855775193363628070) (lf 35736342732817)) (node (lf 55530236715075) (lf 1026937269984591936) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074083391570215076) (lf 1103473179177041956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 8559955859918876213260) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 1053928081825431563) (lf 8191093040436098662420) (lf 10000375941)) (node (lf 24741897609229) (lf 128658162139236) (lf 8191327254005001420868) (lf 24741897609229)) (node (lf 7449862223) (lf 9150611997831264501844) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074417) (lf 1103500668712976446) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 172051) (lf 125353386082376) (lf 747682205236772890) (lf 172051)) (node (lf 1387137825643986964) (lf 1116991671688036404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332425) (lf 138001863180296) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 882786895388639240) (lf 2007229) (lf 2007229))) (node (node (lf 1286173) (lf 8486322014807327686684) (lf 6272640672762163413028) (lf 1286173)) (node (lf 12685058221) (lf 981886979388473402) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195679) (lf 1130534358286712852) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 972874282441244680) (lf 3440925) (lf 3440925))) (node (node (lf 11208532131) (lf 12080627764) (lf 792726997603581994) (lf 11208532131)) (node (lf 1026937276964839556) (lf 1035951066443415616) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1908841) (lf 1130525563267301412) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 8560009903114404757516) (lf 3391829) (lf 3391829)))) (node (node (node (lf 352267) (lf 15436144742) (lf 792714902975676436) (lf 352267)) (node (lf 8707709976289488486564) (lf 8633913990591875072044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 9150593986731289870426) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 134703730999366) (lf 2056439) (lf 2056439))) (node (node (lf 10537312403) (lf 1080981567373705302) (lf 7969903251635556663322) (lf 10537312403)) (node (lf 4228325431) (lf 1035926878798266420) (lf 4228325431) (lf 4228325431)) (node (lf 16711885013) (lf 1103469879031496716) (lf 16711885013) (lf 16711885013)) (node (lf 991297) (lf 738678302235164680) (lf 991297) (lf 991297))) (node (node (lf 103914654638229) (lf 981870486714122268) (lf 7010591500505180471332) (lf 103914654638229)) (node (lf 105015911309471) (lf 8634040099078023069754) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101304993) (lf 134700509741082) (lf 15101304993) (lf 15101304993)) (node (lf 3162411) (lf 999903577189629960) (lf 3162411) (lf 3162411))) (node (node (lf 99517413499043) (lf 126456320278586) (lf 882802288686039088) (lf 99517413499043)) (node (lf 57729259986953) (lf 1117024657037197376) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355549880548) (lf 1103503965637296166) (lf 136355549880548) (lf 136355549880548)) (node (lf 3277151) (lf 8191102043237306908684) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 9518817198302440800260) (lf 3342703) (lf 8560172032700990390284) (lf 9518817198302440800260)) (node (lf 10847144912193109418018) (lf 15704342600) (lf 8781532985775163473976) (lf 10847144912193109418018)) (node (lf 1053954476615417994) (lf 1117015860944044104) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676941) (lf 1130507971886301232) (lf 15906676941) (lf 15906676941))) (node (node (lf 385041) (lf 1116991672695062580) (lf 1044916484390305812) (lf 385041)) (node (lf 11216124826914795126800) (lf 8634058105779951190060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406084) (lf 1117018060370149476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798647) (lf 1130534362850115672) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139157) (lf 1117021359777448042) (lf 7969759139746015428640) (lf 14564139157)) (node (lf 66524816023607) (lf 1008906378532094006) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 1103509461450686476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 972867685371379720) (lf 3326217) (lf 3326217))) (node (node (lf 778271) (lf 1053928083168247836) (lf 7231916401692590342182) (lf 778271)) (node (lf 6644359235) (lf 123151745351744) (lf 6644359235) (lf 6644359235)) (node (lf 1603338648727339076) (lf 1130507970812559392) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473723) (lf 1044957166320730120) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 112159246352395) (lf 6125039689778361270292) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 126458199326806) (lf 1044939574134489150) (lf 102815948431523)) (node (lf 14832738501) (lf 9150639015030982262860) (lf 14832738501) (lf 14832738501)) (node (lf 110620845065368920025317422) (lf 138001057890360) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 123154362794048) (lf 7969714100451206758426) (lf 2214731789)) (node (lf 12148170915) (lf 8264979113515059462196) (lf 12148170915) (lf 12148170915)) (node (lf 122060287959250) (lf 137999715434504) (lf 122060287959250) (lf 122060287959250)) (node (lf 1121531563521933528) (lf 909804095508938760) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85232590957989897410068490) (lf 774704902646890524) (lf 7453367399271520305184) (lf 85232590957989897410068490)) (node (lf 103916399648923) (lf 981884782781349942) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701911) (lf 1103483073708097556) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 828755793682972680) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884652048) (lf 100067638165556) (lf 882796791127900198) (lf 10625756950164884652048)) (node (lf 55531042086981) (lf 116556688949312) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 1103478676735262756) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 7010456379322219577356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 12080701492) (lf 7231871355800711905300) (lf 13221666949)) (node (lf 97318390292621) (lf 131957099724906) (lf 1044946171204288582) (lf 97318390292621)) (node (lf 16175079569) (lf 1080980467258097748) (lf 16175079569) (lf 16175079569)) (node (lf 16175177905) (lf 1130531062570352702) (lf 16175177905) (lf 16175177905))) (node (node (lf 679955) (lf 1026932874287022156) (lf 7010555466210603302938) (lf 679955)) (node (lf 99517816152213) (lf 8412670159695316156468) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438565960) (lf 138002265882632) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1126034063100707004) (lf 999880487445102600) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 18143888187405) (lf 8043618171436002656284) (lf 747687702794911780) (lf 18143888187405)) (node (lf 1564735) (lf 1053944574500143162) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973726) (lf 1130493676758532122) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178785) (lf 855785088431357960) (lf 3178785) (lf 3178785))) (node (node (lf 11476983971) (lf 116560447045686) (lf 7969876238833885413418) (lf 11476983971)) (node (lf 56630151028807) (lf 123153758814272) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642341) (lf 1130496976098770982) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539285) (lf 7231862344203410636812) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1400971) (lf 16644137080) (lf 8781442893991406600212) (lf 1400971)) (node (lf 8707709976289488437388) (lf 954857684640202796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 1035947769519194202) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 134705073340486) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283283) (lf 1035947770391609434) (lf 6272631663363885400096) (lf 117110136283283)) (node (lf 7986405415) (lf 1116991672091082804) (lf 7986405415) (lf 7986405415)) (node (lf 52232909840411) (lf 1103473177566429196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 828750296124751880) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 9150503880653881835548) (lf 855774093852000292) (lf 121506572181645)) (node (lf 12819284126) (lf 8634058113476532584506) (lf 12819284126) (lf 12819284126)) (node (lf 6913040483) (lf 1103500666297057306) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 909834881834975240) (lf 3309867) (lf 3309867))) (node (node (lf 125905692565637) (lf 13690830912) (lf 999895880608301104) (lf 125905692565637)) (node (lf 57730333745161) (lf 112158642372680) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545428901930) (lf 1130534359494672422) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375461) (lf 7969759128750899150860) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1044912086343794700) (lf 1335429)) (node (lf 1035927981061849222) (lf 117661435084876) (lf 1044936275599605816) (lf 1035927981061849222)) (node (lf 1679437) (lf 125352782102600) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 138000521019440) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 954865384644313146) (lf 8560199058696801173524) (lf 385055)) (node (lf 11879678096) (lf 9150611975841031946284) (lf 11879678096) (lf 11879678096)) (node (lf 9003002018649834291348) (lf 1080992561886003306) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130743) (lf 1130534363252768862) (lf 16712130743) (lf 16712130743))) (node (node (lf 118759605141652) (lf 94568469331996) (lf 7231916398394055458848) (lf 118759605141652)) (node (lf 16711622837) (lf 1080963973643763766) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 1103466581033435156) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 765703198936973320) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 98967589650476) (lf 7231952430489609371686) (lf 14966595743)) (node (lf 13624713411) (lf 8456306752) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 137999447277600) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277119) (lf 6272559594774731063308) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 9060728843) (lf 720657308937617428) (lf 2483101701)) (node (lf 837764100167843978) (lf 14362329174) (lf 8560262132181328658494) (lf 837764100167843978)) (node (lf 15906480269) (lf 8634040113371674230868) (lf 15906480269) (lf 15906480269)) (node (lf 131957436268774) (lf 1130525564609478712) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3288604689) (lf 131948912050187) (lf 6789140494130157486106) (lf 3288604689)) (node (lf 12282388627) (lf 981883680853590068) (lf 12282388627) (lf 12282388627)) (node (lf 135254830145746) (lf 138000118136840) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056427) (lf 1071933684510195720) (lf 2056427) (lf 2056427))) (node (node (lf 120407194820755) (lf 8855211860285916020764) (lf 8781532972581023940640) (lf 120407194820755)) (node (lf 9224227824150620029098) (lf 1035927978309894198) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451359) (lf 134700107087892) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293463) (lf 972870983906312200) (lf 3293463) (lf 3293463))) (node (node (lf 15100813471) (lf 116560312827956) (lf 8560172046994641551398) (lf 15100813471)) (node (lf 125908377247941) (lf 1117010363385823296) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 1130507971080994852) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 6125039685380314759180) (lf 3244363) (lf 3244363)))) (node (node (node (lf 145136608681988) (lf 524299) (lf 8560036929110215540756) (lf 145136608681988)) (node (lf 103915460059277) (lf 16644030584) (lf 1044957166320730182) (lf 103915460059277)) (node (lf 16107962512) (lf 981902374967394390) (lf 16107962512) (lf 16107962512)) (node (lf 811059) (lf 1130514570298343492) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1053958868151468043) (lf 7231952423892539605018) (lf 12013756563)) (node (lf 103915996881045) (lf 8265123228703135580212) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509781) (lf 138003608223752) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826438225983) (lf 747682203089190920) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223397525) (lf 918820090991345692) (lf 7010528450110397169700) (lf 88521223397525)) (node (lf 35738356211759) (lf 1053944574500208698) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 1130496975293464602) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 972878680487821320) (lf 3178789) (lf 3178789))) (node (node (lf 15235113123) (lf 125356540198966) (lf 828759093157494832) (lf 15235113123)) (node (lf 12027736550504451858498) (lf 125352782102592) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132506789404901) (lf 1130507971215212582) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277145) (lf 8781388846397831544844) (lf 3277145) (lf 3277145)))) (node (node (node (lf 80999653353768227677749252) (lf 94567060209708) (lf 7231979442191768993812) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1116987273641459756) (lf 7449485359) (lf 7449485359)) (node (lf 48933972369429) (lf 8486529217773582450784) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 134706147213382) (lf 1859763) (lf 1859763))) (node (node (lf 14295408773) (lf 119856096591962) (lf 738678304516898848) (lf 14295408773)) (node (lf 105015777091751) (lf 7896044233139708969014) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 1130500272888872972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 909815090625380360) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615939724) (lf 9150548916650155622428) (lf 8191237164420267802660) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 9150593969139103825978) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 1130534358689366042) (lf 15772459235) (lf 15772459235)) (node (lf 3260721) (lf 1071964470836232200) (lf 3260721) (lf 3260721))) (node (node (lf 1026915284114751620) (lf 15033172032) (lf 8560262124484747264048) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 1053958868151468104) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224444023324234498250) (lf 1130507971483648042) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3506533) (lf 7969786150348663422988) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 8191183108030599725068) (lf 548869)) (node (lf 30239724199971) (lf 16643981376) (lf 8191210153817619808312) (lf 30239724199971)) (node (lf 99740291179273090748661770) (lf 1117010363385823304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177963) (lf 1130514568553513002) (lf 16175177963) (lf 16175177963))) (node (node (lf 112711552966797) (lf 1053936879865249836) (lf 7969876226739257507860) (lf 112711552966797)) (node (lf 7449468967) (lf 8265060173910305767468) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 9150639026026098540640) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007253) (lf 1103509465611436106) (lf 2007253) (lf 2007253))) (node (node (lf 5838921747) (lf 1117015861950873696) (lf 7010510433512864399392) (lf 5838921747)) (node (lf 1107989974287311026) (lf 8633913996089433210934) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245066907) (lf 134699570216972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 747687700647411720) (lf 3318163) (lf 3318163))) (node (node (lf 270367) (lf 8855446047466539712540) (lf 8191264186018032074788) (lf 270367)) (node (lf 4362543137) (lf 9150639005135377612858) (lf 4362543137) (lf 4362543137)) (node (lf 15504007331) (lf 1103475377931894816) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 130849266253832) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3449251) (lf 6125012668180596998164) (lf 1597575)) (node (lf 58827026571307) (lf 123159530176596) (lf 8781623057767711047736) (lf 58827026571307)) (node (lf 13758980293) (lf 954875279644983372) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574799) (lf 1130525564072607792) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187975) (lf 1053944574500093963) (lf 8560289130689348747284) (lf 1187975)) (node (lf 1466419) (lf 1116987274044571692) (lf 1466419) (lf 1466419)) (node (lf 5973401671) (lf 134700106678280) (lf 5973401671) (lf 5973401671)) (node (lf 2039929) (lf 738667307118723080) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397651) (lf 116558702215196) (lf 7231952427191074488352) (lf 32437539397651)) (node (lf 1414164371814629418) (lf 918834387998048310) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 1130493676355878932) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 91264163037192) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 117659287601196) (lf 8560118003799113007142) (lf 1318945)) (node (lf 1017928978064244931) (lf 1117004865827602496) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 128108474179749) (lf 1103509462792863776) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457347) (lf 7453151215494289850380) (lf 3457347) (lf 3457347)))) (node (node (node (lf 2483200005) (lf 954848891969896476) (lf 8781370836397368541204) (lf 2483200005)) (node (lf 1417261) (lf 126458870415456) (lf 1044942872669372484) (lf 1417261)) (node (lf 7449731147) (lf 8855446078252865290324) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913457) (lf 1130511271360757822) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1319057) (lf 112159246352456) (lf 6789149501329412243482) (lf 1319057)) (node (lf 31339638464533) (lf 1116991671687970868) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348809) (lf 134702925594632) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056381) (lf 792714901499052040) (lf 2056381) (lf 2056381))) (node (node (lf 8043618172539944263818) (lf 8264952078723155656732) (lf 7969903254934091546656) (lf 8043618172539944263818)) (node (lf 12685107381) (lf 918836583665762362) (lf 12685107381) (lf 12685107381)) (node (lf 105785658228184424395685918) (lf 1130525562193559572) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277083) (lf 882802288551657480) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 128654940913716) (lf 8781559997477323096102) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1117012562409111616) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108013067185963174) (lf 1103492970386636836) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490125) (lf 7453205258689818394636) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138699) (lf 14630838362) (lf 8560054943508725055508) (lf 1138699)) (node (lf 103915460010125) (lf 837764092986343468) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 1035945570495938646) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 1103509465208782916) (lf 2007267) (lf 2007267))) (node (node (lf 10182836931262867980292) (lf 1008923973335646294) (lf 882790194058133530) (lf 10182836931262867980292)) (node (lf 9002857885867424645268) (lf 9150593965840568942644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885015) (lf 1103463281961631756) (lf 16711885015) (lf 16711885015)) (node (lf 1040449) (lf 909811792090447880) (lf 1040449) (lf 1040449))) (node (node (lf 121506572230805) (lf 1053928081825726492) (lf 7231916400593078714404) (lf 121506572230805)) (node (lf 96114251527134608856825886) (lf 8633995063081749282874) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025179297) (lf 1130507970409906202) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 104458302767112) (lf 3260711) (lf 3260711))) (node (node (lf 10773132750418740527108) (lf 12482773050) (lf 7453340386469849055280) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 1080992560946430016) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582820) (lf 1130514568285077542) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490139) (lf 747674508655378444) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 882782497476739084) (lf 286739)) (node (lf 1324114368627269666) (lf 15033172040) (lf 7969876246530466807864) (lf 1324114368627269666)) (node (lf 129207314784459) (lf 119855223881800) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177957) (lf 1103509463463952426) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046286980976582794) (lf 98960341893131) (lf 909808493555925012) (lf 7527046286980976582794)) (node (lf 62125695672337) (lf 954857687458938924) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510599237829) (lf 9150639028225121796196) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800663) (lf 1103503968992739416) (lf 8523800663) (lf 8523800663))) (node (node (lf 1252047979033116690) (lf 126452897923174) (lf 8560036935707285307424) (lf 1252047979033116690)) (node (lf 1515577) (lf 954863182198341686) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1103500665357533196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 882795691481792520) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 8855464061865049227292) (lf 6789167522324991524902) (lf 4228112411)) (node (lf 5033730115) (lf 112155286896704) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1103483074513403936) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 999917870841004040) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3359103) (lf 693635711173345300) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 119861129461846) (lf 8560172060188781084734) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 8634103159368411021388) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324303) (lf 1103486374658949176) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 86871083401350) (lf 9060286528) (lf 7010483408616565243930) (lf 86871083401350)) (node (lf 3959873587) (lf 8264961099116549947444) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 134700912082952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456441) (lf 828739301008310280) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85231410240267290920763402) (lf 136349911810076) (lf 7969849211738563002400) (lf 85231410240267290920763402)) (node (lf 105016045559979) (lf 8265123229802647207990) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 1130496974890811412) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 1044926379994693640) (lf 3178773) (lf 3178773))) (node (node (lf 53328528777233) (lf 128654404042796) (lf 7969849215037097885734) (lf 53328528777233)) (node (lf 46734412161093) (lf 1053958868151468096) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 1130494776941264932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227975) (lf 8781316788803793485836) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 1080949681536499740) (lf 6272640663966070390804) (lf 11074117765)) (node (lf 26941055082509) (lf 136354743648356) (lf 8560262135479863541828) (lf 26941055082509)) (node (lf 16175079629) (lf 1026937271729553492) (lf 16175079629) (lf 16175079629)) (node (lf 16175194289) (lf 1130522266477199422) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812111379) (lf 9060728904) (lf 7969741122048971030554) (lf 1812111379)) (node (lf 1387139475112755220) (lf 7822338320538517733428) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526963769429) (lf 16442245128) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 81368558239752) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236565) (lf 819740902544556060) (lf 6494001601647080685604) (lf 18143888236565)) (node (lf 12685058205) (lf 1008908577555349562) (lf 12685058205) (lf 12685058205)) (node (lf 123710025162911) (lf 1103469879971020826) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473693) (lf 999895880608120840) (lf 3473693) (lf 3473693))) (node (node (lf 11476967587) (lf 102266795671606) (lf 7969786166841337839658) (lf 11476967587)) (node (lf 47833655337027) (lf 1053965465221333056) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498697) (lf 1103509463061299236) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 6493992581253686394892) (lf 3424597) (lf 3424597)))) (node (node (node (lf 614411) (lf 15704580202) (lf 7453277320681902964756) (lf 614411)) (node (lf 8707655931444491223180) (lf 837764097147093036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 1008926171754922074) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 138002265882694) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 1117010364392734806) (lf 8191327230915257237530) (lf 12147925139)) (node (lf 3825655847) (lf 9150639001836842729524) (lf 3825655847) (lf 3825655847)) (node (lf 16711950553) (lf 1130491476795719692) (lf 16711950553) (lf 16711950553)) (node (lf 925793) (lf 747685501624123400) (lf 925793) (lf 925793))) (node (node (lf 103914654638221) (lf 1053928081825792028) (lf 7231952429390097743908) (lf 103914654638221)) (node (lf 105015844192414) (lf 963872583295090746) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101272225) (lf 137999044624410) (lf 15101272225) (lf 15101272225)) (node (lf 3195179) (lf 1044939574134423560) (lf 3195179) (lf 3195179))) (node (node (lf 125905692565667) (lf 131953878499386) (lf 7969876242132420296752) (lf 125905692565667)) (node (lf 57730333745221) (lf 131949851967552) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 1130525563401519142) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 8560036924712169029644) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 909804095509413900) (lf 1106053)) (node (lf 127005875298467) (lf 16643981384) (lf 909828284765225016) (lf 127005875298467)) (node (lf 1053962173263995018) (lf 123153758814280) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 15906676909) (lf 1103489672657010736) (lf 15906676909) (lf 15906676909))) (node (node (lf 647185) (lf 98965107228724) (lf 1071938082557181972) (lf 647185)) (node (lf 91882494649641645491191824) (lf 9150593961442522431532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406036) (lf 1080990362862747750) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 1103509466953613406) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139169) (lf 131950456062064) (lf 8560054950105794822176) (lf 14564139169)) (node (lf 66524816023605) (lf 1026920777310011446) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305051) (lf 1130531059214909452) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 999889283538255880) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 9150666010240467468316) (lf 792724798580326438) (lf 6375858207)) (node (lf 5570650179) (lf 125351037042752) (lf 5570650179) (lf 5570650179)) (node (lf 1603338648727339044) (lf 1103489671583268896) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506491) (lf 1071984262045827080) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 116557292929035) (lf 6272613642368306118676) (lf 1089541)) (node (lf 129204227498147) (lf 128657222615126) (lf 1071961172301365310) (lf 129204227498147)) (node (lf 15906480325) (lf 1053954471447314508) (lf 15906480325) (lf 15906480325)) (node (lf 110621361578709332567638062) (lf 1130514569493037112) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288473613) (lf 126452897726528) (lf 8560009910810986151962) (lf 3288473613)) (node (lf 12148170899) (lf 98960878862388) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568621101266) (lf 134701314785288) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1121531563521933496) (lf 972854491231649800) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120407194837147) (lf 8043555121041219354652) (lf 7969876233336327274528) (lf 120407194837147)) (node (lf 103916399583387) (lf 8486511180285328752694) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001951) (lf 1103486372243030036) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 855777391849848840) (lf 3211543) (lf 3211543))) (node (node (lf 87046201075363972919820304) (lf 12080119860) (lf 7453367402570055188518) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 1008923970718318656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1130500274499485732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408201) (lf 693631313126834188) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221798021) (lf 12214919222) (lf 747678906701889556) (lf 13221798021)) (node (lf 103915460059301) (lf 136355146301546) (lf 999917870841004102) (lf 103915460059301)) (node (lf 16107962572) (lf 1117009264277127252) (lf 16107962572) (lf 16107962572)) (node (lf 16175145137) (lf 1130534361105285182) (lf 16175145137) (lf 16175145137))) (node (node (lf 10403094675) (lf 963886877550231636) (lf 792718201510559770) (lf 10403094675)) (node (lf 103916265447589) (lf 8634031088580233429044) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900407449987498068) (lf 134704670638088) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8523735135) (lf 1044916484389896200) (lf 8523735135) (lf 8523735135))) (node (node (lf 1279039888305635348) (lf 8633913981795782049820) (lf 7969741127546529169444) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 1080966172667019322) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269373598) (lf 1103473178505953306) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211553) (lf 882806686598234120) (lf 3211553) (lf 3211553))) (node (node (lf 12013854883) (lf 117659958689846) (lf 972870983906541610) (lf 12013854883)) (node (lf 56630687899719) (lf 1053967664244621376) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 1130500274633703462) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408215) (lf 738667309400621068) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1663115) (lf 1032203) (lf 828743699994705940) (lf 1663115)) (node (lf 3288719403) (lf 1008900880973955116) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1053962168028708954) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 138003608223814) (lf 2056403) (lf 2056403))) (node (node (lf 12147990677) (lf 1053962168901124186) (lf 6493992592248802672672) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 837769590544482358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224275530) (lf 1130494775330652172) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3187075) (lf 855771894291628040) (lf 3187075) (lf 3187075))) (node (node (lf 6936696433977169445004) (lf 918820094346887196) (lf 7969849213937586257956) (lf 6936696433977169445004)) (node (lf 105015844192414) (lf 8855419042361449857082) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181475939) (lf 1130525562596212762) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 972885277557686280) (lf 3178801) (lf 3178801))) (node (node (lf 125906229436549) (lf 14227767360) (lf 1044931877553094704) (lf 125906229436549)) (node (lf 12101532535098123534404) (lf 963886874261880904) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1630361895557480490) (lf 1130500274902138922) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391845) (lf 7010555458514021908492) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 7969903243938975268876) (lf 1597573)) (node (lf 126456052375686) (lf 123158993305676) (lf 1071957873766481976) (lf 126456052375686)) (node (lf 42336231399437) (lf 131949851967560) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 1103492971191943216) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 963872583899070522) (lf 8781559987581718446100) (lf 647199)) (node (lf 16107577516) (lf 1026915281496997932) (lf 16107577516) (lf 16107577516)) (node (lf 1761367) (lf 1117021358905032810) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1103512766159634536) (lf 16577781975) (lf 16577781975))) (node (node (lf 14497022100) (lf 98966515908636) (lf 792721500045443104) (lf 14497022100)) (node (lf 136351858475188) (lf 1116992771199598646) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101305045) (lf 1130488178797658132) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 792724797103849480) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 100067101294636) (lf 828753595599355942) (lf 12819095707)) (node (lf 14161584323) (lf 954875276826345536) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425509) (lf 1130514567882424352) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309887) (lf 6493920523659648335884) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 10470088732) (lf 7453205263087864905748) (lf 4630585349)) (node (lf 1053936882281627786) (lf 123159932829786) (lf 8560289153779092930622) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 8855401042256591503444) (lf 130305886822541) (lf 130305886822541)) (node (lf 16108085482) (lf 1103509464403476536) (lf 16108085482) (lf 16108085482))) (node (node (lf 10805715085) (lf 136348502523968) (lf 7010501423015074758682) (lf 10805715085)) (node (lf 12550824099) (lf 1008905279020466228) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 134701985955848) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 693635708220506120) (lf 2056411) (lf 2056411))) (node (node (lf 120409073901723) (lf 9150359765465805717532) (lf 909815090625691680) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 1053942376819408950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418639) (lf 1103492969312894996) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 1044928579017981960) (lf 3326231) (lf 3326231))) (node (node (lf 10805813393) (lf 117659824472116) (lf 8781532975879558823974) (lf 10805813393)) (node (lf 125907840311429) (lf 117656200593472) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214755541699262988326) (lf 1103489671851704356) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293515) (lf 6493974566855176880140) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188989885118226436) (lf 1105992) (lf 8781397857995132813332) (lf 1188989885118226436)) (node (lf 103915728511141) (lf 810742495222071340) (lf 1071984262045827142) (lf 103915728511141)) (node (lf 1728595) (lf 8634085150467459645526) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 1103500669115629636) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1080980467862077524) (lf 828746998529589274) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 9150566944242804670516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043093) (lf 134705744510984) (lf 136903762043093) (lf 136903762043093)) (node (lf 14093884494345342271550) (lf 792718200033984520) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88521223397517) (lf 954848888547180572) (lf 765702101304426532) (lf 88521223397517)) (node (lf 69823350956087) (lf 1080966172667084858) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 1130500273828397082) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 999900278654697480) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 126456051843126) (lf 7969822198936891752496) (lf 8338730055520019054755)) (node (lf 12027736550504854519879) (lf 1053968763756265536) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136904835916005) (lf 1103489671985922086) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342681) (lf 6494001588452941152268) (lf 3342681) (lf 3342681)))) (node (node (node (lf 81000833945388945089052676) (lf 954857688062918700) (lf 855765297758978068) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 94566456229932) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 8634103170363527299168) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 138004682096710) (lf 1728691) (lf 1728691))) (node (node (lf 14295670933) (lf 1026943869403299936) (lf 7969732118148251156512) (lf 14295670933)) (node (lf 135802505339063) (lf 8043618185729653817398) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350171) (lf 1103483073171226636) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 972865486348091400) (lf 3252619) (lf 3252619))) (node (node (lf 8117414155484147122316) (lf 963856090620674076) (lf 972867685371658276) (lf 8117414155484147122316)) (node (lf 4362592305) (lf 1008908579568877626) (lf 4362592305) (lf 4362592305)) (node (lf 15369789635) (lf 1103472079396962336) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 111055641034760) (lf 3309873) (lf 3309873))) (node (node (lf 1026919682161262724) (lf 15301640256) (lf 8781623053369664536624) (lf 1026919682161262724)) (node (lf 50032947060803) (lf 1117009263874179144) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444023324234498218) (lf 1103489672254357546) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3539301) (lf 8191147079233580695564) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 155659) (lf 3457387) (lf 8560117989505461846028) (lf 155659)) (node (lf 56628540137507) (lf 1032256) (lf 8560145035292481929272) (lf 56628540137507)) (node (lf 99740291233317385788735498) (lf 117656200593480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 1103500667370799146) (lf 15906726117) (lf 15906726117))) (node (node (lf 6346382602072256233604) (lf 1080958477629521964) (lf 8191237155624174780436) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 8412634126500250615852) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 1053965466563592288) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007221) (lf 1130531063375659082) (lf 2007221) (lf 2007221))) (node (node (lf 152835740385298) (lf 123154363039840) (lf 7231871362397781671968) (lf 152835740385298)) (node (lf 1107986675685277862) (lf 9150422830154240180278) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610245001371) (lf 137998105100300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 765702099425329160) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 9150593952646429409308) (lf 8191327236412815376420) (lf 4228128799)) (node (lf 11806208975238511067168) (lf 1053944575842664506) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15772442819) (lf 1130496975696117792) (lf 15772442819) (lf 15772442819)) (node (lf 3506485) (lf 972888576092618760) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3187075) (lf 6493947549655459119124) (lf 1204363)) (node (lf 58827831877675) (lf 125358553464916) (lf 8781695115361749106744) (lf 58827831877675)) (node (lf 14832738507) (lf 8412724216084984234060) (lf 14832738507) (lf 14832738507)) (node (lf 69826438324327) (lf 1103509463866605616) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302673) (lf 1080966174210916410) (lf 8781695095570539806740) (lf 1302673)) (node (lf 3691421747) (lf 819754092523339828) (lf 3691421747) (lf 3691421747)) (node (lf 6376054867) (lf 137998641561608) (lf 6376054867) (lf 6376054867)) (node (lf 8121032793) (lf 747674506507681800) (lf 8121032793) (lf 8121032793))) (node (node (lf 50029725442067) (lf 117658213859356) (lf 828750297064472608) (lf 50029725442067)) (node (lf 1414164371814629402) (lf 954863185017077814) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832738461) (lf 1103473178103300116) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 909818389160312840) (lf 3260687) (lf 3260687))) (node (node (lf 35736342749213) (lf 119858310889516) (lf 8781478932684030279718) (lf 35736342749213)) (node (lf 1613893) (lf 112158642372672) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 1130531060557086752) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 7969660049559096819724) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 963856091224653852) (lf 7010501419716539875348) (lf 4630683653)) (node (lf 26941055131685) (lf 136354475212896) (lf 1071964470836248644) (lf 26941055131685)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 7584210993) (lf 138001460543550) (lf 7584210993) (lf 7584210993))) (node (node (lf 1450129) (lf 117656804573256) (lf 7010510430214329516058) (lf 1450129)) (node (lf 1387139475112869924) (lf 98964502741044) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526963769431) (lf 138001460477960) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 828743699054886920) (lf 2007277) (lf 2007277))) (node (node (lf 8043618171440365453450) (lf 810733703289798684) (lf 8560262115688654241824) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 954865381221597242) (lf 12685107373) (lf 12685107373)) (node (lf 105785658223678075989245982) (lf 1103509461987557396) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 96761721257992) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 131953475846196) (lf 8191327237512327004198) (lf 2885984291)) (node (lf 1026937276495052932) (lf 119855223881792) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365787996326) (lf 1130514568150859812) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539277) (lf 7969714092754625363980) (lf 3539277) (lf 3539277)))) (node (node (node (lf 106507) (lf 15033491552) (lf 7010555462912068419604) (lf 106507)) (node (lf 130303739076749) (lf 837764093523214380) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1080981566769725526) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 1103512763743715396) (lf 2007251) (lf 2007251))) (node (node (lf 10182981046450943836164) (lf 1035945571099918422) (lf 909811792090808346) (lf 10182981046450943836164)) (node (lf 1499191) (lf 1008905281033994292) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 1130484879725854732) (lf 136904298930389) (lf 136904298930389)) (node (lf 991345) (lf 972862187813158920) (lf 991345) (lf 991345))) (node (node (lf 103914386186381) (lf 1116978477548437532) (lf 792723699068698660) (lf 103914386186381)) (node (lf 96114251527134608588390430) (lf 954865384040333370) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321377) (lf 1103489671180615706) (lf 15101321377) (lf 15101321377)) (node (lf 3309863) (lf 909831583300042760) (lf 3309863) (lf 3309863))) (node (node (lf 10773348923200854310916) (lf 119859250413626) (lf 7969849220534656024624) (lf 10773348923200854310916)) (node (lf 57730333745223) (lf 1117021358502264896) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093924) (lf 1103500667102363686) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539291) (lf 7453232280287582666764) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 7969876222341210996748) (lf 548883)) (node (lf 1324114369164140578) (lf 15301640264) (lf 8191237175415384080440) (lf 1324114369164140578)) (node (lf 129207314768067) (lf 1026943867054456904) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177933) (lf 1130531061228175402) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980775231620) (lf 1026919677798285323) (lf 972858889278636052) (lf 7527046286980775231620)) (node (lf 62126769446929) (lf 8412679162496524402732) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307415701) (lf 1053967665586847844) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 1130525566756962392) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458901) (lf 126452293746699) (lf 6789167519026456641568) (lf 12416458901)) (node (lf 35737953558581) (lf 963870381587300406) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 1103503963892465676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 90164651393032) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 1026906485403975708) (lf 8781415882289246978086) (lf 6375596059)) (node (lf 5033746499) (lf 116553870278720) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264549) (lf 1130504672277626912) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359035) (lf 1044953867785797640) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3383707) (lf 7969687075554907602964) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 123159664394326) (lf 972881979022819390) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 1103489673193881656) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187857) (lf 116557292929088) (lf 7231844337501482516506) (lf 1187857)) (node (lf 3691405347) (lf 819754096684089396) (lf 3691405347) (lf 3691405347)) (node (lf 135804653084887) (lf 137999446966280) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905775325369) (lf 882782497342062600) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590831888008332066826) (lf 10470015004) (lf 8560145022098342395936) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 8634058111277509328950) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 1103478675661520916) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 1071947978161569800) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 136350985551916) (lf 8560145025396877279270) (lf 53330676293661)) (node (lf 55530505183301) (lf 1080980466318344256) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1103475378200330276) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 6051225687487578062860) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 1116978478555529244) (lf 6494001592850987663380) (lf 13221601413)) (node (lf 97318390292645) (lf 15301853284) (lf 8560289157077627813956) (lf 97318390292645)) (node (lf 15101173905) (lf 1053958869493825620) (lf 15101173905) (lf 15101173905)) (node (lf 16175177961) (lf 1130525565012131902) (lf 16175177961) (lf 16175177961))) (node (node (lf 221203) (lf 9329164360) (lf 765696603746287642) (lf 221203)) (node (lf 101716973740197) (lf 918833288486420532) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865737) (lf 16844898312) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941693) (lf 909808493555515400) (lf 1941693) (lf 1941693))) (node (node (lf 18143888236557) (lf 837755296893321244) (lf 6789149506826970382372) (lf 18143888236557)) (node (lf 12684992669) (lf 1026922976333267002) (lf 12684992669) (lf 12684992669)) (node (lf 122610245099679) (lf 1130491477735243802) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490077) (lf 1044931877552914440) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 12214337590) (lf 828755794622611498) (lf 12013838499)) (node (lf 56629748359235) (lf 1080987063388209216) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454243913) (lf 1103512761596231716) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473749) (lf 6789140486433576091660) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1155211) (lf 16107233392) (lf 7969786154746709934100) (lf 1155211)) (node (lf 8707709976289488486540) (lf 94562832351276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 8634112174264247173210) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 134704670638150) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 1008926172358901850) (lf 8560262112390119358490) (lf 14295408787)) (node (lf 3691405351) (lf 1053941277307781172) (lf 3691405351) (lf 3691405351)) (node (lf 1117015867454570708) (lf 1103472078054785036) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 925761) (lf 765699900402040840) (lf 925761) (lf 925761))) (node (node (lf 121506840682637) (lf 1116978477548503068) (lf 828752496087728164) (lf 121506840682637)) (node (lf 12819316918) (lf 8265123232001670463546) (lf 12819316918) (lf 12819316918)) (node (lf 1013431976714764448) (lf 1103492969715548186) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244331) (lf 1071961172301299720) (lf 3244331) (lf 3244331))) (node (node (lf 125906229436579) (lf 12483280954) (lf 8191237171017337569328) (lf 125906229436579)) (node (lf 48933166948361) (lf 136347898544192) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 1103509463195516966) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 8781397853597086302220) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 972854491232124940) (lf 1138821)) (node (lf 100066766635142) (lf 1032264) (lf 972878680487936056) (lf 100066766635142)) (node (lf 8634058123378647646346) (lf 1053967664244621384) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906480301) (lf 1130511270421233712) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 100064618348598) (lf 7969903248337021779988) (lf 385035)) (node (lf 11216124835161333678096) (lf 1008900882987483180) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9002984002601856041108) (lf 1117019159881777254) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130791) (lf 1130531064717836382) (lf 16712130791) (lf 16712130791))) (node (node (lf 12349341844) (lf 131949851967499) (lf 6789194540624220913696) (lf 12349341844)) (node (lf 12416639157) (lf 1035927976698970166) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 1103512759985618956) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 1044925280483049480) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 1080949680932519964) (lf 7969786164642314584102) (lf 10805829787)) (node (lf 6644392003) (lf 131948912115776) (lf 6644392003) (lf 6644392003)) (node (lf 13134550210374361710628) (lf 1130511269347491872) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522875) (lf 5903624713299868942348) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 117656804573195) (lf 6493974571253223391252) (lf 872488965)) (node (lf 129205167038635) (lf 131955757547606) (lf 7969903271426765963326) (lf 129205167038635)) (node (lf 13758931085) (lf 1117004866230616140) (lf 13758931085) (lf 13758931085)) (node (lf 110621361578709332299202606) (lf 1103500668310323256) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214731785) (lf 128651921014848) (lf 6125057707475405668378) (lf 2214731785)) (node (lf 12550856883) (lf 918833285130879028) (lf 12550856883) (lf 12550856883)) (node (lf 135254427492562) (lf 137999849668616) (lf 135254427492562) (lf 135254427492562)) (node (lf 1121531563521802424) (lf 999876089398525960) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102814874558611) (lf 8412490002516081475612) (lf 8191237162221244547104) (lf 102814874558611)) (node (lf 105015911211163) (lf 1008906380545622070) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 1130507970007253012) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 93463186325512) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516225552) (lf 12080185396) (lf 7969876236634862157862) (lf 10625756967207516225552)) (node (lf 125907840311491) (lf 1035945568885194816) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 1103483074781839396) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 7969687071156861091852) (lf 3162443) (lf 3162443)))) (node (node (node (lf 882795696851353733) (lf 12483354682) (lf 7453232284685629177876) (lf 882795696851353733)) (node (lf 95119232770189) (lf 15704506474) (lf 1044953867785797702) (lf 95119232770189)) (node (lf 15034056848) (lf 8634058128869695373398) (lf 15034056848) (lf 15034056848)) (node (lf 1085498367919587504) (lf 134703328313412) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 981901276059746388) (lf 7453277323980437848090) (lf 12013707411)) (node (lf 103916265447573) (lf 9150539922645040398388) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900407449987498056) (lf 138003205521416) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8523735103) (lf 1071938082556772360) (lf 8523735103) (lf 8523735103))) (node (node (lf 1279039888305635340) (lf 837755301054070812) (lf 6494019616045590200356) (lf 1279039888305635340)) (node (lf 35738356244527) (lf 1116994970222854202) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269340830) (lf 1130494776270176282) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244321) (lf 101159767834632) (lf 3244321) (lf 3244321))) (node (node (lf 15235080355) (lf 119858981978166) (lf 7010591507102250238000) (lf 15235080355)) (node (lf 12027664488512367419458) (lf 1080989262411497536) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 66527500738633) (lf 1103483074916057126) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490135) (lf 7969732107153134878732) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1155085) (lf 837764097751072812) (lf 7969822183543728963604) (lf 1155085)) (node (lf 3288719399) (lf 1026915279751872556) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1080983765792981082) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 134705744511046) (lf 2056371) (lf 2056371))) (node (node (lf 14295474325) (lf 1117012563415990362) (lf 6789140497428692369440) (lf 14295474325)) (node (lf 105015777091763) (lf 837769591081353270) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224275482) (lf 1130496974353940492) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 882793492458504200) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 954848891365916700) (lf 882795691616272420) (lf 8117288054694580748428)) (node (lf 35738356228145) (lf 981886981804605498) (lf 35738356228145) (lf 35738356228145)) (node (lf 7181492323) (lf 1103509462390210586) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 999906875724562440) (lf 3211569) (lf 3211569))) (node (node (lf 810742502000967812) (lf 14362001472) (lf 1071953475719970864) (lf 810742502000967812)) (node (lf 99135754527523827993837576) (lf 1008922871206674504) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13355938164155175485482) (lf 1103483075184492586) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424613) (lf 7231916387398939181068) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 8191327223218675843084) (lf 1138823)) (node (lf 1035927981061849222) (lf 125358016593996) (lf 8560199078488010473528) (lf 1035927981061849222)) (node (lf 182524098199620) (lf 136347898544200) (lf 182524098199620) (lf 182524098199620)) (node (lf 69826572574827) (lf 1130514568956166192) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647215) (lf 981886982677020730) (lf 8191327227616722354196) (lf 647215)) (node (lf 131953275011216) (lf 9150620983040286703660) (lf 131953275011216) (lf 131953275011216)) (node (lf 5973401683) (lf 1117024657439916144) (lf 5973401683) (lf 5973401683)) (node (lf 16577781943) (lf 666609712007053320) (lf 16577781943) (lf 16577781943))) (node (node (lf 14497022112) (lf 100066027552796) (lf 7969786161343779700768) (lf 14497022112)) (node (lf 1531963) (lf 100064014368822) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 1103469879568367636) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 828753594659684360) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 11543248940) (lf 7453313359374526644262) (lf 14966579355)) (node (lf 15235326147) (lf 1008918473160097856) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 1103500666699710496) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 810733698323546123) (lf 7969714097152671875092) (lf 1409392645)) (node (lf 1053944578930204810) (lf 128657491050586) (lf 8781695118660283990078) (lf 1053944578930204810)) (node (lf 8707854107422429315212) (lf 9150548947436481200212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16108085478) (lf 1130531062167699512) (lf 16108085478) (lf 16108085478))) (node (node (lf 11879456909) (lf 9060728896) (lf 738675005982015514) (lf 11879456909)) (node (lf 12550824083) (lf 1026919677798383668) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 138000520839176) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 720657306387382280) (lf 2056379) (lf 2056379))) (node (node (lf 120409073868947) (lf 774704906270769180) (lf 972865486348402720) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 1080963974583681078) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418591) (lf 1130514567077117972) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 1071950177184858120) (lf 3162395) (lf 3162395))) (node (node (lf 15100813469) (lf 123157382692916) (lf 972868784883286054) (lf 15100813469)) (node (lf 125908377182341) (lf 1008926169741606976) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777063) (lf 1130511269615927332) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 6789122472035066576908) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1188989885118226436) (lf 13691314252) (lf 6494019607249497178132) (lf 1188989885118226436)) (node (lf 97318390243469) (lf 7822230229749414133804) (lf 8191327257303536304202) (lf 97318390243469)) (node (lf 5839167571) (lf 8855446079352376918102) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 1130522266879852612) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 945853788618653843) (lf 1117009264881107028) (lf 7969822186842263846938) (lf 945853788618653843)) (node (lf 9002857885867424759956) (lf 8412724202890844700724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 138004279394312) (lf 14564384981) (lf 14564384981)) (node (lf 1040505) (lf 828746997589819400) (lf 1040505) (lf 1040505))) (node (node (lf 103914654638235) (lf 981870486714056732) (lf 7969759141945038684196) (lf 103914654638235)) (node (lf 34638576148527) (lf 1116994970222919738) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338081) (lf 1103483074110750746) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 1044936275599491080) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 128655075131446) (lf 8191183127821809025072) (lf 1351717)) (node (lf 12027736550504854511682) (lf 1080990361923141696) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803303) (lf 1130511269750145062) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359067) (lf 6789149493632830849036) (lf 3359067) (lf 3359067)))) (node (node (node (lf 81000834017446539126980612) (lf 963864887317676076) (lf 7969849205141493235732) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 918828887084433452) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 9150612004428334268512) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 1130522267282505802) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626117) (lf 1026943867054456843) (lf 8560027928508030550048) (lf 99516339626117)) (node (lf 135802102669479) (lf 8264979114614571089974) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 1103486371706159116) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 999887084514967560) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615890572) (lf 9150566931048665137180) (lf 999889283538534436) (lf 8117414157133615890572)) (node (lf 4362592289) (lf 1026922978078392378) (lf 4362592289) (lf 4362592289)) (node (lf 15369789603) (lf 1130493677161185312) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 118753161953288) (lf 3375413) (lf 3375413))) (node (node (lf 8412526040113556504708) (lf 15435874368) (lf 7231979461982978293816) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 116556688949320) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234301610) (lf 1130511270018580522) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359079) (lf 8560081960708442816524) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p35490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112c0504dbf850201bc35e86bb05220e0437c93051c692a4e0cc819d0342060435f8df51ab6382c6c3827b00d2033c22580bb1497028439286fd0e6e4cfc1b74a1380b2271617d82168eb7203c3a246f9850201ac35e86bb088a17bc549822f0eda1be439180a10176353c2798da284571b14360806f044a09ac11186770cc64b5c17d821505ba0b144e2875b25c201bc01886bd0d761064016931b044a356c0c5801b00b2021c056814b0342066411549c5858a006c03786c10d7619cc33189c50182022c21b8a130b5627ac0f08a4a93d736fc65983e51b851d6e35f822713de189c4f542c58d7626b44d88627135508ae6c38df51ab6382c70280bb04f601a4067844b2671089635f86bb0eb5088e36286c10d7e1aec111822b00de4d0c11282c504d61d6e0e98242858b1afc1b78223048a08ac9a18dd104a638440e38225268e390417393231b5206149a581070e661bd43ad82c50e6a1be437b806b00de4d3c9a8803b19c54d4635e86bb03ce004c2c68389082e3a2c1c683c51cd10b1601a804b03ca0b146a5534f838e01ac21b842b1cd23a2c024838d00254d362d783dea6970324067931b1af54d1e35f82fb06dd089635f822503020dc2112cdf30d7e4d2c715822506e2088c11582531c2209f403586bf03423a6c97580a10e4a1bf43b19346844b4c8c1128da88e031c0439c8106a6974d0c6e88df3038a08ac03782230d8a1b0435f86bb051209ac121802d263635ec034934b269202ec9918da8a6971afc35d822b00de090c01192e125d602b40d08e9aa69309dc35f80a10e4a1bf41b7876305ce082a9a1c22b04461afc12b825f1c2238ac0358275260206040d081991d3636a497580bb01421c9437e8763268637cc9a3d2f7268b0b9c1b75343a6020604115822304ae3844035825f1c5609d40d08e9b25d606646d480bb01421c9437e8737033a35ec06780ab03964d0610b933f85ce041a987d30f0ebd080635e820125e94cf60c58106a677057499453358072016a98ec8270ebd08ae11580a9260108ae68c93231b5202cc03386c50d864cd4708933b260202ac0d0819d1d3635ec0bd814f019e4bac0c286bb263a028413e8df3042e0b9c08387330e6a1bd437c87530e8206cc097812d0a5e08ac4c9533ba602346411193231b5200b498d8d7b029e4cd470886c50d8209c40e58df304fa00c4059818500ce1af435d81a108323a6c74592eb019e4ce627992faa66f20a43a053359a32088c99993231b5202cc0c28067048a1afc35e86bb049e090c6e8802d0062010498d8d7b029e01ec38a86f50e7e0dc40d084191d363a2c06784f3025d4cce36286c10d7e1aec1378273266301cc99852e18d7e4b82998c1cd04850806975820084474c8c111532f904e1ea2996c8290e454bee09787410df24bbe39180a084474bec9848e111b52061498080a70342067474d8d7b25d64bbc1118225816e338a111c0cf00d61afc35e86bb263a02841118225170e04b45b9873f0a5e1bd4995c75303654c76067931ca6531afc35e932780e20512977d2ef029e01bc68c5325814e0a6a991c6bf264306641b8531583924c5298fc0cf01424c7639087230e4a1bd437c86fd0ea61d0439b81b3025e14b4084531b833a4b6a98cc00100b54c5e0679315820e082c39c880f0ec94c4e083805b26231ccc987c8270e111cbe414872ea61b0c5c0fc530b905e205a984c6bf0d764c1e039823ea60b10ac20a530380ea1062980c6bf06e14bfe39d81c904164bf63828766a5f726c4372899ea5f31d9c05087050e51080693c8e9a83f307e400d8200a5ef072410552f585224bce050877525e3209c39052ef829605340a78d4b1a324bb60258086a5d7111c73e52e9a5c63742973c6bd0cea19ac4d889a70a7214bc4d289a909c612d2972c05925c7072c10b52e1814e0dc296fc6df0dd629f296ec01d006207da96dc6bf0d7a4b660388148a5af1afc1b752c3a5861e3a96ac68509ba1ada0ebc1d503ae19fa969c12902a94b4607081188f0320ac3c052cf8d220f5425652cd8342155a965c1d100654b261a480f5258d1e2e417878aa58f1a04158831b05bd4b16342846709be149407b8494a58720bc3bf52c188c2120a95fc5190da54af622980ac9037206c32f52bb8e961f3641287cca57301440fd47e58fca1fc43ca52b78f921f7e41787dea56b1a042ef86b2a567030c14d52b18d7e0cf419f82bd04794abe3a58783904a1e0a956c1db04794aae26092a988be1202953c019005e0f0a952c1cf039a4a62951d299254301cc0e6823ca53f073412a823aa53b0a4c94dc75f104e1dd21a0c6bf068e0d0294cc6bf06814a5e3d79295901e1ce2949c34505620b720e8c1cf03a219fa948c0750d761062947c6990aa11fa641387e8a51b029405581c0a51729f41a38b58a51329ec1a38b568d731a0435c52878ace116a942c6bb0d7e2e1a941c0c305414a0606182a283d703b40f58032882301d42084b6b8cd612d45b544b9897219bc259527f8ad61b4a93ec5610da549ee66984f319b52dae35d86bf16d549de03a839b24ed49e60cd85670aa949de2128410a4eb07d40f78032a4e7185c33a86670a4e0d3c36952718a4e1b4a3fac82b0fe949be1ff84fa905b20bc416526d81ba050a935c46b08da00ca934c2ad06aa0c92933c1d3043d4996296846509e9) (ReplayFast.packedGroup 6 0x4c3f68702a78f203c39353c58c9a18f29e1c6e117c94f063788c86a77b1aec9de8a56a77f1ca405053bd8dca28023e5c82b0f954eee15482c8a7730aa419353b7883239229d7c2431bf54a1635d86bf16324ebc94253b38d761afc9d953b58d761afc5358aa306b229e29d9cb1916a54ec635d86bf25ee082c9ae8d5a96331aec58c835506c22fa258cc6bb167a0d6458c4c9b8dde326a9d7c35d16094eb63738c9aa7570aa416353a9a6f639229d3c0710d761afc11f53a587e200f402f53a3832e4cea9d0c6eb19394bb603886bd0d7e4bb29cfc0710d7a1afc01b80391a0234dc976c0d502c2051a973c2ad06c20c9a970c0bd25c14a7621b808aa4f71aec324863c9c77356c2f78d70858b1afc1628370934f49ec65542c5858a1af433586750342066425d899f1c7626c44d385391349268e13a82771ba524f665d8e0f1c060fac0314663888e378a162c289058a292c99186c50d861aec94e9301033a068431e866302f203dc089856f134626bc97389a9099a3a3a331c93d014e02a43318ce725da4e7c0a792e71b454e7e9738d74a5db4b9c6884ce7814e02a497646638d86198c335867519ce021c046804f023212649cec44d1a3b12ec2774ce7a73a3474673814d19d134760a9814f1a394e766908d4f02a233b249ec93f0dbe24f294ec6bf06320dba162c2c526461afc1b8937903424c2494e92e71c154a7613b86bb0c8218f42d78643253a4d6a9cdc2d903ed4df6154937c858b088c10186730cd6172416253998d7e4d12996c0a1265a1db23b5c8270ed54e5e2b184b6a72b00dc02d534983924d229c9c6bd0d7610549bd841b272300dc03e538f839216dc109538da5ee08442db8e02a71720843b15385817202d465153818eae294e410870c949708ac03293810d7a292c0c28193270a360a032c6bf0d760194034806b1aae374c0ce8a52949708ac98d8223270e09ec35f8a4aa713052c0d853878892378a9c2d2791bd94e0e050934f02194e0605c8cb6a6370324067931aa6ff1af424e84a90ab237b29bec2c725860c9a3c7c82f0f1d4c6e98d8d56a6f71af435d8075082a10ac6835379817602e46574bdd97ce1b7c5f44a358d762f7451a862317d14dde0c2818b1a9d4dd62518c56a6e737942db8e6ca6e320a438b52f3a5e60a4a9b7cd570b6e35b2985c65f26161fca9b6c6d518e94dae02680868ec301ac0e4935b045e1d849b4c8290ed94d2e9a58762a6cf060c0a780a100fa4d9639088270e294d8e05a824d05252e0635f86bb1706187c5c04707888a112473646fd8f660284383872a8deb1c94050400581421c8439286f50dfa1c243d6800500bd4d8641087aca6bf1d9c3f687b0a6bb070c121535b83920832982c06f0d7a1aec9825333871e12a41ef4a53a5b6271601682428df34cec6c543838892386a115c22b26664c2411186bf070633dc9908df5016a019c13d86bf1b0e0dc40c081a1033a382c4e28d5a8707088c115838326661b1436186bf00d60a0437c932306de0dc41738181034206740bd8a5304924d7422580b526b54d766d18d751c76053c498535b850201ac05087250dfa1cdc083935b019e35d29adc1070216033c2548d6c94a733b46888ce90176112c9a149ed94a6089c4f653598172028439087250dea1bf4384873726af016c0008106a67f4cfc050535580f60a449a9c71710521dda37cc22304561afc67d93210df14d4635e9278a687033c3804e358e6e041a49ac07501591be6140806b0d7e362c1b880b3030206840ce8e25138a35721c1d3332612016436286c30d7e1af435d82fb26460dd410b80a9030206840ce80310386072c0bd84190706362c6ae8cfb1b6a37d47128e1f029e13cc125893487074bc41c18e350df2091c1248cf09c6b09ec6ce8d0b1ae23a0c05d89c5829e112c98f43838d8a1b0c0bd86bd19ee36c46ad8d871c0a382c126814f09e624d2115c0590456072c4e2822b04461afc9808181034206740cc836f05ce0e0a719d34f01411c0638080a09ac3208439b4a358d762fb45f2862717bd0e0e037822525e2072c026805904324d0c13d8e35146a176c0fd82451ac20e0c6d18e75089238ca1c1c44b04f64bc47198caf01720e0c97a4e3381760e0497a4a358cea19ac25d8d8f146a38ec2548d9b070238ca71dcda3070238ea51ac6bb146a28ec30f8a369c6b19cc33585c09b1f1aec5008a070c3e280a6b0c27b1b1e358406780bb020e38d49a7c7372697208439247018e021c9a9a1d2f11b1635746fa8e250502033c22581070e6e1bf439280a1016e32fa99fc729052a1c16382877c800b00141ec533984f64bd2978c06900d6356a115c6bf04560dc2970c06f02d24bb2549c8270e6508ae36286c100de08941358223014e06040d0819d03322a4c0358281045636d46a98d7f1b9602ec225931f1a4b01bc0a5814d010e012c692422b844601bc1128a93050201ac0cc81a1030208ac6c58e250896390465f52d78bde28fe2798a3e9c8300ec05b8dbf80b6028497887088457088c037822504562a4c0e38199033a06840c086c50d8209ac02c8247138a390435f836f05ce36fa720c06f0d7a1aec05d86f9260a36726dfc28100d636fc6a78da3019e112c05087250dfa366c39b84a9021936fe140806b1b7e1dd437a87210ed608bc71a838114fa18b40504e359c76)) (q (ReplayFast.packedGroup 6 0x2640ce8181028a00049cf810704fe38ca0a2c7a9020a02640ce8181015602a435e86bb0d7e05140a3802d005e032420c81070e72203c39387af014209fc10c8e490b5e4ccc72347a9832e02dc9bc80b11a8a362a0a2c197028a502c0ce81452856052c0828099277a065c0c080a10e421c943938d21104e208440787a90ea61cdc3cd8249044e042c6c58e13036614cc1b4542b84fe09d47094145829606740c086bb028a351469080a104fe0a04a12d3c51ca9348604c819703021c84392882710421d4c39b810701963484a0394218de206ca690cced25da34826a2d3bd032e1aec05b8ced260a50946ce41458296065c3d4824502891ea60588105013206740c0807b0e321c5c41088290e6e1c8c08580a10952087e13f8e46820b4fac04c8197033e06740c080a701521af435f8e4f1b46382c05b806b04fe041405087210e4a209c41087150ea61cdca03810706f6032400080cb1c4a051c6a2829b02964bb4122807b1a2104169f5819f1c1601ac05486bd0d761afc1ad8e83083239d4017839b0892051c7318e9b029600f41f293050c7a344432693e10492389204cc097032e067c0ce8181015602a435e86bb05ce02646f68e4f1b464fac05b8e0b00d609fca0e8dcb0076071c720805b0e12209c3d486f306b63a0c20c8e7500620e241cd821f0026398c2d7810507ca0f6a1adc4411ce9026604b8197033a060405486bd0d761afc04c93a31bb6360c33189eb2832374c9d38243048a00b401881470832052c6f2806d06b620a438b807b19ea4fd46ea837b04f24bd21adc7230eaa02841ad81b0a833025c4f58663033a376c9d1818100d609fc6df49eb806e00e467a92ed1a51026605486bd0d761afc9f589eb0132110c225844725d6380c31e89d71cda39e420a841926f61094326802f006e396470d814707e209240a593e093d7065c0ce89eb0f52209c384942100765064a148d92a833508401d89eb0f52209c38493eb032e50646c39429816e016aa13c2871c215066a1089eb0f5a208439293bd032e060435d806b04fe028405b93791b165064a12c5ef282150864f587ad10421c941738197033a0604a0e94231b7635fc035827f016e0282a0dd3eb0c86380c70d8d9b1c8e09fc05c8dc786f60a5a4f5c2e70156506ca1092e301521af435d8dc70832370c1c4839b095227ac1eb5423a7d650746d85421a83650629a6c0ab01521af435d8e490832391c018838909524d3410f5419a7d60b9c0cb819d030202ac05486bd0d76085c01884191b3a3924702806b2831507e2548b6ca8374fac17393bd032e06740c0806d283617bc6fd8d87050e50747208db0a83b02ac971541b85ce02aca0d941d0b5e4ccc9718dc2a5d30b9c05592e8a83b02ac35d821f0c82072c6e8541b80da4fac0cb819d03021aeca0d864100da4fac2d793331c8e366ca0c8e02a83739546d48e11283309fc720541787ca0f62a0ac5af0431275e35d85bf0c81025e0cb89d7012e502e05b93791b15025e04b818128164d761419312a62b02a435d86bf25ee082c9ae8d86a6274d5c3f6876704160034001931293af025c0cf818101521aec35f940b05064c544eb93570fda1d9c97b820b26ba382a9abc7110e764d5a98ad40b0506025c0cb8181016e02c467692ed27ea34846c380cb2629275ea058283012e060435d89d7101e1c9c3b2820b042200242d780a10c82504e22592ea93af502c04b819d0cee19ac101830b13ae5034a0989e2a6974d2c1085413832e1aec36d9411a78a36a24ebc097033a19dc335820306161af44eb540b812e067433b866b04060c2c0cb819f030202a435e86bf273e364c72780b700b61c24386870f104e208440787330eae5034083810b16660324299940aa81f1af435f8b3306b22bf2a06c7590e72060405486bd0d7e041c08580c90a5a502e0a3814b0365502605083670e4e203c3cd5407830202a435e86bf020e06c40649406a727091414d4097832e067405486bd0d761afc178939f1b2602dc02d87090e16209c41487210e661c5c9c9809704ee09f47098dfb274e4fd412182451a0200b403d94078296051a9c9c19d033e393c0c093931a6e032c08484a91c8d4e4e0ce81971b2602dc0cf8e4f030202a435e86bf25da0354680814700ce052c0508443088e4e4c724540585e2384aa01c27d039201ac35d87270eca028410985af0c5219049758e9aa803033c0c5806b06460bc409693dd27ff35843a15331a50a2d4a3b9c7ed0ee536d635d86bf1b6a4cc46fa53fda7fa35ea9f4c1cd27d14ff61918e10a7f7106470f53f9839a09ba3d9c79f0f654fde32582a2a7eb01bc35d86bf04a608fa9f9c6bb270e37cc325863ca6cb4d9405053f1809a095c9f7c1cd03ed4e8e05b80b11b064e8c67a53ed9bea0c8c70953eb80e608929f4c6bb0d7e01cc1278240a7cf4e040d84a138396284a9f2c32302594f8605893e0a7c702dc0588d8b1afe4dac67653e180f601749efca530e314f760678106a7b70c8c11653d98d7e06741b853c780d608b2551d3c70141051603886c50d861af435f829b014e02fc0a292db01aa05fa53ccaa30dca29e2560caef0dca2b029ebc0b7030a06c40838d610ead4f564078770a7a71dcc38ec7ed0e394f4632a82a2a79f02fc12f829aa79b1b845f4536b80de02fc12f936aa7970d649be53c98ee6) (ReplayFast.packedGroup 6 0xe1a381c0a90d7a1aec20c8e47071212a422383de872f1aec2d786411caa0e562db8e46870f01a40c087290e061d1c050812f0172052c9d7838700261e841ca8397103320ac40c865ea62f4e440c093170d7609dc14294251c25503608280650d761afc991836f05ce4c5413b82852822362a98ac1812629502e72793231b45501e08286770cd60d4c178830b27451c7638e8766a7471afc4f1939986b227329aec2f1050606040cd9315a7ba1ce4407876526294c6e410927b8e6e4f72694cd750336353a525c6bf161214bc0dd8afe820b019404b80a90d7a19dc33586bb0d7e19d46ab8d832646066c1858ddb1bda041433184f31bca10646f184bb006212a41218dd306462bec1ae8b6c8cc71af435f940f06aa0d745bb410580ca360c0cd8ded2646376c33b866b0616025c6ab80a90d7a1aec35f81051ba6090c01884191bca13cc1afc6bd0d7e2c445e38361169504160328d83033637b49918ddb012e355c35e866b0d7e19d41918b59169614e425d8b4880cb0d7c9cc806481331aec9e24065949602641af8105034237b4331931b00ca025c6ab80b703021aec9ee93d70e72053c4078cf50e4e4fd40508dd305024f146f94a4b86be0414339866b0d763754525864124f61712082d39902090d7e04c80b7012e06041af8d291b6a4d746b28e13019e4f749eb87330296053c41393571a021c2402e936b007636ea9aec18106be34a405b935c9a530d7c0d280970346026405b81811aae376c06793dd27464f5c39b8cf5029605344108d290f32339ca038dd304fe38d6191836286bf069404b81a3013202dc71a8d571bb64e8c67a835f029605346948ce7280e025c6ab8ddb1ba60c8c35f89e4a80f09149fa82571baa36b413c940380760a4402d93f394a61de21afd3a319ea025c6ab8099016e060405486bb0d7e06c4314875906be0c8c4078dd30ef608fc9fa8245052237529d1c0971aae01a404c80b7030202a435d86bf029e06c431487590646203c6e9871b047e091401b807a8c53033c03489a30259026635f809905ce0dbc3148e3585e238d49c89357012e35940678069034a068c05b818101521af435d93af00ba1c2441386f30e66004c0848389093a10642a88e490ab64e8a9d7c0a7015200d401b803d1a024e7c72253a3812e359403480b703020174384870d104e20843798757002606cc1c693a31c894e4605486bb0d7e070c0e493aea6af4d5c72283e51c8d4d5e04b8d65019e01a40d281a3016e0604053935702121ccc41387150ea64e8c0d9855b08ae106c21b93911a014e8e05380a9029a053c69b8d0100964e7e21b8088a6af1af49ab4e35812e1afc173836f05e2359406781a5034602dc0c086bd029638d40d9875710421cdc0849357893a15442b18e4d094a391a71ac6c50d86069404b817b0d7e0b9c1b782f11aca033c0d18181014e1af42ad8551093a042439988270e1238d472383e508ae10dc7224e35816e018a4d1c6bd0e861d0441088290e6e1d544abc109036612742ad85508c531afc04c82e706de02dc0d2809703021b143618d571bb601a406782eb06aa0d746ec8629029605e409680f702261d0c3a08b671bd2208441487370eaa042425f81b28c53025c6ab80a701521afc4ab814d029e34a467a804b022602246f484371bbe0fbc5b04099816e025c0c08099020a355c03493dd0e661ce4413880f0e121c9c31480a1134636b46a2c03b00b5268e05b80a70152016c01a803719ea4dac0438dd504ae268a314c6730cd61aec9c386631be637b432081a11bb60dec6ea93f30b89041605b8097030236d40828d5d0c52354c9f48d5b04fa4c4a314c0b7012e060435d81c526264d5c14287ed1af61d9c6a24105830236d408280b727ba1ccc41387090c524e5467d4db5816e09dc989462983024f7439c880f0eca1ccc4138709016e1aec314931300b60a14001803b0ee2351610785af0c811dc670893e91ba118a60c093dd0e72203c3b887650e4e01a405b80a70d76072413e80a1042616bc14d8641048a08bc11694030c520c8c0d08e54828b1904715409981321b1436181a5012e05ec082c181020a4f7439988270e121ce44078765016e060435d931300b609dc13e8285000600ec6da820f27ea16bc3208e10820b02dc04b8181262609dc13e8d5d27ea356a04cc6c50d86069404b817b029602dc0c08d5700d2033c9ee87390e6e203c41087270e8604b40978099260a379204cc069030219dc33584f31bda06841858ddb250a0d5c20080a0812f060405486bd0cee19ac35d86bf033a067c0cb80970132041418593a31bb637b46c189eb2832374c9d38243048a00b401881470832052c6f2806d028a0deca078dd5281a4fd44078cf50e3601ea0a2c9eb274606c49eb87590196203c694871b25da01ec67a4105832e067405486c50d7a1b0435d93eb020a35140a284430896111c9758e030c7a275c73c8d9b1c8e39b4326841526f64c14212826f1c3639641bd824907e229ba6a2c06b00ce01b467b87a9a60a38120a2d3eb0132065c0ce8181028a37ec6c380b71a8a028439287a91042000471a4d45a7d61aec14382791c2234869e28df48f53065c9f58d87016e06746fd80990302029c05486bd0d7e1c84392882710421c543a98737020e501c064837b028e37d40a5829b1a42091403d41458f52))) (q (q (ReplayFast.packedGroup 6 0xe241cd83d907ca365a499c0a90d7a1aec74184191cea0e241cd92f88f3328d42258449033639d23bed3eb25e21af435d83971aca39546fd8e4f019e18942f784f30e0f1b9463a462583024c5c050872510421eb49a682e71c8e12a49c1462180ca4fac6fd809725e202a435e86bb0076071c009822f07120b162f793b680c701949f580a90d8a1af436086bb00c618f41159347058a1c1c310837b1caa37ec3128031039610641358e490bde26b2312c065012e35949f592f1030202ac10b82e71c8e11249a1462180c6019435d863d04561b14162870727d64d1c04b86c10d7e18943108d7b1c22299413581cb00ca4fac04b93fd1af60604055821705ce0d8c98d87988c43025c03293eb25e206043104625812e01949f592f103023954310d2f50d7618843128be88e0f1aec31e828b0e0e363c72a470785161afc4f2828b0d7618f404b806527d6363c9fe42c580ca1aec031863d04564fac04b86bd0d7e0b143838bed17862d545f282271ab637ec095812906c24f5a383d3eb0d761afc1bd89ed1bf50b1603293eb0d76018c31e822b268e1b140d2809703021b0c360870706f60b146b28077029e05ec137893a8e0f4bc435d86bf267e2fb45aa8be50c5a4ff472a42c586f63954162844508924ea2162c09700ca4fac978818125e5018e04b806527d64bc40c080ab0d8a1b0432180630456195c9a382c5048a09ac13781cb260a085c173835b01424cfc392837b104249ec6b2435b8e0e39f42208e8a858b190c0d2809700ca4fac97881810d8a1b0c1ad81a3058a01dc01b817b0efa09244998d6526ae053c9f049338d7e0dec53293b5267e29f43168d7a8efb1b1436181a5012e01dc0bd806527d606046ad8dfb029e0dec067862927ae0d844b4435b8076016c38688210ef20a4c6e382471bf50b160d2806527d6025c0c080a703460b146dd8d5319e234946d883230c510b1603280ab0cee19ac0e58219042e176c986830480c724cc04b806527d64bc40c089d7058a09143be8275049237e40d08e971a22018c98287091d06209c1ad8e3f8e4202826fcc2c50efa0924122806513ae190c04b93eb25e206046fc80631cf238fc68a8441260a3a1a6fcc2c50efa092413a80650c86069404b93eb25e20604384870d104e208439087790142506c6e384411a0224f69828e4880c7029c0548063274a016c1f58e59006a4a74683477d80ca275c499864327d6382c0d093471bf6371c9f9893c858b1b0403289330c86025c9f592f103021b14162826f260a1df47058e031c0a0684220934725e51df636080650d8a4fac162826f260a24cc321809725e2060413a935903421df46fc837b1ada35c4220933ea6b3019404b93eb25e2060473a8e8308824bca6fcc2750d8201944eb86c527d60b1413793050d76190c04b92f103021af435f877d06f60c8c99f829516962d4c3bc8777080220844148e871cda1c343b683eb045a000c02f42c580ca190c9f582c5268e1df41bd899e8efb01944eb8e531c8e0fac149877d00c61fb43884a6586f60c8c5324933834a01949f580970d8a1b0c35e86c11bf2112c221844726da4bac70189d71cda39e4982927726f605ec1378e59029e09241f889329bf314ac0d280971bf2068a9a3d42b04f237ea6fcc065268e19d4032866b0a5612ec9f586bf06de0b9c9ac82751c0637e49c8c4a9070227da9acc09700ca4fac978818126b138fe9f58e0f04ea028439088270eea371c14b8e5307024d1c71f536d888e35b29aec0b90c9a362a98bc4471c8d4c5698a8285050e376a98acdf30506395297fd3051a314be6a0b8e62949713cc70f475f8db613cc2af85428e5301a46ef8cf5007a053c03e43958db60c8c1bf8364870f17bc5b94201a5f20832082c5ef26d9019633b866b00ca04141c3839506a60bc4185875f04024c540588a4b05e20a0c1a980970302068c3948e251a224fd49ee92ff1c151ca606782f1050602a435d86bf0e520c8c3b38211041616bc0e186410486384436d8b1e8ecf06043b387630fda208439d8799021a0d9c29c835ea62b0bc41418181262528d62248d9a840301940828387072a0bc433b866b06a60c2c3af828301721e841008a4b146a3a6a525c2f126ba1d7a51ac06905061afc51a8e0b0646273251ac18101521af435d86bf048608fc018824508324bd42228e8284030a0c17880b90f421d7c0348097030202a498a872904021b6c225940884031aec35f820127fa20ae122823e8f431aec320863d0b5e190c41582108ebf0a0c04b818101521aec69493b10ebe1d8c41388210eea1e641b386db1af618f432180991aba02e414b47298d7a1afc5258afc872b025c3d08d6500ca04149c8839728160e1c98b83951caa1c0ca0280b925351c0e35d863d0c8219cc335864b0b890e5604b8d6500d24e440c086bd0d760a142258a35280a0e5410687670fda1ca43d880a10e0602c47248d0109e64fd45e093af8bde37ea51ac285017202843908725104e20843ba8763052e0834321861d0b5e28d294dc2770d76190431e85af0c860834415d29b052d1e860328097264650346a7438780ca025ca038397070e35949918d4e872f066c0d08d92870f0194a03940b020a1aeca069317070e09dc142942528090e1e98b82ed05e60bbc9c880cf072e08343b387ed0f621c0c724844309e6) (ReplayFast.packedGroup 6 0x25c03293eb25e206044ab80a1019e36ea4abc6210256033c4ab4621825633c45e181270c4206846dd8d2882571d7c5e1806527d61af433586bb0cea06940cc819b028a37ec72a8625097612a472485ef09e6315a092c1250ebe33c45e1809700ca4fac978818102564b5c050929d0d7a19ac35d86750976068c6d38222a5af025c03293eb25e2060439188290e82033c097412b824a1d7c6788bc3012e01949f592f1030204ac4ab80a11b764a760d08dc79bf60a0472a4dbb80ca4fac04b818101521af435d81a304460a0470584a909e6042470287390832203c1c4839b0f5e0f5c1f28dfe92af1d7c0c086bd0e421c9441388210ea61cdc6dd8957072d36ee39288210e6e025c0c086bf034636c69a293dc8c4b025c03293eb25e233c40c0875f178639546fd8281014202ac05486bd0d7610646a7839b1c8904963af8bc3012e01949f592f10d7a19ac35d8675025204946d881a50332066c0a284bb1bf63954254828118ae17bc3124db18c4206845e18621044601949f586bd0cd61aec33a84bb1a52369e1408e0b0952315c3178c5a9a53018c032814b0ebe33c404b93eb25e20604050872510421cdc694814f021212a4688936b1c82372a694c181028a339e25481088c43052c3af8cf11786018c04b806527d64bc40c08dfb1caa364c140814d029e028469b8d010e464dac67388291b76091437b876d0c4134966788bc300ca025c05580a90d7a1aec73c84191a9e0e6c6b44981883610523afc09700ca4fac9788cf103022f0c6c780a10e4e203c3f5872510421cdc39088270ea6349473c929d1c2238146d38d8713021d7c39088270e12018c03293eb029605349b58d2d1b62012c01d8dc71a5237fa94ecbc31a4a39e404b806527d64bc467881811b1e028439188290eda0c8c96b822d048a4a7296bcbc300ca018c05380ab038619cc335821927a2170294ed32500c549ee32a85c09cf301949f580971bf34ef471d8d7a880f17bc2034dc7814e02a49cf475f9b8e1d7c7054dc7812e01949f58d5b0302371a4c0c06527d6361c04b8d5b03021b143618cf702f6053c4c08e0b1b8f4f7431483550361260635e86db09e626026d3c1810336382c25486db09e6151a6c7c27f284d34966788bc3012e01949f592f1030202ac05486bd0d76105420c84251a4a38446ff82871a9e0282692c0311a49354e295866b0d7e19d425d941e9a9f1c9441087ad071200c41f2941507b1349604b806527d64bc4678818104fe028439288210e6e1c844138709015634946b48d31807a34a61f2805c9a4b4f74173821699e32f0c03293eb012e0604224844706b635ec70882231d364c1472a819b1a320c8c6d4814f0c512f0e04c806293db12744ebc0cf0211254620c8e04828b0e5c72781991b45018e032809703021aec0318d5d028a384c0d0822b1c4a19044eb80cf0b5e38a470d83eb088e12a4084929707b9051603293eb00c637d404b8d5d0d8a1b0c35f8323028a0e0c71589d71c52386c1f584470882389470f819b260a362c0bd8cfb1277053c4a8414580c6051470d477d8bde1b5c5c34145812e01949f592f100c637d413f818101421c9441087ad01521af435d877d1c520fac0a283d907120e3c9fd41458d7616bc2d881448efb1c9c407879b0e4a208439b809700c6357403293eb1bea0c8c0c080ab01521b1436089d71c561df46c5893b1c4a033c083862905ce052c0a6814f1a6233eca0e826b19cd24ee9f58df504fe0c8c35e86bb0d7e1b6c5bb836909e60b9c70f8419126700c410b477d8cd61afc33a819b0976389437ec4a90db62db2031c09700ca4fac978818101521af435d80630efa190431e89d70b5e190c37e82791276066c49980a10e4a20843d689ed146a3a5c99984a91d0e0f7c1c48418946b0fac00249ed812e01949f592f104f20604050872310521d046b68e751c060c8c067813325e613cc12489ada6f639b2499c6c100ca4fac04b86c50d7a1afc4998d6d1cea380c73c8443064639b49bd930524ee09241378e5907e2299a499c6c100ca4fac04b86c50d7e111c2208d291c163a5c741832307d64c14688826f126524ee37e82790d761df4360806513ae19042d78063012e4fac97881810d8a1afc6a78d871b4e366c19183eb000a11046ce930504de33b4499c24914cd1bf63be80650d7619042d789d700c6025c9f592f103020e5c4998d871b4e366c6d182750df924ce03183970efa019435d86410b5e275c04b93eb25e206040cc93471ca6391c72786fd87d612a422386fd07b91df6031809700ca4fac97886bd0d7608ac9a3877d072e359472a8dfb1c9e033c96b86248efb1df403293eb04564d1c031809725e2060435d86bf135a1e64050893b0e4a353c6c3882106462d645a987ad0bde24ca49dc19b00c6019411593eb268e1df44d6809725e2060405087210e4e209c40787750f3627b436d8d291c160c8c1b182e7283a24ec6e549ed812e01949f592f104564d1c0c080a10e4e203c3cd877d06ce0b9c1b28721104e1c2403189ad13da3514a1149ed812e01949f592f103024ef41139338935b025c03293eb25e206046d48e1127fa066c74d92eb01421c843938827101e1dd43cd836325d224ee12382908efb025c032806304564fac9a3837d0ef924ce3cc80a90d7a1aec36d86271266066c6ce84191b36)) (q (ReplayFast.packedGroup 6 0xf949ad8dde80bf063c03487a91c0637fc0588037088e0f9402f80a096b70df414b401f89e6018c35d86bf003e18f44a881458d7a1aec5ad401f89e6007c03186bd0d7618f4320864d0c9216bc1cb814510f22d6e03a8419004a18a243cc0630d7618f432683970d7e299443c8857015921e670f86c50d821afc43c4145831e01a470187a9028a383c22380b104f228d21cbc6bb0d7e01cc1218023072d21e60378d0b04de092443c4a659c3e381436286c10d7e03140608d9d1a1609bc37ec24914c918a635e86bb00ea1bf420a43978d8a1b0435d86bf00e608fc12180ad039a0e5a095c00100b9007e09580630d7e007c1b88e4e803f1aec35f83230c52382c011801f048504ae03186bd0d7618f40958075082a106422889ad804a02b2095c12b09e6018c35f895186e23922095c4f30d7a1aec35f83230256008c00f802504862542314c0630d8a1b0435d86bf064618a470546fd88a202b2095c0630d8a1b0435d86bf064604ac701862980e608fc12181cd0c7a02b43268397818209ca1c3c6bf00e61aec12180310d7a1062095c32309e6018c09580c5024a24d4702412b888e13cc03486bd0d7604947028d870f5201d420a80b7006e106c9b382791a410496339866b0d7601cc11280978c7a019632086490b89017e3928a5300bd018e35d809700c602e405880651aba33a498293c51cf1019603180b101721af435d86bf024a06640cd812b26f60e5c31086fd00ca393c7418e9b06460e1a032c6fd072e018c058812b26f604940cc86bd0d761afc4d68b7316ee019436d862880cb0e5c35f86bd135a2ddc03180b902561884092806516d2128c2998e930ada2dba032c181012e01949f592f1072e04940cc86fd00c602e4095862117861d0c410873713d928fe24e8108935b1bf403180b9025618841cb80b126f604940cd81990d7a19ac35d86750646395472485ef135a12d49ba8e4c935b04940cc806500c602e409586210dfa0c8c72a80b126f639242f78d0127d64fb41cb80a70d7a1aec2b68c0908ae116c21b86551c8a0fc472946fd80ca04ac4d646218d7618f43268e1a872f018c058812b26f604940cd8199017201949f5866b0d7e19d47238e0306460e5c73e86211d061b6c37e84b51cfe128c5b646fd825604940cd806500c602e405883971cfa0664723937b0c423a0c36d8d0b1c3e4fac7018323014e1afc2b68b6108ae116c21b86551cb60fc47434621825604940cd806500c602e405883971cfa4fac70181991c8e0c8c33b866b0d761afc33a84f30bde18847478b6b03762d4c5bc9285098e0c1418c8b848c43018c0cd80b11a2202e471280a70d761afc2b68b5b08ae116c21b86551cc60fc474b43978d760e5c31e412b824a066c0cc8063016201949f586bd0cd61aec35f8675097618840958b6519e20c8c5b98b691a4a17bc37e8a3e9a4b12a474d4cf18cea19ac25d86bd0d76393c72a8d0109524c143148c5696cb19d433584bb0d7a37ec7058e1109521b6c62d412b8c4219d4092819b0cd612ec0cc8063016202e403293eb0f5224f419186fd147e13cc0958e248dfb4bfc37e8a4ba60a344237ec6bf0df928fe7458e830db6354a095c06527d6018c058812503361ea40cc893d0646033c3108093012e4bc41c784f31d3634442f7812b279e372a49ece4f1a0213cc49e47a99c1633dc27987a88c4319d4092819b0cd612ec0cc8063017201949f586bd0d761afc31e86210c9a4fb471289a389522da2310c06301721aec31e8125033602c41cbc64d19f638949828a4a828b19346fa412580c602c405b806527d61af435d8d8719da4c146ce81251b5217bc1cb8353147e05121cbc063016e02c467693051b3a01949f58d87024a36a42f786bd0d761afc6c9839706460e345b98d9707fa10dc5b2439780c602dc0588ced260a367403293eb1b0e04946d485ef0172362c049809725e202ac36286c30cee19ac6c98323019e04ac9f18d7f02f2072c12f804d25c64e6c182412b8076071c9e48230824b018c05b86bb26ba18f2031c097024a35b40928063012e01949f592f1030218841cb81990336087c09580a10e4620a43a089a2820b04147244bc392ae39522a1c6db0a862dd63788bc69347380c7238957819e24ce19181328f33255c6cd472b8e560282310c12500c6025c03293eb25e2060405580a9072e06640cd8e47043e04ac0508727101e1e6c5e186208efb0c8c35d86bf0ef918869f58e0306461af435d8e7d1cea13cc36d8e6d06d210641738932872f0e5c31081a1024a025c03293eb25e206046cd8799019e268a10fc21f135b4fac70147999c06391c06793e48c4318845e189ad0f3236a24d6c12512af053c73e844513591d7e41086fa8c430e5c0d086208c4b363c6e3462182960494031809700ca4fac97881811b36380c723814f04fe341c9b58e411b850e5e0928063012e01949f592f103021afc701812b03462f0c111828101421c9441087371b6104ae04c94131ce9049604b806527d64bc40c08bc319e204946bd8d5b1a4a0a0405041258ebe2f0c03293eb0d7a1aec35f812b024a0e5c5b98621034237ec72a86250c5317bc72446218d7a04ac09286bb0d7e0e5c5b98b771786018c04b86730cd6068c11186270c3e2dc493d8b74872f04ac092875f030218844ab8629072d255e0958cf11786) (q (ReplayFast.packedGroup 6 0x31c47c88fb91f602b2606c18d00d2026498a8c0d014131c670580c718ed303600280630d7a19cc33586bb0d7e172463a8e5f0b6e23c46378b7118e60c8c36d861f1c16382463845478db6151c63983d51819397e00286bd0d7e3a6c1fe8e5b8646395636c8b769c9b1eac722c8290f7131de03980ac882b01d420a412b825604ca63ac6bd0ce619ac35d86bf1cea39f42e486db18e62ddc63a88f90c3a0c8c63b8e031c131aec35f8073047e37fe14c80ac8a8f1b6c2a34de98db6290267acdd327ea33d26efcd0127ea37ea6e5c753036d371e050872510421cdc4eb4dc389c612da6ddc069019e062c6d8c0a1269e04226d3c6bd1b2749e46c940978ce619ac35d8096800b00140318d969b37048c9bb4d978d7a26b62aa85590cd619d49cb43dd88921af40318559093a15544d68389071e35fc9b98c0907b935fe35e9290935b112435e80630ab212742aa83d707be0fa42db89ac9ab70bc4582c5ef1609354e02c80ac9a9f1af493c8d8a96bb1af493c8d8727ea33b2533ce1127ea346249dc0750d7a1aec20c839b004a018c2aa84150646088436286c10d7e22a498292790ac61134137893b1a622d74533828b168534c61f483e51cbd24ee36286c3024605ec35f8e1719f6362c1f2893a9a530e546f24d2186164cc2685c37b16a533c6191844110f20d6a00fc18d00d2007a604c3e90ac639fa5b4c0630d7a1aec2ac8555093a0f5c1ef83e90b5e19042b18e9296b7018c70184490c523842092d3eb071e018c35e85590aaa12741eb83e9024929b6050872510421cdc532c0630d7a27b64f685589497501408549ad8ac637a2451c38f01421c9441087ad00c61af4451493d8486008c454c0c70159228e2db86478c8e0f7a3b8c49d27051ca62b185548c8f12742ac43fd8e42209c3848d450ee10e56178931280bf110402f436584f20a0c6ea41278d7a156424e818d00d20e5c00f8dd2824b158c704405f824a381200fc0cf05e24e0a002c01f00be049c73a800506ca0894727818b06fb3a6c140844900d2018c35f80a10e4a208439b837505ce4f72112c36500d2063411243658162292a112ce9b05021aec35e8e75089201d40508721104e1c541ca8e25260a26046884005803e017c74d81271cea112403a80691c1608946f682850b6e0d940a28e4f031a00121b2c8a9024d00161b280051ce90d9635e8e7507ca49dc7314127803e017c74d80630d761afc7418127015e02dc05c80b11b463894688932300de393c9fa8e0b0bde0c8c45180ac84571954940412780be3a0c0938e4f028b018c9804127803e017c74d812727d61df47054127803e017c74d844500d2063414380a10e4620a43b68ded024e382c2f78323039208c2093c05f003e3a6c2228069031a0a1c05081271c4a191c14380a10e42209c5ad412780e61c8c41486f70e42209c38a805f00d21aec35f93f5047e090c6888245038600dc455807b07fa049c009405f803e018c1be805f0e5205141b280b1127a0e1c115436580be007c1be8729028a2f0c14080752826063c03486bd0d76028439088270e2a30241158e13130224f20a2c18f00d20c8c02c807500c6051405780ac828b09fc11086bd2826018c36286c10d7e0284393880f0f360e544d686db06ca4c1493b814504de2e24536828b1c2e2d841f28e1a935b504c13f80a10e42209c38a8e2b00ea1af435d92ff130309244c088aa8e530df40318729070e2992394c05f003e26b45e182810d761af41be80752826063c034806301421c84392882710421c546048cf1260a49dc20a8419083600941c480ad16d203142db87291b0533c67238de32692386a604c39506f90e1e03a86bd0d760e1a4d6c01f0cd61aec1be86730b92017c0c7806900c61afc19189ad0db62e0c5c3861d028a2e224d6c9ad01624bfa4d6cdf3039209fc35d86bd00ea504c05087210e46209c41487090eda08b41ca8e2b12a209241cd8d19085e105a1cac6bb0d7a01d40318387818e26b420c405f80c61afc1ca805f27d60dc46fd405f80be0e1c1be4bc38446395202fc01f1c22374c142837d00ea1af435d84190736017a532d30516d5254673e8d311cd10e561be8075003e504c0c780690d7a1aec454839500b24fac7018d8f014249dc6ff8d4f083122a603a80630d761afc05780b10f52090c01180ac872b007c1a993150d761af41be80752826063c03486bf01421c844138715072a22a41218031083122ae01b807e91531b6c00f941300d2063c1a9931501421c8441387150cd61aec35e837d0ce6172403a86bf1c06374c2db8b8302521ea401b898100f90e5603a80690d7a1aec35f8e11047e090c1228031039a105c6e8841b085600ec03f8d1886fb007c2798e8b2826063c0348063072a381414088a91c9222ac0508727101e1e6c1be48ab816e4c8c6ce48a99c0a1afc19186db115622a405680c714c90e5600f84f31d16504c0c78069178602e40588e1f27ea342a1bec0630d7e2544140818f0d7e0c8c36d8395115622a41b28d9d015a030c1be8e1e97871aec35f8073044a090c6f281c3050a2e169b98200803f018c00f862980ea1af435d8419004a18a431e401f803e3a0c03480630d7618f432686491c4a0e5c74b8e0b031609d435d86410b5e39d45b7c0b9088228d25adc77516b52dae05c80b119f52da63d6876307b2) (ReplayFast.packedGroup 6 0x1aec1cb8da71a022f0c7279305020904ae002805f0172049405b86bd0256353c7098e2b1bd23892095c063000a017c0588125016e2d746ef812b00b24fac1be8e0a8257017c0588cf5016e2d740928a6700c6001463a86bd0ce619ac2db85c911e231cc36d8c70824b017c05c800500c61af435f80990c5e384c19189e680bf05140958125000a1af435d86bf00be0f74a0981310c420c8c5b98b770c5a3a6c93c8da906f62d2a310c12b07ba504c5e18e4f08921e621eec05f0256018c1ee80590c52188472384411c91188635d863d00c618a400286bd0d7e0c8c43c8b73113e0fec056845116c50f761ee83971c8d0f761ee805f0256001409180630d8a1b0c35e8441088e18847278e490aaa369c93c930524ee158c0bd8d011a62053c4b546218256111c2208125000a0c8c310893b19e1188611086c50d7a1b0435f8e83260a09bc688824914d10f76095812500c6188431484411c3d0e5e00283838cee19ac1afc30b11f5017e0958125000a017ca098131044611243cc8e74844b0dec1af42238d7a2f0c74d92791b520dec4fc4131870638aa02fc12b024a018c1cb8e0316b6017a095c14502560494002806911ea0f749f5934701421c8c41487410ee204c472388f500d2255a098c7710e5223d4034812b024a0f749f5934701421c8c41487b90e42209c38a80050d7a1aec0988bc3165e392403a930513023402098c7710e5223d4034812b024a0f749f5934701421c9441087ad0e4620a43dc876d0e82001403186bd0d761afc1918b7316ee227c0998131001e0034066814b045a091412482470fd6088c313864704491fae6a58d191ba201443f5477187ba4fac70183dd27d637ec39488f5025604949a3800500c61dc447dc66306bd1dc69f580690d7a0b9c5b28559019e1dc2394c8f500d204ac09283dd27d64d1c050872310521db43a086bb0e5223ec32085af0b7e391c51a8e5291f70164002806900c61af435d86bf0646227c099800d045a09243148641015a21e42d785bf018234545b78d068e534fac35d86410b5e16fc7018a351c1d0f7647a8069012e4c5405087210e46209c41487090e820f743948e4711ea01a40028323263204ca394c12500c623ec09280630e520e5c6e9472991ea025c98a872907ba380a394c07302561aec35f872887bb23d40348097262a028439288210ec61c8c414876d0e821c84413870902560f744a883231bb62f0c2db935a92a319ac33985c9000a01a435e86bb0d7e2dcc5bb889f026604c45b8800d019a052c313822d1a962544122824900a634643f5c0c1010d0f7633580970ce6172498a88f50256001403486bd0d761afc1ee8ddb1bf62f0c03985b718de080463981c30c3e151e120824525e50f7600280970cd619cc2e488f500d24c540508727101e1fac39288210f5a1af44f68df307ba151c6f649ed800a049404b866b0ce6172447a8069262a028439288210ec6018c1cb86bd0d7e38449c685b716e20d84639472984861ca411f48fb872e37ea47ac18d0306369c53647298386091447d412b828a04940958e1a8c5f0e5c6fa412b824a384c0c6806911ea38ac14380a10e4a20843d6872310521ee400280630d7a18bc9f58df50256087c1f482250e523882317ce2b07ba18ba47ac1251c26063435d88f527d618846fa863d025619241f58e2891eb0494709818d000a01a403186bd0d7e0d946ea80a10e4a208439b839711ea4fb472a8e2492670c8c1788afc91f701a4050872510421d8c00292f504160b9c33148f580c61af42ac849d149523ce40c88008c5f19ac33985c90d7a384c6ea8e2b1c4a189636d85b718e504ae03481252856028439188290e821c844138709044200149f6812a87fb12a4712421f9c26088c715412580c604941c3809906b504960928d9b26464d44536412580c61afc1b8812511e64fac02c8289000a01a40318621043e028439288210e6e150c4f683fd06f9150e5e180c7070e23d21fec6bd0d7e30321bec6bd1c2237ec36d80c711f5088e35e86bf06461b6c5bb412591e64fac00280630d7e04941ba82e70132088c1fe8d9706f90ff633586750a5612ec03486bd0d76033c2548c5718b618bc9c1412591e64fac002806900c61af404c862501421c8c392882910421ee43d6854307fa24cc1128555070e0494604838f165e2da21fec06911e64fac04c86250142016400280630d7a1afc60683fc8a8737ec5e18387165e39221fec727101e1fac00286bd0a860ff24f6c0630d7a27b473a4c0d8646227c45449338e4a20843d6872310521ee43a088f327d6001403480630d7a08942ac849d070e0f5c092800f1265089600280691d36382c1128e83165f0e3c203437d86fa382a092c72510421eb49f581251c0929b60c6818f1c9d23ce03186bf06e223ca532d34b014123e613e92f691e723e4063800500c602644798e4691eb392405686bd0d7601cc9d788f491e72f0c6ed86bd0ce619ac2db85c911e223cc05648f9800a018c35e86770cd61aec0c688f914da155404c855b0616198c532938705e22ccc3168b2e94cb1af453292790e6636a44138dca8f331af40318555000a048c36286c306b64c1493b92790ac605ec72c87991ce20fbc4b54a6d8132504c74d844918e923e60c6806911f2026498a8a6c91f3001403186bd013230346f68df30db6))))) (q (q (q (ReplayFast.packedGroup 6 0x87c191835b06fa13cc6d186fd1a210df635e86bf169629a41bd824919d90d6e35e86bf1b1633ec712814f09e6254a10fc6bd1bea33dc6c38e0b029e0dec279895e812f025c108c0051955025e04b812b800a331a04bc66b0e0619cc2e486770d7e025c6f28e8b26e60d6a04bc0970e0619ac33985c900d202a436286c30cee1aec35f830b043e066c1be812b04424fa49fa823f048605ec12281c3070e0bc46f18d8319ea36b41c780cf029e01040598013042201ea1c3c005196e00146678ca3195e16dc0a7894a86fb0014671421f8e06087a1adc30b05e22c0c59d8359162d088e1918b048257001465d83230255025e35f80970d7601cc49e421f8cd619cc2e480050d7a32dc6718ccf134e189466d42118ebe1c620a2d36500fd04c627982f11bd9025e04b80991bf2365c031412b800a1aec35f8cb71ab6338a04bc0990cee19ac1858dfb1ba60bc470886730cd6380c2e4821f0dae2cea031c6770cd60c2c00286bd0d7e32dc66389a71265017e27980050d7a1afc72d8cc6800b051400280630d7a1aec35f80971aca01c40a4802f276e001404b8d650d7a1afc038806302920324010802d00be18bc036812b1bb64fac09282110262064c0c28d931c9d04c609880a08423110472341318e4a208439b93408257025c0958193030a369c727412b80be025c70980051aca1af435f807100c6052406a8d370c5e4cd438488270e661c8413b806d019202840848443093a1564727409780be018c04b876d27d6049431481910d761af403a800500c61afc39486bb0d7a01d403186bf0256001403186bd1aba4bc46bd80b90892028439288210f5a35fc1c4839b1ad20f941eb849d095215646ba412b829200bc20c40098012083204bc191025639b404b813127d6188435e86bf00e2018c0a480d500be18bc6c7812b00da08441ad80a084234ef49f582110bde380a108c721104e1c2499a8d4a8263064402f8097262a0df43178d29012e4c5402f812b06fa4ef41c382110262110c2228401044508469d3806d0d7a1afc03880630292032431780a10e421c9441388210e121cdc1ee83fd042227ac02d421180da028439288210ec61c844138775048a4ef4149861d05e208421fec3971ba90e1e39c8e7c86fb00146bd86211aba35c46ab806d088a064405c8073277a1aec35f80a10e4a20843b182f114ca082c30e81c30a8d04ae04b805f02564fac310862f0322188435e86bf00e2018c0a480d51b1e0d6c1be83871c0a34fc035803901421c84413870900ba30242aa43878d7a1afc0388063029203246c7806d01421c944108737147e15621bec6210d7a1afc0388063029203241ad93bd06fa01b4050872510421cdc1c385ef1a4a04221c3cce71c150df67028e8300d612a46d842c59c3e37d42f78e2a8257064435e80630cd619d41628097262a017c37c80710c5e1af435f8063029203241ad83fd01421c9441087370e82025c02f93150df20ff435e86bf00e2018c0a480c90cee19ac185862f06b604ac1be93a7048a0e1a1fec6750cd612ec33985c900da3a2c7419373095223a21c3c66b0ce6172432392f525e616dc5c0835514c90df670f940507fa01b49c1412b8df218bc1ad838702560df403581c917091be633586730b920d6c0028d7b1ae2355c0c885b700da00146ae80b9114635d436d8a50812f001403186bd0d7e025c3b680591ada01c49948149015a035437c476d80be1db4038806326521af435f8149004203543b8410d85e204323b8c063015a1be636286c30df11db61b280051aba355c05c81910729025e03186c50d861af435f809700e24ca40a4802101aa02b437cc0c5018205fa317c063016e02e437c8b6a870f110403683650d7a1afc03880630292032405087210e4a209c41087090e6e1d8c1c3862f0e834dfc084462f85e24bda1c3c6bd0d7e01c4031814901aa4cd469642c58ab2370c2aa409780be001435d8d5d1ae209e403680970c8216bc2df8d7903222dba092d42b268e37d202fc005277a018c35e86bb0d7e02640928d65178601c40a4802f058a017c092c09900c618bc9f58125070d1ca620c8d6d005e0522317c62f00c6049439447398d7a1afc0388063029203249de806d088a17bc6e982f1020e1ce44078727014202dc0588d87267633da1bec1910d7a1afc0388063029203247088e9b07ba01aca098739101e1c9c1be80a08e5300146b6462f8d7a018c4d6866b013219cc2e49315000a018c35e86bb032218bc03a8419005e0e241cd92db1ad235ec6ba936f07ca112436d83d9121e1eb44108725014202c49828ce88c5f026403181250c5d191e35e86bf00e2018c0a480c9032234946f982f127060df605b80b106f918be33586730b9200140318d7b1aae35d431080c70db616dc039890d0159049636286c30d7a1afc0924621800a37e21c3c005277a018c6bd83871c7504ae33586730b92382c10f812a8a870bc438043dd9be60e5e178810686fb36a499d8d18843f38442db8dd2825738446e986db05e22cea092c0712652052401080d5015a02fc061817e820b4cbc384405f800a018c35e86bb0d7e35946fd8071138a0522002c14500be02e405b8005024a04ac0828d4f043e3892082c005024a0df4031810500b2150a1bec12b0646001435f86bd13cd0416095800500be02c409280b70d7a) (ReplayFast.packedGroup 6 0x17ea16fc68705bd0b9634382e485bb1a1c16e46478d021ad2317c6810d6d0d0e35f8342867f1afc19f433b8d7e0cea316c07124d9050e0388142828301c40a0414780e2051a289c6bd0a2502661fc80988c531a5c95a46258d0e4a4a310c05924cd151e0028cd6883300146674401800a330a1fec005196d0f760028ca6870f0014651438384ca1b4a1bed3e700b50d96410870d05890d7e03480cd029a04b21adc6090da50b1605c933482ef10ec93f417582ee1b440ba423f80d20c8c14181c9046208963b788210e6e088e0c682f127b90846324856d08b506d60cd8558835715542ab846f0a2105269ea874481431fb43ce4099803e4f6404c801f0d7e0dc40d080050d7a1aec4d380a08133007c35f837103424c8c9bb806d01324fa49fa9309048a00146558caf134e32cc65180cf0082053c059807b025e1c54092c8270e7d0266002809881431c1c5e0405f80ce02d4126804100f5007e02f801f000a04946698cc700da065c994815b02964cec00286bd197e4e146518ca704f2064401f814900f61c5c41487230142110c93c8cda829300141228249274e32ea092c005198e0014669805f02924fac092801f00da001465f9379195e06441bd81ab194e032c0da819f19b6110c05087210e4a209c41087530e6e06dc083810905ce14b447d41b5800a01b435e9329029606c43ab87591042203c39b87270212028424e84430ab2336a0d5c005197632fc36286c125da0354651826f25b609240cf8a7d0db2336a0a4c005198e0014669801f00be19dc335830b11f64ef4200806d06ca01c400286bd0d7e32dc65f9379195e0bc40c8837b01421c84392882710421d4c39b8127194e03549c48146824f032c083405fa77a017c9f58126826301c40cf88a880bf007c03886bd0d7e017c0cb8149005a04c435d86bf048504c69de8127800a334c04cccbb0bde0264671405f8256007c33b866b0616017a086c0d50065017e9de8071000a1af435d86bf196e334c657828300da061c178809919c611142f78cbb274e4fa49fa8243048a32cc651802d016601040a292db07fe067c59986db19b5007e108812b003e0c8c02f8005199e1af433586bf0cea4d444d38cdb0976268a00fc01f27d604c202fc00500be331a04bcc6d0dca2efa02fc00519a6007c02f93eb000a1af435d86bf197632fc65781b5064608941bd8b53169618f466783ff0c922d1466f843716860f8c665405f800a331c0028cd30132007c9f5800519c61df465d401f842204ac35e801f24f20014669800500be336a00fc01f012e0d940c680690cee19ac35d86bf021a02a40938de51c3e3a2c6ce837b01760c2c9d982f115ea2c7c191862d0c3e3814415933e824f04340548097003e19dc33586bb0d7e0c2c0d5823f0446360c6d482f12746049a111c2450cee19ac18588fb06ca0634034822306f602ec9d9840125e9088e33b866b06163754715940506fe049a0d5c6770cd60c2c1b286bb0d7e06ac1628d831b0e36a41788222858b23ec0c6806906f602ec9d9840101421c9c407879b058a17bc1af8dd2858b06346f98e1105e238d20d5c6bb0d7e0b149f69330821b025c00f800503560d6c0868cae86bf0bc4093c6d7163d04361b2818d00d21af41bd80bb021a37cc9c381270141043605d837b031a1af42aa8559093a0d7c3ab88210e6e033c086435f8ab606da1adc01f000a1af46718caf134e336c1bd86db178d08b63718968844b001435d86bf19c632ec65785ef0646342a00fc0970d8a1b0435d86bf003e01cc11f8243004607341398225017a02b404b86bb003e01cc35f8243044a070c1b286770cd6190418585af0336001465b89a719b6198c10680cf05e21d9a112c0970d76007c03986bf0486070c0d58005196e32bc9bc837b2535018e0028cd2803f007c112819b00c604c2112c0970cee19ac18582250646001435f8cb7197e32bc1bd82f115e908961b28df51ba6361c1bd80bb05e21e820dac6c50d8209bc0028cbb070e32fa02fc4f30705007e0028cd3003e04c435e9279000a017c66d41ab800a32fa098c0051975007e04b8365031a01a435e86bb0d7e007c6e98dd51b060c8c1bd80bb16a62d2c20084f3014237b4093c7210aaa209c2ad8dca803f025c1b286bd0262156424e81270646007c00286bd0d761afc657937906f62d4c1ad8b4a803f025c09883650d7a15642aa855b044a049c191849d0ac6362c7108383036a007c11681ab280108b635d86bf16a60ffc5a284371c2e2d0c1f08e1a836b19dc33586bb0d7e100469041278d7a15542ad83650d761afc6fa8d8706f602ec1c181b516a6100409341b5831a01a433b866b025206d43ac880f0e4e0284200830b1631089624e818d00d21b1436186c10d761afc137817b044a0c8c0e4835f06fa0f746768249016a29ac116840126590f76191837d0d761afc1bd80bb06b62d4a1c3c0050d7e32bc37e8ca286bf0c8c24e86bd0d761afc6c58cfb0166053c4aa895306b7100400f4225831a01a435e86bb1bea33dc6c3814f016a0dec0da896512be1d642008aa2843f1c9c0504131812e0d940c680690d761afc10f822506460d6c1c184f31b460dec05d8b5308020284393880f0f3604c471a435b8cee19ac71284f306bd089603b86770cd637d46c387a90616089210fc6c50d861b0435f826f02f6)) (q (ReplayFast.packedGroup 6 0x15445148cb98ee02b40389298918b232c46283b111a5232e1d983ad1195363e83185ef21451c9e39387129b1709dc13d905c9b0f13cc2014d83849201ec9e993c69af71d6c38d807c92af02c401b893d0ace115c0a589569af3464c8de80b9088a36c231ac5ef0c6935d61c181f69ae30e346b6c6f70e1535a606581511acb062c09693ff0211357612481c9278d356e02a80329aaf071c12593c69a9f1a7c33f43d9889216c41ec474d830a38cc0854423866e08ea0acc07908461d340ac49c78a4e02140bf45d3938e27242e989c09a970c6c16f4d3f89da1ae269bc2eb234134c62b985949a5b117c25f84828e6f1cdc3f94d2989da14842b74d258a3a1b4a690c51d0925346634d85e10c8d3456237850c9a2303540a04d0b88d2124a683c6050da50f2e3c193ba87830f0400e83ca9a0303040454cfb87360f0a67bc66319eb19b42d44c6f8bc231ba678c763058d33b62f085a699d3145c234849499c7196c2c94cdf85624a623e5c7cb0fea164c32c8480893311a424c4cdb83e20b8a66bc6a10975334e3a285f4999f19e42d485a700aa0e741e14ccb88ce1252663c3bb0b55330e30f85f2997f1f343c84cbb8af617ea65bc519081a142a659c51b195f04e42864cab8afe00ca653c3470da5328e07b849498eb038c0ac4c738f1e1d22638c2370bf931be2bd85a898b71d043f14c5785520caa606c06d00d630262ba85f489f7118427d474d8e821d325e1c7b126c24bf4004c0090de92f0603684450ee92e1600c81f69703060c06784f30f6d23ce28c85108b7723cc2dd4b77809e02225b9c2d900a207f249ec0c512792dc613d82871fe92dbe0cd80c501592dae0a9807a86c709e41bd836296d31a1c34181fc96cb00f405c83f100b92d8e13c837b277e02841b14b5d96b647c41f791ea96b70f941f491ec96a72d4c77d80b11f892d4e05b80b31d652cbe30b843e8c5b141431648ab80f622ac0d9439783220e5a3edc0b904fa07243ed4b1981aa065c0ad8140913f181c44f4b0582824c9c06e850a95fb00dc0a7807c954714943694a6d84c21b4a535c34d05b9088e178822294d310e40b7808894cf0e7c1e14a658b6a0f62136c26304d9292e2518108947f1f8427a4a3588c213d24f6c14b058603924f5c37906f91d961418394841707146a2930f0415088e1058765252a088a4f3c0c727a127160a781b0935b1a1c34181f8934f4f7c03e49a38c1218024c0ca93265525ae2bd85a6921f0dc41b98349121d257e2ad855292af106c03e49558ca61b4a4a9c64d054525462b985989297030c22b84590ca649fa49ec567038124ee191818d025924ce1b9890f856e4a6247dc1a1015923d631f863d0b021802478c38b07ad22a60d088a891d306cc03e88aba6e21d52451c39f078d227e2bd860090f31cc438c482f8c0a1802415d381036520a61548324904f1bc40d84825a84206c2410c109252a004a0bbc81f017a05da40fc64f0da505ce06081730872022240ec2e70639206e01883c4902f1a04369481582122a4c39648138eea4caa408d2a503ed1f6e12480370fb5203e37f877e84db10ec045426984da1b3c134480d8b4a0f1a3afc75f0cbd201e03d88038f8a1c623ffc5a503f11fe606080868fef030421b808a8fe30a4c37782908fdf05b40b786d28fdb147c0e0439f873e0e7433f443d809a099c21e808a8707099c1c147eb80b61f7698887028fb708bc3ebc7c50edd1eb605a8041049a1eb23e8c0c508ad1f16529805a86131dbc9c588f882ef116c0bb845886070c0c33883088f874d7c1ec47b9831e4c7a3dbc06d25f51eb60339354828b019c0a247a981664d9a3d3c1851c8107ae07c81ea8f4b01ac9ed440780da101a3d1c44326651e8603393e0824f0614093479f830a04223cec1851b691e6e03388aa8ec309f43b04799800a269a3cbc051273504b6034812c80ff019c03f408180ce0202117c06b045d04be034812e826701a4099407b80ce01ea202c06d0809100e036840280fb019c03e423180d608c23c4c82510351df641287f68df7208437d473190421cc23bac8271c7d1bce41386f28ee3209c406476d904e1eda3b3c7a30f2d1d8e3d187888ea31e8c3a8475f8fe21f5a3aec7f10fa11d663f887c48e9f1fc43a74399902a0e623a2c815100d1d0640a87c28e7f20543fc46ff905e1bfa39cc82f10051cde41787fe8e671e7c40947298f3e1fba393c79f0fb91c963f688108e47203c3ed4721901e1d6237bc8290ded1c5e41487a68e1b20a43ae465f903e197a383c81d0cbd1bfe40b865e87331e941cc40138dfe004a37dc6fb00251bde37b80128de71bcc009437d816e0df2381c0cf26790d7e0c1835e8dfb1a6496a46f9868a4b1a35bc07325591ad6039929e8d670314943408f80de023a045c06f011516a634185a885c31a1c17042e38d0e0b8a10bc059042d104e03a8412882f01d420b45fd8d7617f210dc0590435086602c8218843b016410e424380e6090a11dc073047508f6039823c848301cc120433d8d7e0cf2331c6810d65125634284948a1b1af428646018d761802287c6bd0a1d144635e85108a171af4285408980de0222043c06f010d0236037808c8b4f1a0c2d345ad8d0616b22d5c6830b55126e342849a892f1a1424b44938d0a124a24cc685093117fe35d85fe8c071aec30145fb8d76) (q (ReplayFast.packedGroup 6 0x155424e84f11c9a0f7a2e3d09300b2415430d85b310d6170e2e3866d0b85363e2918cca96a710ac7d147db804a00543428683078e34e238ec0a508ae106c22d86550c86392495a8059002a008c3ed9053211641a422480b90e3a2d4c84184270856207c7d08349068e0d14033928d1f2e09340fb904896a7016482985b7050a112405284570836116c32192b501560084011806d071e00342f685ef20c208f4122834725e61b4c95f818b0a4e050c815471d80b2414c84585b7050a112420d864300461c74841838f001a17b42f7824320c11c7602c90530caa41a405c908b050a106c3218023084e10ac40f8fa100ce3e7411d906104924d6c38e879a8fb7106c32a8643084a10dc219881f1f5a3e643ed90971f4a427403384491f3a04545a947db9f5a008c03684411f3a08ec5a9811520de3e9c6c787db20c53e7605580a5004209141a7814103823e5c81b8f9d20e6409c01b82850f513e5e05c827725e60a4c3bb93710f3606147cb4f998156029402c8021209e415c7cc80b91b16110401b9025048a0d3c0a281410382062c0c290aaa04b016482e9057004608ec2ff904d049217bc4424fad8156029402c8349068e07045a99033209e415c7cc80b7030a362c0368441006e05143d48249204a0cd48264b5396a641cc822909d1f5a02e413b818500da11047cdc0371b7d2d4e2248f9b16a640f48368fa5030a019c01b933e9f3716dc1428449004601b41c7800d0bda17bc11e8f9b20be40d401b80b1030a4cfe02d8a530ed14cf699e83f307d2486a99ed21707d6488a908d21107e20f9490d5211a4120fac908533b883601641f2803d233a449c8ed8285016e061402d87090e161c445e093710e0a485414b842b035e01f4800480d804a00544065339a3d6002c1ef533582e2021a999c0ab004200540b18d11068a040a858c037100601f243cc15310f13ed67da90b102a23f0a7dac153029a3ed2998c6d3029605b403e9016a65b176c34e927aa65710342fd532985e20a0c3a65323893a155a98fc025002a183c30683c49c9b3934201531b871e100a98bc0ab0042050c6c192d886af118424087c90fbe1e3c27b814d06be06c41ab8324a62b02ac1b9530f8dd21bc445e530da61a3a8c0a88ed8a61b054c0a68ea090f301f443c80e6a6130a1413b8f610c963d023afc5770ebd4c1630685a6a60315cc2c952ff8156155a97dc025002a16841e352f98c2a1b4a97bc75d25514bc618c862ea5db0d1c1b648c98d323752463c8c9097e132c46348c99192130447252eb9f2216dc7bf52e9a7e60a4a971c0a525a94b5e2db886aa5ab178422d52cf814a18a422d51f9a4c2279c8fc52c78d3618ba466c8cd0dca22b295fc6bd014a115c95f92b5814a116c3078456a55b0bc47b5529fa53e241c37888bea53f1b8c37288b2a53b005401186130c2e07fa4e3c34f138d4a6e1a286d292a702944a95293849e0a6a948c51b0da54a1e47286f111614a1630a85aca4f7016493cc5790b8949c600a802303fa0d2c0fd526d9202499e37888b48ebf1a443af92ce9c9302947245213804a109c2808410a3db132442e4e098d9638221b1c18706c547ae13b8bc2840309dc10051518cf219f40ee514b848608f415b90b7868e0cf2856c38b07c20f5a851c1c5050a08323dec39b08211dce0668151025d1da613d80b50de91d1e28292d8825b075c10b400d880a18cc39287bc80070c8c1248003025a0004006876880071d1c3ad87730e361e94001807aa073021c0458d83869249c23b4c2751b051d861d1867e851b16dc03685ef0392080410687610ed20a3439986329a23058c68850298e8a1f8a7e0c025002a11341e24fb380b2086401480ac9f3f119c350867e9d370ec42ba85929d2f11bc25d4e9388d2159c2b6850d163233a2747c19918ed3a2e35a889e9d0f103421f4e838b9a15cc2c98e7f883e39f63ac87fa99f716a42d3805519f5338e3c1877d19c60b2273cc2b501e60b8a73ac7390be139c62748ce89cdb484c7b083e5243939a678f919b07ca4672731d18d233e17bc8d34e5f99e21ff272dc06f00e6396630a81f104e13956275862e9ca70bac8a8460380ea01cc33686970c05393e34b86469c93192422d4e478052085a720c4e11be538fe276862e9c77197c3ae84809c6b1d7432f4e338c1a1b4a301c6010c06181431f4e2b8c72195a714c1a502a9381670287869c4b1cfc3c24e21854e0b2270fc51d09b6332a6fdc0a900ea01c46fd85570a1d386e33d82e29c2f456c178914a9c1f01d403885171c1d384e1648e118ec61f4a707c4690a21382e17890b69c132da41384ded8e8a1e4a6f4cded1bd240e40a88fc09bdb37b48564e058eba120a701d0e3225a053c8054dfb80ea01c46fcc46f0a2137d601b805d27be1e6a461c6eb0dbe230a6f9c6990c5d37b681481531f6537a60a6814f1f3d379634c84e50c5d378e0e982189bbf0fc42c88a0e944f4e9498881069433289c50c8ddb875e282a6eac467096d374e0ec81db0cfd37460e582189b9734041a780888acb15942ab46f3838a1bca6e1c445071e16dc1ef4db580da110c3ba4dad816a02ec7514da9833a0cdc0a04da7818606640564da38caa0a726cec65508b1366e1278d97839a08ea5f5cd971b361b843728bea9b37327c3778bee9b2f1b9c36f86eb17d9364e2ba859891a7) (ReplayFast.packedGroup 6 0x104c2788f87083a100a441c8990ac2029422c8cd5110e3ad402c8f29004a00541e288831f1e19242ed92eb10d5220e44c856111720b5c2b38efd00b23ca47bf80ab0b9616d44418347069e3444773814f109249ec314869f0639220e2e588990ac222e42b38efd014a220c14d8888910701647948f7f0b6a172c36780b300ce0614011828904ee195c44182491e7608ec11e8335069218e4773814f1091220e321888325e64cb446848b999aa3dfc40f86d31f1e4c7c1f18f74910f029400a8dcb1a021ea630886d2844f4a7c1c88e4d208640ac11388770f5122160528015266921de66a8ccd07c233223d4c7a9089a106c2b385611132029401188871efe3bf47898f75030a01241f18f8f11721b4c81986170c1210ec7c3829f047a3ad42208f4b110a02cc43b8144917302ac36785e913ce3d2c437885905160dec4288f69068e0c641b648878f5211342b385611132221c77c8f7107da3e0c45c85e924fa23d44f38f4691eb02ac437831910b20a2c1bd885125da3d9245cc0a50046185c304843b053e08f47588f4710ee2142443c0a500b20f841f38f231dee3c347bc81c5094a061444386d32066184c30b843b1ee6179414f8eaf00da11042d78f4501660802443c1851e1a029401186cf05ae17a4443814b069e05c41a482a104763abc7a280b310ee010445548878042005408188c910c51ea644c80ab0042005401182d9253a1e5c5b4927d069e040c690846708d21562113d29f072239348218899086a411493e822705ae008400a80230f2e2dcc1a783bb0205089e94f8e4d044e113405287a9054622223d4c391253e3934821841b084a10dc21a9045044e226493e82d7089a159c0558021002a22e41a4834702061ea40a183350a92221c42848b9886e187c1c880ab208a10d494f8e4d2086226493e8d11044e106c21282d7089a159c01080150f52040c1a7887a8f5301646d680f71172229c7948efd1f0e3ad47898ee704ee01b422087a891733be475888b79dc6053c41e48a780b20f9c7968f011f123ba42528277030a01b42208dc6913302ac33a866b0d7a12dc2ac48899e9e3d1c1f38f4a910b016413b82751e35187e0118245047621dc75282471d51089e01183911f42411421a8437084a4a7c2268e4d2086159c010801513ce413493e82d7044e0d241a381030776222443d861f091622141268f0f094a3c4a444c0591e8e3c747a58ef11e923aac0c284a500da110405993291e860cbc1968edd1e6209f46e342278722411421a929f1c9a410c212904d24fa0b5c4f380231f4210dc2268226910f122c43b888490f7221c377887a910b3ad42528eb090ef09241268f06891723ac458828b10fd089e0558d11044e122c1dd88f30ab2187e7ce88c90bc5089e0128021002a008c1e38103069e08ec47a889f0c3e089c7558f0904963cc230fc0ab06e2221c43b8885111221ec1ac861f1edd089e05583711132244445389151172089c1ac8f3491330a2c44c88bf116e089c30f8f3ea09b02ac35f8371003d411601280150d0a1a0c1e350439f1a3d747c083e11eee410681a903d804a00542198491078540d6087856e9c9b4a7c1c88e4d0ac640d281bc249028940d60898f5ca00b029415148d9804a02666bf809900c523461e8887e918b231446883af11b1393694f8391200a3932819c0a50c9e10a422c500587ca158c8024e4da53e0e442b18e4ca063009400a83c70c260f0a726ce4d02260444894500582264862726c56909d239327d4c9e723dd39367268113241d3e6622c86130bd5393605b8005004a00541e383c30d06184c20d84370da6044c99990e110464012483cf5f07c63d52482c9050dbe241a1c8c39121221aa494f48fd8ac64a7a1c8d02b014a01641c883e507d60fa447e90a1211241e482d90a50ac620e422d84570836109421b909b1f5611047268037016224042db8f99214d23f6815886707220f941f486a90fb60f7484f90870ada15a482080b71f52106c21a842511fa42648188441071e4c5c278850b080612243dd880d14a635148254fa9804a0054769c4e9078523f605b841b086e3ea4411c14f21611aa62b183938ace04621c8ced320660e4c94f869909c23b4433183e105e60e447654393a06601647618ed320560294354890507263b542da85d708b6240499688fc872740ac76990330d520e4c76346a98ace138c08c4393893a01647618e491b163b5c75f85b7022a240434e85c90cf212da1c8cca507ba009400a85491c3e159c93b880d25f60f0c75f8ecf1d82106c21b931700da110474f87a91d790bce02c8ec3014a0a1413b8ed727ee3b12177c5b7050a1bd49b083df001e0e4c1c8938305e60bbc35486ff104540ce7698ec7205640cc75f81151da212942b388e4a0673b4c0d281190ac64bfc7694d8b830a029422d80591d863b3432a8e491d8a3b5c6c580bb089216dc00383df0016003c6d840078f5e4d8494a86f5000e0422815c55b253d409e7ca83e31ef540962bc85a88f5301043d44fad8cf219b425b4fa780b23c7c7b08f41038a061422485b7017620c410045e98bd617a42bc85aa83d3071413b803b016e1e7402d82ef0e121c2c164931d0e1a07a4980820c9f4b01b43d34fa18b4a2dca7cec69d1ba93e66326907104ee3e5c08a90429f2f06146df4e4d871e110405585af0aae)))) (q (q (ReplayFast.packedGroup 6 0x18cc1f580050e66229c36987f5023e02ac052805900461e5c4f39189228e472401d80b7030a016c384870f263a1c840d988030542193493185b72145200e1a382611a2240840a790ee8e67279c92644918922158492543f587224a7c726822703d20fa41f280590fea0fd489a91b716b602dc0c2879d04ee0e54173931524550fd61c8929f1c9a089c0f483e90fea0fac02c83f5228e47248fd80b7030a1e7413b839505ce4c5491d43f5a53e393411381e907ea0e4494f8e4d044e07a41f487f5205602ac02c8025002a008c39991dd232e447c16b8fa1016e06148b4803b038a3514384870b0e1e1dac38687210366200c122834703ce34442c690d9078a053c21b8ffa9007052c02c9197110a0d447fd831f029e436419a91cd04fa355a399c391253e393411381e907d21fd48158059004602e439991a122163e840c291550076016c3878721036606dc1bd91ad10060d1c1978885219a053c7f4480381560164688836d219a0b9c3f547f58ace043c910473384ee089c0f483e91c9a0e44401841b084a207421b82450fea1ccc036901c903b393411381e904ee200c94f844d10a1200e1f480a5004a005422c83c50c92176c2d2886b10620f4c2db91490f4e462a3fac27707d2008c20d84250e66400c7e3901d1f4211043d38fd68e6702e401b880287eb0f941f483f50c67411472e43f587d20fac1f28005014a016401186d3114e492c92691b716b6159c40f9033017209dc89a84592492061420d86170c1210ec220823d201e215c8e941e987224a7c72682270c66001405580590ac2159c3999217237e44fc73780b7030a07a492b83f12482229c36987f523e209dc3ce839507e91fd6011879722fa00ec02c91bf014a016c384870b263a1c343fa82a10c9a49642d990a28feb0714122825103ce47542e6827d26b51e5e12e879683d3089c7268733253e0e443198567227e02dc81581e9248200f402d8567227e061405b8059237e02ac3878721036e279c8f8879d06f60fd61738373245d07a62e58e4d0e664a7c1c882270c66159c89f8059237e485c01183a71f420fd48be87b50fea1e044f381e923e11cce94f83911c9a089c3198567023e089c1f9929f0722393431985670ac21ccc8a0881d116e4c5491948b7830a02dc02c87652381229e0528435263e116240ec0b700b24704173879d23ea0b9c73b80592382001405282a30536254c4aa825d24ba4604142820a8e67089c1f7929f0722393431985670ac2001401280150e66113440e88a7208a3f041e1881f0bc20b5c438831d23da218c457c6a11ba9229e2b38059114e44c240ec6490caa001402c80231c322d748ca911d23ee207c7d08fc1016e0a1416b91670bc220741054733844e0fbc94f83911c9a18cc2b38733226222bc4f38b5c915f0164453d1b30f3a0b9c17893152451215e01b90368e67029422c841b253e0e4472682270c66159c2b08005004641147d08435086e1b4c3998857069e2146428886f0516216244cc8af05162372444c4c90982237a42bc39105ae008c7d0822707e60fbc010801502060eec42b487b817201648a98fe5007621a6126880390061e6a42bc5eb06320a24437885310b221a442a828b10f6338c1a382690f22215c11092688e67001436982d7200a44747fc9167016e00dc6a2870b26e21e6c03e82450496052c0a791cb06a20cd486a4633a4aa48641f790412485124601280150922174628f83c2844f0e4494f8e4d2086159c08f929f072239348218561113240ac0528025002a089c22c86330e660f9c1f68ccd1ee2221c1e2931f0ba23ac2441cee30eef0d1c0a045d19132333493e85671df2174405580230f2e0d1c1a78d11116d17462e585a919ee21c42bc85d110d51cce31980a508b2158444c87330eee21dc4438eb107c23aba3bbc0a508b201640128015208a0f144438eb11d4e3ae432485db25ae3aea399c633014a11642b3856111320164012801500ce1ccc65a8f251e5a3bb41f086550c92207c25280b31e463c7479782d7078a09ec22485e1103a1d32399c633014a11643218567004a00540118733078a16344418ef91f0602cc7d086551e1e3d1c0e28041049a09dc0f382930e1a1dda441c899208a029422c931f24fa009400a83c300ce159c4448f01094a061405988a70c9a3e5414284490b6e220a453c5671e0202cc252931f0156008432b8f4f11a223d479e824910fe03dc2a4814324ee229a47ac023047608f419a85f9114d23462b38f01016612940558347069e344477488a7029e49dc2a488469113029422c8015004a0f14321856700463e8432a86490bb6178444489090dbe2432444c06707a616dc7818f511e3206140598277049a4bca399c5670ac2226443b88b90caa192440f888905ae1ccc7b885b71ef51cce1f087331e8d22e67c183e11ef1222643b85670ac2226432a8649103e0b5c4448f4507c23d1a444c07700ce09dc6d687331ee23bdc7bd84a5030a1124441cdb1000e003c1ef473380ee36b401183e100863be40c287331156091412687971e1d1cce0558021002a052c0a781031dc618b46904633814a116432185670ac222640558059004a3dfc66a8f291dfa06144438eb500ce02cc4418f7507160f8c7c786550c923d2c9758f9104ee112437a92ef0e564d84722873307be18cc24e85ed0ab2) (ReplayFast.packedGroup 6 0x1c743254769814a29b414d464b8b8e106c22380a500b2416c212843708b6064c84d8fab00da0e3c3258dc3214e19343cb90708c9702c4036805920b6008c3d593611c8a4dc437a84050f3609f42f68245047a41922e3c41b088e02ac02c80211d86171c2198425086e064c7678e9f071e192c76a85b50f461eac722840309e213cc75e828f028604540bf464b814a116c02c8ec31c92195476b8ec51b864d843b445c780ce01b474f842f1d9d123602c905504ee0a1483590950c964012244c113000108ae33c866d09750826003800103d2082408985690832411445386d30ada009400a903b04563b4a147c0ab00424b641a4814284573b3405b81930ab614ac055841b084a10dc226908d1f4601b42218037045640b41478b05029623a2147cecd016e016482a80a5063e0d1c19782a120fa41ac1788b628413229c20c8007208a00040f4852b014a115c2198425022642340c9844304121224285848d051e23ba246c00103d214ac00380a508ae044c0c98425211a110c1049045114e10cc244850b09d6123437488f6891b1064147c4f3262e40b2104c0a508ae044c76684371f4602c401b8067004a00541e3828f0d621abc93d8ecd00b2415408a8319207621ac42a82091f2d0a3e766806700b24154052845b09de12743cb906b0caa19342e39094800f41140f48025002a100414788a7091a0f0c212800720ea208c99986d290474854295883721b9200e3e987630599001e0128015091a0f0c21288a7051e1004822800103d214ac0038ec71eb212a440186d32666138c76f850f09e6238a401c025002a0f0c2128f59086e106c82280a508b6200c7af880d0222392432a8f0b1f4e3bca401c38f0326016478f8447080202ac01085b50f461eac722840309e213cc76f9333028625540ad8f411b5a47aa003c1e9088e009400a848d078610dc2128001014a01641f58823243e4694803806d032612a4058880308b6001c3cb91e0800f01648d28025002a0f0c212921f0c9a489c14280071b85208e0128015091a0f1c00081e9104612a440148378a1e13cc4324823a5c621c437488669007009400a83c30feb113427184ed0d870bbc476448d800207a4247907509be1cca177c6df0dce2452147c001004a00542468433078500060528025002a000414782ef0d8610cc1e1851d08ad1b0e3618f5707de4822361c3e907c23d52177c28f000241dc7ad9217207a0f94906428f83d214ac25c8001051e147c28e8521004a00541e186c300420bbc081831b0f7321c437588588d87008400a86c302060c6c44488d5099e23b2361c6c31d9a0fbc84046c387d20f84765428f8002029422b8527051e4a3408c42ef9da2423c1f29084851f000436186cd014a115c36486d1257e4c5c21c85270a46106c0f4852b0972008400a810f02060c6c177828f09524c3c47242ef918e222446a428f9efe44fc80b90e9045702dc411400183d21fd4000422784924752000c00103d2089c115828f0a5612e40b59035211d0a3e002852b097202ac052805908b60a3c1778e490fea423c8f88e6f237e496405c8277103e064c225810f227e1e741ca82e7245e0db41a3832d065e22148ea90e9202e01ac0a787b88feb14ac25c87328f2f02e413b87751b621c2498c42ef8a5612e4399852b09720a3c052845700b247c48df84910172064c13b8425086e494480b8db5006e1c2402d428f90c61314433422b83d214ac25c822b0e66485a115c1e90a5612e40b5c4a310c5000611381e90a5612e405280590f2e0bbc2008f411eae3c7c7ad8cc1088e12841f383e104ee064c7af8f5502d608ac22c88eb086e3ab420d883711620a2c1478145000236c2115c0591e3e3d5c0128015089a19241e2822b1ec105ae052845b103e047c0b5928c85df1e5c11381e90a5612e43fa82ef021e200c250886285df029422b852b097201647a58f7f1e52111c0c984a905de3e3c1f185b51eea109421b8f871d6a1e8c05a91ea85df20dc02c8f291efe172c724810f1f224bac77e88e701764b3c17788ec8feb07a43fa879690631064369481d87ce0fb47b847f58a5640d23cbc1e90a5612e476687338952218a115c5db1039089e113822b1d9a3b441f389e71da908ae113822b07d60fa44f390a08457423c1f9909304560462113c1e9044e1ccc3cb89e726791e5e29584b9014a01640118797021e15bc4f3845b08ae19342e187f507d60fa48e49263095220762db88e68feb01642488425103a0fcc8be913f237e49643fa9250903b016492e91812382450492987f588960a147d247338a5612e40528733021e15bc4f3845b0c9a1fd47bf88039df2128c2ae88e48feb01642e1852b09721fd479492eb0952239a3fac4a107ce23942ae8f008e6714ac25c80a5004200547ab8f5b09520f9c7af865508b615bc0b59283108e0d2c1a381031d262c6444e88e302523b7a113c8d9014a089c3fa8f571eb633041f089551eaa1ccc22d47f591b2029499e865508b61fd490b8e3107de1ccc90447f587ca0fa4319920d0e67229c93f811e844f089c0f44491892249041f9924489230fbc1f89256844f14ac0528227208a043c43b856f08b619541c883f59cde0fbc72b439187ca0fac1f4924c844f236429586d3021e15bc95a41e9a0560e4494f8e4d044e07a41f283e909220fd41f283e90922)) (q (ReplayFast.packedGroup 6 0x136c08487350e764da405092fd0bc63b8c0a0848d063e0cd47b28f3705060bc41b481c90462084c31385ed0b5e19047c245e38196042439a872f26e2009400a83c30836178c21b8eb08bc7032c01f8d6902a20204072831f048a0b0c1a845d1887a11e4012801508fe3dc41e1841b2062132c06580e10296149c2e88eb1007e1e642f18ee302fa062c1a781090e6a4dc403e80b50e551e6675880e11df205fc05982f28bc7333420c815f0da517460128015086e0f0a21ec4bd01c202ac01085e30ba23ac421e8ee30286057408c443d81c2178c2e88eb1097a333420c80a5002a10f404480870c2e1e6421c87f511c604a4653889c8feb185c6c788d70252329c44d4799908e363c422443d8196062c08487350e5e174475884bd01c2052c0738047008a3dc47878119014a10f466684190fdd174606587991dc6062c40a85d08f3300fc06580591e4a02ac010814325b2052c073872d0e622a4c38c839702123d940488185066e01ec77c8f37048a0924395d2b31e8d178e25e8ce911aa12e42a4929e8ba300fc0a880e6891b02ac010848c89b702ac010819103163d94771848d82be0cbc0a043dd804a005428e85d085e7061406580591e4a02ac17981b30eae1d546b09337024e0e5c1738f6506da0c7c197835f1dc50bce0a98eb101560294010801502960534441808685b7054c474428d802a008c16a8d74800f4a7c2ad8ccd083200040708025002a0a3477c8185000e0b6c2b484e909da0bcc22683c3110e3dc475880470c9623140a980b30b4e06cc2bd875508264dc47be841d00f90bce7c188710bb221ba003c001253e0a34070800702323d5c35882ef85de21c2003c001253e0a3477c855b00b23c9422686551e8e001c17382f1262a3d9216dc119051b159c2b68f8103d3128c7bf4007814a00540c280bb024e35843ab81b30296054c0448eb0800307a4000800705b60bcc146879907ba136a005c5b504ee02ec5e183df0016004410043dd87ba0f8c24643dd822a044c75f84a91b150a3617980a508b6115c16d800703d2016400a840119823b1c7ab8f1f1eaa111c483819309520e2c7248655261239b47a085b707be1ecc2f18ead02e610ac40f8f59110a0a3412d8f3285e70b6c00082f307ba15b40898ebe8e3f194494045e380ce09dc05a872a87bb0bcc16d80010ada3bca179c3dd05b6001c00081e903120bcc2008cc11d8e3d5c7aa8447120e0e2c2b485e30e3e3ab4360888502e20d2c42c471f8e3e029401080670166010c3959309050609f422c8f531e66106c03e814b029e36a476f45e39eae12a422387b307be16bc2db85e31ec10bce16d800105e61e660898ecc8d831b4c244c0a50876221c22c42f38002001c16d856905e6122476583e31daa13b43ed461f834a187c3958dad01663aaa30fc2770c3d0ff622387b307be16bc2db83fd0c7e3e52325c0a508b2183446242f383d21b04000800705b60f74179864b0da51b0629580ab004a008433a866b0d7a35fc96d84bb09521e64471464b8226329230fc27d1e61178e324863e87fb029436086c70d9a207c22c86130bc50bce17983e309b50bce254844703120ff430f848d05aa1ac40898e9f05e6019c059821f063a4a54173810a8c3f0b5400a802304ca07da1fec4a90a561b3c2238189014a005424686b107fa372c22685e8891b044c76a43fd87fa279c0898ec487fb02ec13b83fd091a136e0898eca891b1b3c0558021091a0d3c1a3834b10b2050474f8ebd00ce371a246c87f0456136c2d5887d076222021fec61f068a0d2442c8ec1049a3a7a1eec2db0002016478f81131d850e5602c8cb507fa0e5216dc00100b20f7416d919d022641521cac7db0da50b6e325803d07e20f74002800103d202ac3fa88510ab615a42b68857016e06241ca90751c621b4c246885905b618941a58d11110a20ac86e814f20012166010801509d2040a246c0b7029620aa1cac877016e15a42ad80050156044c69d848d0da621644f3906b0f3a20ac1ca907d05ce052c1b68345014a00540438fa3091a02dc1a8882b072a053c83e832f2059216624680b701560d1c4f3906b0f3a0e54173836d20f9215e81d8113224d21461ee800110a2216442b48778226424a42cc115022640ea42bc3dd000241d4088912690a3029422d864308ae192c01e83f107ba001c00081e9034a02dc0c488512422392432a805b243a4cec384844b050a20e43ba4851831202dc05284570226424c2468e49212a112c02d87091b6a1dd4846806716a520de178879c905720ac02d47f58c960fc41ee80010fea122484988238d621f6a3fac64b007a0f74003800103d2029401192110c9e40cc38e819308b24854893841b0c2e182421d8443016e08f480091cf04fa0514124829f23b51f6e052864f1f311e8e126807e8e3b15b495a464b87ba001c0009209022642022e3c34906d90f761ee83e503d2111c0038001014a01640c984a90b8e48448cd864b08b6392432a8e6d23b216dc05c93390f2d192e25487f48b8f07a4000800707ca0fac25e81130b8e00143ed871d21110f761ee873303d10f7600080a509c6115a104c2090785001e0008025002a001c1e180a5041313a422b4007800e0004089800103d208241ee85c78952138c43143dd841207a425483dd03d208240039045074e000425e85c707d6) (q (ReplayFast.packedGroup 6 0x1dd410281068427229c0528015086e115c6e583dd0da505ae3bb816b0ada4a7a0b5c16b000104ce0c98ce6800f000405580a50832001c01c8213026638c4113827d242215b422b845b083619548ed80b9058a1c2c9b881c10ca2052c40f807d02da400213ec227000e00040998213007202942b68457083610dc80080b100b61c2c9b8807d02964a32113c001026605ae070811c8267084c003800101c20294012801504fa04cc16a822723e20fcc8fa83a908ae0f0c2b38e1f02d647ca1d4c41907ea3fe405888a7208a029420d843307521c2c6a2848b22cd0ea605880cb00b2465401c802126e21cbc03e807f01d2052c0a8916721aa092c40a91cb041636a417891e2844f0b540999045042600040038419044e0fd420c80a5002a0ea43e284571b9649fa113c0b901c202ac0528059044e171c38e871f07e647049298277058a1c24385937112ae122492d471f817202ac0528059237e494413b82c50e121c2c9b889570912495238ec025002a109493b8ce90785171e80d83f3202d089e07080a5004a0054453822708ae11641e183c51c3e19242f08ce90b3649dc2fd886310be21c4432886d23da0ffc928448b8b4a49c493f881f08b5089e21984250836032c05c904500721064055805b0e121c2c54993710e5e03a443d8277072e089c8048fd50916082c359893d05ce171c40f4227804601f403f81510f4609141248227217e108c8ae448ba0324054244c1931b6903a600a8023101a16940fe8479058603a21fad045014a00545348177086e372a16ac1150425089e8b980cb072d04ce10980070266045424841338426001c000827d08320384052802305aa04545ae83f50ad6159c24d84b90266122432784590c26185c304823d0916089c440887d0a6f0ec42609240844f22642608227202d0fd695a813285ab04541fa413384fa00e420c80ab00b204545ae80b907ea0b548df80cb058a09dc384870b152604949b88397245e1c7493f8567091a4954874818f00d21c0c3ba810905ce14dc1b6831f02651c7620c80a508ae4a3420d865126610b5605c8039083202941f780cb058a1c243858a9326e20b5422b928d083619440a586d300fa05b480642d580b246cc1cb9229083249fc2b3848d248643940c78a4a84fb1c7416a89e704f91c7638f871d0f8b229c24842d5883203840528025002a1f144f381150922115c4a583c3078a15ac24a86790b52097416a47c58ca2106405580a50f8a1fb40e0844d05451fb61a792b28f8b029493f895508b5194605580a50a4e1fb21d4c437092109f68228e7704c70fc472b4213800e000410983a9223a09f432882630f8a029400a80891b3210643b4852108ad1f1632882631b32106421c87688ca3366420c80a5002a021c0458527104645043b48651053d09f601c8fc3016209f43e2871900f6091417947c59f8602c401c87c484fb3f0c0588059221200e40a58fb504fa44ac3ebc1910ec909f601080ab02820c7c0528da922224e4c02c9109039209f405887d7278d0ea600082130196016488480070156008416282770e121dac549839722560ea40a587f11f863ed46d4814122220c7c6ae47f18002001c10983a90296016488482c50e221c1413b80b9014a005404382450fe1208e1f8843722610ea6065805922120b14384870b0e5e4dc405c803901ce039423c82c3104644c41d683a900fa178c7e1911127e243ec379806d106610ac89e4823804a00541e1841b086e01f47e14815804209dc141827d23c636a48e547f581560cbc1b647778002038408b416781560294010801502ce1ddc0434213830a084a3ccc32f06e1084e109929e8d83098414d4213800e000405b803904261f143ab45d18ad21b0221ec01500462da46e042d5802a008c16a81f685e7029414d42138ab6001c00080b70156029401081b3036e052c0a982131f6a05041798347065e40241bd829b1ff10bce055814b0042000400382131f6a050c28a815320020bcc453900d07de0fc480b882320350bce6828830842705340a584190156029401080150112147c21b842b04260bcc0a1843d1cae1b0221ec0a5002a0224215851f08320fbc21e86671cde158c285443d814a0054044851f0d810bce20c8d6b0d81084e052814b002a021c0a680b7007202ac02c802104b609941a3814121ce42fc86790e521960e346a280cb0bc61c2a003c4190002029400a8ccd1eae032c00382131efe10f477c8185021235843ab85d10ad20bcc05980bb1d623d1c36082611b96113415042f38ad2156c0c28ccd083206cc17981530d823ac22e8c0011eae001c21e8ef9030a032c084873b0e0a4a5439a8ef9014a115c95a845b0c8617443cc803f008e3ac421b8f708f33106c9b880cb00b23c9426d8eb1086e3dc421587991efa3cdc1c685e28f33029400a8087048a016479282531e8e09dc05d829289b7054c26d472b814a005412b80868ba3106c39793711df2032c02c8f25199a106407080150046052c4e385270ba23ac421b842b1ee23df4023838d01ca178c036801305863cdc0e2823b047a3c3c1a481ff103e25aa2f1c06b03921bda2e8c03f09b702cc03e443d842604547bf43698d420c2a109c0ab014a009400a843d08f211fc7b883c30ba208c43f68212846312f49684213a062333420c86d30196016479280ab0042) (ReplayFast.packedGroup 6 0x207c7918ef71e8a3ddc7bc84a900150a863638683199210fc462429f8882032c02c929f0ac6174466c8cad196a32f413ec193095202ec13b8db080c70094036827d1afe018a13ec29f04fa01b41508439085610ec66886d2854309f40528457106613a42e88835075a332214fc27d00d201b40338ca11d5e0e1c7508eb307c6484c75c90330da509f6034806700d602ac010802304fa3a84754833504760d3c0a0427d80d201b4052801502ce372c2158ee4841b1cd410692ee81cf032c6d88775093a1cb407342298eae1d4c6b08775041b0f4408440e9800a02040b580070002236408a80a500b2279c10680090ca619342e1902701d21b442b492bf08ae4c5c2938439261a21242d885b71e5903a64f3820d0012045446c895505e602ac010834f04c20d1c0a0930d107900264f38115014a116422d80e90ad2158c27184ed0c2e0022106ccdd07c63322074c0a5053d002646c80ab014a008436982a1069e09841a38141261a213c423884d095217647c94005810205ac08a80070002029400a800507ca0fac00480e90426365489c820d223609b432a87690ad2116a106c059000a084c8838d950196029405c82c504ee1c245498133226e158c22b845b1c9210e4215881f227644cc0b38bc1031642ba074c009000e0fac1f28001007202040b5811501960164074910d220e3eec13e8209016243c420d89e710d24402074c009000e0fac1f28001007202040b58115019603a410689e7227108361f58005022a4114104843313ce3f2c058820d21fe40144aa825d05e503a6004808102d604540038001045203a405880b91f7903a610484250836045406580a505aa0b143848a9302660abc0748fc90c86158c22d4209814a009400a8208855f0b14385937100720abc03f42d587d600e40658fbd2242083413e90f481d30fac01c80cb058a09dc384870b0e221cbc3828293055e3f2c7e280e900da0e3c3798fb8855f091406582c50e122a4c1cb870b0e5e4dc41f580390042008c106807d0492052c0a882af01d242d4897842322290abe87c90f31b5242a2114c009000e0fac1f2808102d6045489c86b10f71002600383eb07ca000401c8081014a02dc0c282290ad2115c22d841b086610e41d4800907060b547fb4229800e0fac1f28001010208a400482af253d0e0e05b865520260b560a990b0855f061405b80390196009400a855b0ac613a416a82af0786106c22682db070604cc81189e71ff90e0e05b80a5252a1c3c6a282a31ffe20347e642af830a032c1578d610eae06cc0a9901313ce3fda16ac55b030a02dc00280a5002a084c1578d61252a1d5c38781b31a8a052c0448087089a0a8c70a838322c90abe0998fa9249d084e82282128453061405b800707d60f940008039000a0204065816b00b208a42b184e909c613b415782d5026637ac10991b885ab156c05b8005014a016400a8d610eae06cc0a58089010e113421d8437237637741c185e8855f02042b1855b030a0004065800700b20abc7f191b902a6260409942af8102158c2ad81850002001c02c8025002a0f0c20d844d05b63fac25486c28453061405b8039097a032c052805908ae106c16a83a9084a0fd41e78fed2386136c43c8441071e1c6438a871b1ac21bec092876d0eea1c840998127055e1014201822906ad0f3e0528457084a411420d845b256a061405b8039000a032c02c86b11c92195440f8419079e3f7426d88790e3211e46b084ef093a1e7a1e7c05907ea02dc01c83dd079d1066224844123890fd6033806d1fcd0f7602c8025002a008c13c827b04ea46c47f7918f10f20cb423c824319760f1a1e7c0b7007236fa1d4c0a508ae106c22d805923763f8c724865500ce136c8de91930e2a112413d877485ab029422d92b508ae061405b8039000a032c02c8437085646ec6ee91b50d6239243b4881f00da11048de919302ce09ec8648d7925de053424e872f01cf0b540734009830a02dc06582c504ee1c245298a93263a1e7c1ea83d100110b5623c84ee841b019c0e2820d1a8a0f346b6427d816200e401280150046169407483c503f61cc420d82450e321e6a106c1c500ce02c46a2870915264c743798109079e026c106422790c220f40718852810300040708119044e4a7c2b384b90102001c1f283e90e66492a113c00101c24a7c2b384b90ab6001c04083e907ca18cc00280cb0e3a084c113800707d6000401c83e900b249848e3901f24be47e4033838f058a1c2438586f30e5e03a48c342278326111c254813311621cf439486e50a8902060008081000e4b4494f8567097205de252886282db10ac75740818002038408c80a50002001c113845708364ad406580ab038219440a5816d1d6a00fc0bb849d04fa1cd49b8808100fa091405a829b1e9509f666a80591e52151c1cb81091ed2062c773848d0da505de00380ab014a000411381c108ae19440b68eb500ce00fc95a8cd500b23ca42a380cb004605dc7c681b509e21b4c0af834f06923b9c11d818b0ee63cec3a1875b0392358400983cd021105de00384a9250d05b666a854702da084c0bb8f7507c63e3a113c0cb0156029401080150ab6159c25c8f8d0326111c25481330e7a06fc39488470a8213c40a18ee702a213cc75a8f8708560222102c03f00ce032c0c284db01661c6438a8d610df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc3d043fd8a360ff20b5c19f02d502960cf80a4807f00fc26d45d9817236b22e8c1a106e5171e0608dca8a8f066c49e45438c1a31ba136c0c104d91506058879a872b0ac41ca448d8c0e32ea114c19f0451122e1a58e5a8913067c3164173809605ca21cc8ff1142240c1e78ded1819108e30886050c1e0f3420a841307ba00740474241882a104c01883a1195e090220cc01d08250ff609c850e87bb1b3c36683d18272143433e9298879f01a40358c56879b08f4018841286fb1bc41be43a98dc221d21cbc66f0cc50e561a2833a870f00b400c81fc87070cf41a183470d6d0db605f86c086c715ec30385a886bf0ac41a2833c86af030404642f78bf218ea179c1a10aa90b6e028810285ab0ecc6c942ab81c60ecc69c429f8a3a1252146ca0f0bb2293213ec3b3076228220b6c03702d908a606e8746842707340fd420d88d21432104c585006508060e9823c82db02c4403416b8a0e1552072c31b0c8d027e48d892b03c22472040c521069e1ea2031c18713d500365878b13097e2c32005c2771b7d002633386610975001e2308480800b07141004001810200040b58007000a002c031800d208a0e9c08a80590412106c07289e70012193422685c302da027c78085b524d905b602c85c3083600fc7768f2d1e5e061405985b124ce0b6a072c03f00ce12f4065805902da3bb478e8f27030a054c05984db08820e3c43c87190e2a1c6c3988d610df604943b687750e42039409982ab080609d41ab416d80ee027c7788efb1b5a09dc220838f02da064c47e8efe82db027c01f807700ce032c0108701041a0bc49b885e31dea01f4777814b1b524c3204fc03f00ce032c0c280b3013e136a006d04d022a032c0558059042608247598ea31d4e106c0368441071e06140068eab017609dc157820d093a12a47228eb70806158c2788552801b0e3c22082090866106c02c82131d4e045475190450046279c0048eb90c86193422689550b6a3aec2e18901050a003445a81af0bda17bc4248ea90692090a031c00b00c60202074c6390b85027e38c93711ac20834084809f079a0812073c25105350296283814280c71094104400b800a02040b58001000e03a4005929f022a018c073816d004a35fc065855b0ac613a4146838b008e08a446280a50d06192c0d84229830a106c2158229012a111c16d8eb6845301641148f1d040a3aaa114c1850196016405d82db1d4e09f475b40a5814a00546e58228851b061402c8f231e8a3ddc13b80bb0952111c6d84229804a104c20886cb1afe231414f857b0fea142417e82f70cfd039e0b680cb014a016400a8cad1dda3bdc7788277008e0f8c780822901ce158c77f8193088e12a46d88dad0856372a073ccad1e0208a405580a508ae39242158f0308921e640734229a06600946bf80a50362115c22d8427103d06c62b486d282db032c0b6838b07c60b5404f809d012a112422383d10452042439d80a105e60d7c0d88f011e060a3477f435f9e9e3d441468f4c836301641bd81b1036e3cb4797855b1c910bce7b68f6f1ed60a362b18e48836302ac052802106f60bc41b181b703620c7c2ad814b02a605340a0845708563a820b6c0cb014a01647918ef71e8a3d8c13b818501760dec11481b70362156c0a9816d08ad002e0038081000a018c074816b022a0004065805900160a34220838f05aa3c8c77b8f451ec609dc0c280bb0a850b560658059008e0b547768ef11dea09dc0c8839705e21c0439a8dad0e5e1bdc2f181c51dde0bcc77542d5808e032c02c818505aa3d0c78e839705e20a0c39a87010e5e1bdc2f180b3038a3cc47558f0905e74fc44f6872a85ab06141f180cb01c202ac052805901760b547968f210d620dec13c82af0452127425481b703623cac2ad815308ae13bc2a98ea70872126216ac0bb030a032c05582770e020abc24e84a9255a0a3e2b18556851b016477d8f271ee63d247b3818507c602ec13b837b05e23e2411481b70e02156c2248e491f15002e0038081000a018c074816b022a000406580590046002c77d8f271ee63d240c2838b008e02ec13b820d266e4dc437b85e3038a3ce4788828d084608ec772831f06bd0a36122825716d63aca0b3c32d0d69002e0b5904d000e0204002806301d2045400080cb0156029400a8441071e002c36586d1051e059c6e5841b05aa011c179836d05ce0a341c18735024e1c0c76c438380b2391437b84050bda0e0c1c381c9038e3c121c3c0591e36071478343838046096c11e42f38d961b3c0528015068e40e216ac441019602ac02c8f231dee3d147708185017609dc0a687b71b6208a45c084f1093a06cc4af8f76851f1b443678063022a032c0528059087e115c2b184e9051e3c8c7a28f7704ee12a477b82af830a02ec6d8428f8d9e1b4421f80ab0042005401188c5053e0a3c19787f50a16050418b8679069e0a860fb85aa853f03849868175108a0eb4421400b800e05ac8268081000a018c074811500020a7c005929e81cf4c3402c8eed1de23c0476c8dad04ee1ac40c580e68017413403181150ad2158c27484ed001606140c98efe80170a84369838f0882008c005841b165e1134304823d055e0f8c16a87db1e010b5602c82d5072a3cb216ac38f0882081430f8eb709520ff2157c0591e463bdc1028eae8017029402c84590c96) (ReplayFast.packedGroup 6 0x1bbc6294509889a06560ca86e50de231220cacba90dc62eca032cc4f0dca2eb201ac0350e5a1d6c28c850d0cf219bc333845d1a2a1af411083f90e5e0654032863d0a12090c0e685ab074e172412286d30e861b943708b9716aa2ee43c98bdf09820aa436c875e8e871d0c3db86ef17362f8c3d4928a8f6f2e2460e8c950f530aa495585770d2238d23a1cbbd0dde319a2fbc5770c4e17da284c221048a1b4c3a186ef0dca2e246338c91055217242ba8c950bea1a4428447438e861b845aa8bb917ae0aa434685750f1220142fa474397b64a2c5de8575055217d42e4880517c61a443c4428d8e861bbc378828c8e871d0c37186e1179d1d0e5f686ed17a501960328243039a1d0a032c6bd0a321d6c12286d304a2113421280650cae17242e587b70de21b946318c8119062df43d48c148f6f1e943db86e317922f2c5c9862707aa0ec492347b797b62e6c9458be30f5315d474d82a90d224c2a3d2cbbd0dc62ed20cac7a103291e8e0e685aa8f4311343cac76915ce1b9455e479396aa2e5c4148cbf25551dce3e684848ea71bbc3788ae28e8f2af43768ac28e5f0f2c226872f0dca326a397d3cd17c90f2e39783ca8e8710942d5472f8dca4f021e5c3cb17991cb628c872b8a1a199c35e8ca68dcf0c3c71045d3899612fc60143cb8dc62fa2195c3bd03e616aa01ac03505df048c28c86bd044201d41fc832b05de1d1c3a9875b089a1cac399863d0ba61b4c12a86e707961b943708b5518ae1e4c21287450bea15c42ba85ab17ad0f2e091872f1712314c4cb872d18ae038c1818791061a0f2a397c12307f21bbc5ac8c57084a1e4c3a285f50ae215d42d58bda8dcf1b9c37293c28e5b2e245f68b3f18a6265c1548c57061e1cb2373cbe9189e2e1c4c980e318ae1e443c193bb061a0c3c1818b3c8ba71a0433486610d060c2c2e986e70dc21b7c227899501c63142373c7430dce324c5c585750e5d1d0e5c48b3f18a6327c4cb82a918ae0c44396c0e30f221e0c16445d38ba61b8436f8c988ba74eb464e444f9a8634d436d8d4885df1af428c83470da61a0403a844f0e5a113417745098f122012195c44d032b065437086ef158d065657886e5158505160cb80ac806b065409185190d7a01d41fc80350e8e1d4c3958733028a1a0c369825104aa175c2e9832b0a1210942d5866d1d2e1aba397cc5719a61e4a195c2210e5e1cc462b87910f261e543c187450e9e1d0c661832a8e870aa44c28c4519122f3c0718359059205541c090668e632df43728b4c8e5f321c3728bcc8d5f13bc08c45d395662af42e986eb15c9174e570822107f22b9c1ac83290f261d146618ae30a13178421285ac828b1d4c39980750e8e1cac1fc8509084a0884091875b028a1d4c39985d30d5e320436f8c7e8d5f15d42fa880b0ece315c5be86df16f5174e6218983190e31f45bc8c11179a038c1d8835920f514263a385d70d7a146428485d30d021b4c12887730d2e1abc32086570d5a046a2e9c28d0dc20cae3778bd2851b32243728bce828b2acc56f8ae10aea17d4405876706560a941568aad06161a6c3974035832a146435e83470da61a0439886830d0208cc19b813f068e06542158409044201d41fc841b048a1e843968033015e031c0628451006a09cc31e81df00a217ac0a28743051a174a3d0c68112091e6e26584cd18311e660718487257605523bbc803090d08160d78154832b065437186f1176506b62628c3a83531b7c5d84195832a1d6c3a38753084a1ccc03a872b0856146435e841b048a081433086d304a2175c3b481a90de21b8c3748bee83531a6435786f10eee08b4071903f20b2427c83f906f211e06b40d48283088e4bd2357c6af022d1dde26584bf17211da637886e3158d08163a387530e66142435e85d70ee61ddc10286cb0ed108163ad86bd0da63a5c2778e5d1a8234347378de71d1a367c1c5844704091dde25e84b30c891dce34087699ba6090a3adc1d304851d4e00d82428e8f029c121802d02811cce06a81028c8b132c26684bf1809175e0cb81c0832b10ac28c84090d7a088403a83f9083609141a3813f06720cdc11986d30d021a0c399872d006602bc01a80c7018a109422882730c7a077c02885eb028a174c3a1828d032a01fc38c8a530bae054c49245d79b2a36245b28cac832b33fc6878d1719f22dc40ca8644851b038c2eb828d0aea17d4402877d0b320ec449147439a8634d46a48d2f032a0a1c322c44b0c8a4bca0a2cda51ca23a546898e271d3a062413c844b02890a363418681051a26322ebc6830d02262c4b685d713211cce33086810836005402c8103061610943a3874300b21a043a9875b01c6213c4208733062200023adcd431a6a34e46938d3b194a06540218283088e02c40a2475380b233fc6728cf301c60bc44204747912a1b7c44947438dd2237a399c05909b6210466282f119691cc662386df18911cbe57286df15cd1cb609e80ac8e5736a40ce8729804202b238fc483061a1974164471d958a1c0636f8ac68d8702dc415400384f2000a360c0b311551ade3638e088d6b0ebc7414651816e06ca111c28304450e0e33d83828187030c0e0449180821e8a1c8c3910921192e28c8e868c771a147cf4633837e34a2316c0c71b3915960cd85648c3f033c6b245e984fe1e92203c445080d178e140938e89b7)) (q (ReplayFast.packedGroup 6 0xe1452148098dc6202440581e10f0a1cfc6c983b117e1214e0ab82ef10561b943cc83f910a6038c0a5886100f20e143e083ad172921863728ba110bf07841e781570d7e1cac40b8413006200741d0810303fe1434825832f0db2411a415c79907f2055c20c82ef01c6217c368850125320adc4158079070a293a415cc31105607843c2873f0f8e364a42fc79907f2055c17780e302960f3c42f8079070a1f041d68c1a90bf30c40f08413006200741cd810303fe41243e3c3b117e51e660ab87990a2a26c437189a88f33055c17783f910a62164071814b0f321b9453b83b30dca0f3c0ab86bf14f6205c209801d07420e6c081850d210e0cbc36c907a8f330f3c0ab885901c6052c35f8aa5153a205c1d98a7d0de22a5c209801d07420e6c081850d107a42048438123065e2a44250907b06fe1e623e0c0e308421f043e387cd0ea2121463a845d0246143242cca8b0dca29c2429c6eb0dbe213e96f8ba700f22f6c1c2c1e107660e12177c15706520bba150c031003a0a821abc5770c4e17c2177c15702960fe4380884f0aea214c1d9885900f210843e087bf0efa1ce42c985f10c360d5c20983c10746403480882ef0b621b54575485994c21b9452e4853959e1b9455b484f957e1b94574484d818e0a6a425c50d107f199c369483b813e0b5241ccc290dc630d2405c82b0dc62c8c4058a8490572a2c592880b83c20a9c1654809984e1b8c618480395d21b8c56f441982ae0f32194c419082600c4150c3a307360a82155c3c30b55055e1a386bf0652055c155871f102e140419f92990cf60af415b8373014e104c00e839b011209c467681fc8feb038c3acc8030e871bac3a1471f8b161a9e52d85f38dca28122c5c6eb0dbe281a27fc7fb0ffa1d8c3ae82cb0cba1212218c75d090d0e1616a8e7d08410aae15581a90d0210c40ca42ab8652055c1a386bf05561a0440b843109fe14042f983cb04420fe43ca8793181220243ac83850b16262437289608b170fe41108793181220143e6878301c6162c2ef86970c52191c25e871e8b17038c1fc82210f26302440287830466162c35389fb0dcf1b943738b368d4f08cc15b914b06d61fd22c5c3a30b150e1637886e3174e0ecc20f42ab85561a0c21885f485570ca40ab8385082600bc00e839b02060aac6468c9d15da30cc4c883b30dc6038c69c843119090aae37486df190e323c5778c3513260aac218438584420ca40ab83f90bea145421886670a1a048c38086a70e560e14401c9990dca259a1c2c38517b230241d9872d90121d6420f438581c61b946498c090766201440587830f9a1d4424281550cba0e14164472b974a1b9461b46a78dbe1bac3808ba712d22f6c1d980e30aea3024402877d0f9a164c35384868be717842f983a9049e16a41d184128be715e42ed85a70a3f0e6c20944398af2176c2d444318a2a215a1e7c477027e14321d4c6410cad0bbe2ef880282af146c09c872a806b00d4341842710ad00d601a832902ae0d1c1d4843104e20e1c17743a9868e213a0abc347067619a433d88570a3e10c421685f504e233b40ab4329868e1afc28c884c85df0bbc0ce9303254a2102177c1431265055e19d82bd10a607f209ac33b033a050a01ac5f30d7a146409a803502ae0ea448b86e51175055e17781571056211a0abc03505de0f3c11081570652113421c43298de21b8c460415780d2019c41f888f1116303440587510ece055c194837f11190bbe2f9803500ea1cb4177813d08a202b441d86e310710f3e03480671122212c46d88a518ea31cc1e742ef85de1cb2235c523084a124c23584692605215e35f8ca6821b01d4249849507360432429c01d260521461cd880d89d6124a01ac0350be717cc406834f0a4e1afc369868117d6149c1a7884f8d7e21363698681108d212642486e50dbe2f12424cbc70dd631e22f9c5f31019211e22685f4908b2834421c6f113e117ce2f983470d7e065428f88170353210c37281a890872ecc3758c548be70d1c35f85f317d61a04369851f051917ce1a38221108611342f9480797ba1b949d045f3879617cc2fac5f50bef1ba437586df17a517d62fa86e50de2322a2facbef0dc62f422f9c3470d7e0fe440b842d108a17cc37286f118da318c4c4846101c617dc25e84830f9e1d1460485f50f2615c467645f78c52320c2bb85f5100a1f3424184c1182917ce3d2845f100e2f4c4b08bbf0a7217cc07184f509061f8c25e87450c5217dc5e548078dc625a45e380e3100d17ce3e787c90e8a1f7c2f986d509e9211627284b890871afc3ca851f102e1c0642186eb0e01210e57986e51589210600e81fc907b138441ac699096120a6961882890671d743fd483187460e6c2d3482b8bc2208e121881583b607342d4480d848600c49814807a4ca4adc69642a3818e0a8a401c6970b811fd634086bf0cfe42dc34d83728fe31e0c16647ed861e278a3edc4c709a22fd23e2c033057e1ede239867e8f53118427d92b709011d0e36f89688e5f198436940358d7a146401a8135869e04d4369863d8d022faa09ac1350a3218f209ac0750e5e02141a781350e86090a3c9c7930dca1bc4640479397b61b8c5e447698dca1bac5c5475f8e3a1d6e3b486e515cd1d0e01181cd1bfe09ca397c519027218f6939850c806b00d4284863d17661b845d7463d8dca) (q (ReplayFast.packedGroup 6 0x19e433782148b9308f494c4215842a17223bec67b06751d0e18a8a068e730e6c396c05307891b9e3788986854318342bc85db0b4d055e34e867e8107055c6c94025908e00d423485170a1a17d42098031004a0074274810c80cb18341504035806a019404181948d6b1a0435f82b70d3619fa16ac2d5047913fe15b8342884707844cf44218dd6130c5da4035806a01943078414870b2dd463642d58afe1e8a01ac06501060e14340803505aa08b420bc6bf1b050f7660f86e318250e160328329810617d2165c055078d00d601a806501060f2a01ac03500ca0b2c150930285970b5401a832901c60e1437286e3089a1e4c2fa8a750aea078443082cb10660a9c34d8b12870b0b5401a83850652109c226879307ba21640f0882b10be13fa1eeca7d0de22a5a1c2c32900ca1a9401a88470dd61b7c1fc84170542213a01ac14b00ca00d420a432f862a27f2194c7a105ab019420a4083889a1052032c2d500ca020c308860f07ba0b54194838501060b541fc84210aea108c0f086b500f2376c19746b58c1e30943728b9c8847184454686e514e510863068c4d0dca2eaa1c2c0830c22183c1ee82d50c1a108c1fc8a5f159a2b544a18ad915a601e42ba83c115920ebc21090110f7e1b5473a42ef8442302216ac0830c1e18441fc83dd05aa1d0c30786cd15820e1435a82ef186a1b945d146b58c1e18343668c2d00f21f041d68c16870b184453c42d587f20ccc1c286b505aa020c308860f07ba1834373898f0dca258a243ce13090d1b9e35a8333070a020c30686cd07f201e43e083ad0dce1b945ca46e781061b3419983850d6a0fe403c87c1075a183460d46b58106184430783dd10160ccc1c280830c1e183435a86e703c213fc1d886e50c1e2e32373c6e517411ad6307860d186207843e384ff81c613fc6c9443188621fea1c2c0830c22183c1ee8333070a1ad437186df0dca184453d850914e91ad604183330c22183c1ee838514fa184437886eb152e2a94284c4ed0c510e16306861107f21b9c39c83851272142449f4385876618441fc80e30d6a1b7c1c28e7f076615d430885930b961cb4402835713551cb63c187cd090e121425e865d0d720c3416443858e5a0e1235ac611154218441fc86b515051ce6307861115122a2c1ab88050efa1ce453f46e78c1e18343088a87153a24dc54c80e306ae20143e686df15362a041d692ab090e121454784bd08ba20d2284c357100a1df441d43dd8d9a09041ee4333936a1b944e542c7854e1a4c37f408f8b5a16a41de8caa8107020c284808e837b0a9c16341579c4a0b32041c08f02ae06f4199883d00470d2428c813907a2143433c867d25460cf42d5842f047a05ec04180231d1d120e33d92a28667023c22680750d7e023c28c83cf037a1a0c20483f90f2a17d41e586d301c6178437388690dc622cc241846f0d3234543238333061a19fc2bf857900662f2c1de83570b5a20140ef87f089071b8c5c985f50bc21e943cc845f0d1a13045898483054e1f243e986ff0ec62192434c6e70bea17843ca80e310962f4c2fa85e10f4a1e6422f8d2d163e1f4c3ae82a70d2a1d8c32f8865859615c40ef85a88dcf17d42f0879510961b943788c1501c6318c3cc845f09823814373484b89ca1a643314799863234620dec08f0a321e640de883d889a08b641e822d12c120f637286f1131106f635f83490272212a041c083037a05ea3ccc08f0f3220f2429c74f1c5120f622683ca90731a8425a479982ae023c3d08519107220f442c882b0f32078422680e310c20b2c1538b1f0dc62c4a415c6e50de220ac0f0844d0de21b9407188530dcd21662ba80e310b21e640f088470d3620cc22688618f0a1cfc6c983b110c21b8c5c94833859a0b2c186865d0c5e191c25e85cb090620cc2ca48618f0a1cfc6c9885f87622e6a3ccc6bf063e1e6440b928b0dc6113453a4799889a1e6242cc6e50de2113452448538f0a1cfc6c983b1182920f6226879290731a94423482b889a2a5a404c5df0c8d201e33e83428e73173474d46d98632191a2ccc2a7061e0b1a20cc1e10ae60a9c1878e5f0b310cbe2108e7d0b310bbe1d980790f81023e20c83d105de023c194c9770dca2572047c15706520bbc39c88070dca10641e881570d7e06a40ca8a73173a2eac28a841300f2078440b8031003a0e8404781ff0a1a3f6419786d91fa1201e177815708321ce41e88c25151a313403c81e1189a30942098031003a0e6c04781ff1fa60ebc5ff473995b21b9455c42ef88320f4417787390e87264c37289648e73055c194815708320f4417788070e861ce440442d583c20ecc73f82d48e730fe4405882b0dca258c2ba81e107660b5420987f3006200741cd873903fe45ec36a85f09057202c4cc898f12d207841d986f108260b544c48031003a0e841cd87fb03fe20f48bb917b0eba25f422f84a10901202e4ba86e512b5202649f86e512611d0e1e88742900f251c372894087a3146c1a483d085df055c194815705de2b04071814b07f2201c4048a7900f2202c37283cb17aa14541d987c09017323c1d987c10a2a0f2a404c157107221646168c350a2a217a3b0c3a10ec1201e352880685df055c19482ee8f332a943718a94870b2a941ab8a9e85df0bbc071841902ae0fe43cc882b0dc6214c36885150a024a6415b880900f2) (ReplayFast.packedGroup 6 0x1d92155c60d0af622cc00d8031055523b6065810891d735fc00f48e987421042473c04d1a01239652d86eb140d238e86c837b2165237e185831c91bb2d0c1d68b4491b7451c7c791fb0f3a472246ccb8b06aa2d0246bc4bd0972108246ac57b0c1a18040e688b291a30f8c7bf489d8d3e0aec33f488991122272465c35915ed231e4f88315136d23164f189ef06aa281a460c8a72732273a450c8a113ed213e42789ba9177479c8ba824723a122de35087b6916708ec30040f181e200ca455c57b0c024fbc2d442b385660ad401942bb85720aea3fbc04f0fed0aee15d8032914f0d741b089e4914b000442e48a1862a26f244ecb5706c22c7244dc53318b1226673c82e3056600ca257c4af023120ee41d89be912b468c8ef8f5d240a20dc894474393961d0c52d48938dc627ea07ac0f505c9224666b84ee90c30d641ae8afa899b13345cc8bb109962f42266c861099e13345c9488f97de2e6c2678bb286f30ddc1bc911e911b49a44f7488b968e0d84586488986ba0d6458348878a42205a442c0d701b219fa441c60b0d761b4a440c19b0aad1b6634d86d890ff146c28547ed93961fb45034829a7560d64414487d85520a9c57f48598bc217d241dc83b13f521464288859139121a629086d290a3214443444c9973613245de486d90da1a941888644885310a4369487b827214420b6c24d02d921e63728af290df029c1b9486583c226ba407c4531195202e785914f22c245ac41b90f69013117c516472b87661caa3f1c6e515051f3e60e86e5172d1f1e60f86e517311ea637289f48f131b944fc46fd800222b22f8c5f1205213e2104c69d0cfe160c104465d8cba13da347cbc5061e2cc232fc2a70d1e1e22011c0230be918663ef80bc882f1db438a43cd8c1e105a1c2c69710110bbe708848484830f343bf40978d2a0a9c32f408383c226c2011c0230f26008c1c287e3259209040be83cb012e1e5419482ef0a4a020a177c879051a0f2c0ca83c108c20ecc1ff8d930fe61f7c27a852b004a0ecc1ff81f922f1090696487e3070a1a0401183490d7e0bbc29286d30c3209041e58879012e15443ca83ff004a07e437e87a58dca292237ecbb517a6108c29c918485df4b243f18385069209041e5819510f2025c23083ff0dfa0adc34d82ef097a4bc237ec5750f2a025c37e86e5176a2c4c29c87a88dfb1f1c5e943858d02008c1a486bf0dc61bc41c285250da61f3c30c8241178e2e9c1e58a7d07fe4b2456381e10f4a020e37e830d01051e9637186f114fa2b1c0f08bc70f4a1544296802503f246123e7c3850a4a0d2435f87ce870b1bc437187e3032a0e1412087e386921afc29387cf89020a32120c17d04811ea63d48a3e8f8f31b454b8575166e318c2cc8ae68f832cb41ae8c6c8b33078415384650d2a203c2cc417d88de1a640be47a9854e1a543c4408389ba1f1c66583a701c2020a3a2c0f709d61252240c60f102d090609c8349090219bc33e9299040209043e0848306320c1a120c51b02720904287448182720d2465987c10aad06ae1d881aa87a340a42f841ab835602f21abc1e103790bbe1ff83b3000e1ea43e781230e8a0bbc94c40238bea008c1e8880b06921afc1e5828d032a1fc428d809708c221e41ff8481024649bc3f1874506ae1ea425e887a86af0a341d3886f05420d5a240d2c9051a1784306834910ca120243dc62906ae292243ccb9f0dca30aa20fc30f13f5008e405819507a2008c37886e3070b0f2c1c28ba7083e2e6a419c5a700aa07da408c6910117117c71d40238bea0d2409c80230f82022c241867d0ce2155c0bec4e5096d022e0be808a8f9b11c433f43cd8fbe13da0d5c7e10f9a001a045c1390d7e0d242fa851b0fe2008c94f83cd056e1a6c2e4801b0356022c08786468fb719c4323448386e60cf216ac199023d05f62fa8319069204e440580230a3617d415b869b05aa16840d5862f022205f2240c483090216a21e6c6130692120c1de87db106506ae1a487c10d7e05ec03792b1121e0f340d542d585aa4a62011c1390a36008c287417d869205f221cc60d08711d0630685ac89030154408441f88c20ffc26583ad0902107c3a087ce82fb219495185c90b56006c366808a817b118427b408b82f205f405e808a85ab0b5411e8877803600c41e148718d0615e46a7486f98560eb460a48338692219430985a70b520edc952883290db0c54586486993660c4c4da48658cf615fc2e44861975213445c7485f90a221664f0830f1409214618a8311139d1f0605487c0909f0c544fa483b862a291a3edc0a308b5191656b8ab906262aa2210c4210c8a1f6c41d483d90560cea210c84f084220f2427cc39188e13245fb483d98261304630483b987e13145fe483580e201cc19f4833869220ac01981370b9120ae15e82bf006507762bf81dc85070a0c105480d8d0638ca405c68306921afc29286d30c1a0f4422a480587fe107a3fdc5dd1c9d1fc630688168907169c24185ac8f8f119c26e84928f83068495843d18d06184c20b43a38746169a011c51b07a2090430980228f7f012c04340358c22215a012c025006a1efc20a852326060e8442847bf806a11a428b80250f7e214420947bf806a0094212851708d220321abc6e506ae2f2a194c1e11351009601283288f471a7c2c2867e8f4314e42978c60842b)))) (q (q (ReplayFast.packedGroup 6 0x67c53a400595ce139c5738603119a19b495e854b033e06840c08567089a156c34b86990d361a2433786d10a561814321849324ee17ec300861b0c9a188411086d1092649dc24a80530b8e1ae416b80e1061a11e434086a512a2091442b825506c60f141c482cd000a01047a78f011dd23db475c814f0f59010602091fb23ea44847ff83e909b10016002803b00821b742ec86c28dbb3ef488c88ef2201176605b805b0e124cbc2ec814f1fea1d947ee45d9a1aa435c861893707d211045324041807617646a287110e0a0a4c13c8277220a431c36e8fe0800b20a42ec888d008220b400286c0905b3bf456b882d1df122367588eb515a620b61f384a518010016033814f1db63b8c77285b508820012414ceab1de23b7402086dd829e1b02166c2cd139a278c4e7882913650b3636e877f059a0cca36ec82d0f1e1b744468a068dbb229c36e49518da2124c24a82d701c249dc1d3830d11561664575895115db1b944fe495192a21b944da4951854e0b243c2873f0dca27fc211895095d71b944e7459994a2281c4f18a4f0ae629044e58a3b0b3226c2574c9f10dca285a573c6990cde4a3c2ab88fd033e264a572c6810da629cc28e928e95c7139c26e855695c313b4272855095bf33ec1e048a5861a2292466d29f119a00041868d3e905f01d4039882e95b32adc32044f5802e00a40fe43d187fe0f4427a4acf958601bc00b8073005209a456781fc95af3be42da8eec95ab01cc03882b706812b3e03780730c2a2b3a569ceb10b6a3a9a567c34704dd2b3628a85109593053c0d94ac380e601c41a28cde811f184c0474ac18c26169a55fc611102d0afe0178237057e227c1a0813f08212ade0398075113d02fe13880bf011107ee31288ff00a207ea555c30d022d2aa69ef8540954b09140fc4297a7e60a5a118c23115431a042fa48df8cc219a434086871b4e354c46f47f58caa36ca107c1c5041d08c611886810d0a06a2118caa1046206fc34087f495431a1c3408700953f1a0c34283c086530ca45214a9d8d0a289214ac6e105292a6e02a81fd153300c41e34a97889a0f02082c10513092a569858592952310dc1e0442f885e0f22547c0c1086e2dda546c573058d2a2e0c888ec8c8b19145144a898d922a1e0dd854d0add1e6e625879b18fd134626784d0950b303c3cd8bf889a313446204a838cc2199c25b49b78dca31a2491c9b701c6248a2f8c3ff0be107ee11b823903f52a068d282f1240d29fe06a80a48a071a141a78aa287430e8428193029037006c40d4a7d8c2a07c48124a7b8c2a16a253cc5230776124a45bc8b700650ff620683fc8497067c125421f817209d410f47ad86f609e43d64a7783962dca53ac469132529ce34286bd0a2e1b4a538c5150a42050a536c6cd0da209ba475c8eb0736007a46ac05309250c961b082ad064916062c088d494d348042da919894c32f8c5a88361162d297e062856e94bb139c3314865949a21944e44a5b9c8e02b2525c03b00b91dee390877a947f3cec79b83e71e7928b610e821905fe075a1e9c3d30ee901ee01b807a94133c5c1f49180940b033c097423b9ba608ea4f6c4f102851c9e274856e89b302cc4f5872709b1134e25284d293d700dc02e49af803226ba4f3c2ad064d271e03580691f6126be01783c4858300c401782c1073d26ae4cb919d05e248024cbc2ed05d646aa4cac6150b4d221e1a7860b110d074e0e982169303181c4c04993881a23ca4c7c0e31c41263605c92e900b91f6e3ed82dd0d9e2632459c2b3006603b416f451b8d7a146c40b42ab8b4e22cc21282aa931b33d4323498b80aa0cf23f2c7e509ed01260cb814080270e3402480129313064c25188ec930f111c856498588820e3c1eb41dba60e08ec0ed85fa8ca315740c48650930703042158089003a10424c0c57b0bf925f628b820c92ef0bc490148678de2219a4bac355277125b62928ca292cb17e4209496385521bfa4afcf1f0b6e3d5a3bec95d046e1df24aec60b18e1251e34c894691ab181446a40f5869a03d243dc51b10f51d1629287448657185c195495b8c26331a248c0b50921192e304864a9137185444d48ff868a23fa4abc5171a15254e34d83191c7d252e0c288ec92132424011494789c2198a4a1c0e3277524fe1a586d2927b014c1e1493989d20a7a49bcee721c61d94866493380de01d421f493180e201d428848d187223dd44688f8e9257498492a83eb1f1922de15d88b685fb0bf433f486d90da2c7c1888ac6924b249455d83111621249618a8313155524765a08bef061e2bca48dc57d0772169a1bcc37923ce0e048964003816a000a48bc5ad0b5215f41e1486d86260c54557464590da1912488c67b0cda0c12155c60d0af633ec155446d88d211b496c489b8afe07b42d447a18f42226c63548d991b22fba3e6c6a10f99243607b81bf09d215bc0ba822909290d7e1af8199090517ce3a185f30dbe1d0a484c6bf069221a2483c0f71ce124161ea8c6891ab18e42fe47b78d3a1eda155c8d5055523d6038807325310cf603a88f48497068419e4247848e47347fd824b22d1091e4828247049a3fca482cfd70492457a051c0a30535240e0328412915715ec2d488ab120301542d348338c1a176c71541cf8cf6073c41948ff85620b7a47ec0a708ad23de0168b8491eb0e6c01948ef8162) (ReplayFast.packedGroup 6 0x1a143438103002a3a3a052c6610cd21a04343830510a2074c67e8e2d1bae02c41788282804f082c30886cb0022077c13880210cd20a64122802719ca193403380b109b627ac6a4814b0e12029468f85471a86112c06f8d1b031e1dd414382851a6a349c0cc932100b2203c0e040df8a8e36a42278a16814b052c033814f1a3636a469a8187050e1dd45e0844b1a7a02946a1402784161b2c364824501be009c140817f01d50a0632686550cca19843658611022a1704453822304623a4204ac5c1114d009e67e84db029603aa008c027085e093c30882cb0d061a1c21784f5004e0e1c1058011012a193468b844b0892343c21e8b6e812b082c0088095070e10bc013824f0d6e091431b8df509b6106c0a584130c9a151c1408e8908963a02140c445083a399a008c027085e004432686650caa344c33085c11ba2088a008c245016237d4013842f049e1adc33286110836004468186550c9a00f468985fd1a2e104c684838d00ba1c2499783d91a09004620d8027085e093c35b838700420914321863708261b6c20e8dfd0c9a399c2f78281006e019c02e84db0e12052c3b5876d0ee21dd42a3822f0c6a3984008853b080d1b6e342868709b6052c16d80eb1a7918de12786650c2219342fe442f804e0e1c36582990c2209141388cef00ce02c401b820b00ba136c384814b0c9a151c6e78dc90896064c3ba8287050a36e46d5819900b231da144c04b020503ae34286871059024e02786830d0a10ba013c09304be094c6d7806f070e0a2412287f50c9a009c4148dcf0502370422480ea8127097c1298daf00de0e1c1448245012602543fa88290f5a03ae6de864d1b9e373433286610c8637042e0838b07b216c407587ab0f62016410c93690e4a2dbc0e193c70c6e372418f86db264236e23d6c6830d0a2a421c3c387016e02c46be93cf19d5178e0298102885f0e6c21743878caa193433286610b821954414864d070e37446e68dcf1b8216c45084387804e1954414864d01d6093c1118e650f5a3a746f78e0d1cee0b9c1c584490bc616dc3e1422391962842075cdcd1b9e36ac2d98a10804f1a0c34280270781018634186cb0d0e0a643088dff18ee01bc27a8270804f19544148611048a106c21b82cb049e37d467740218d061a0434382990512006406483871122018406a8021063a043c07582e7004e35446be818b0e0602dc94a870f0fea20a46e689eb144e33bc6de84370111009e01780190d061a141e3889100761a1c3408021063a0b9c030810f01aa1a0c1c380270fba088a013c0b70caa009a3eec6870d02008418e82e700c2035444887dd0d06377c46347dd8d0e1a04010831d05ce018408980d5112235cc10587dd1495231e1f78a4b0e122a4c32a87031aed088e3f58d66804300840e2c6551052037e34388c71245009e3418d7d1b4a377c6ca402192a2018406a8d5f0d0e1a0c1c38db7005a037c0d08e3911220084013802d00c21a1c34183871b6e03546af80df1b4e363405b80c9038a1c2454981331c6107161058a4a81bf198433483051c5a085c6eb81c50445018644886870d060e1c06486690d02199c4a8818101be065c08b831d05ce01846918d7d0072041c4e6c0b713434a5432a870f10520172030c9510cd2199c06f86870d0222440cb8117063a0b9c064803b0caa20a44d0870900c126860c08a93020d254601080271bfd248e3408a1491df041c466d2950e1e131e030820b8caa20a204dc2e7013602440c8820b1c960bec6f344c38d02131c54e84c3148d131e3408685097e131c51448cb919616cc2da8e7a919737c42d88de091231954414865519ba1a1c34183871962006401786810d0a0f1c6648591172a1bac60c488d8d021a1c18e8851198120b64918a0a905320a44168e651cae221e1f58cc8905b1994330864d0b8220b434186cb0d0a184482283c1086e113445382cb00e6198433486810d0a199c18588a91122223444342cb8d061b2c34282710d6e0b2a453cde31ba209c2446c6610d021a1433384b7084239bc1f58cd4910f337473b83e91d2120b63408687063a21443d68e3107d63302414c82907ca0fc473b482999ba0f8c66647ad8d021a1c18e88511c791ade018801d0d6d1ea605893948c6b0a0431a4765801e0f5a344c341033a0cea002c6050d761a0400286d324fa2b9c3448662839f073c0fc46dd86f62c5a354ca510d4b1b944ff468995c2139428c862191fa155a301c35906ba2bfa002c0050cc6158c16645d98dca224a2ccca490de2281a16bc7a914550b3607382478de21b8c503423f8aaa37ec05640e78f4a27ea002c005119a181435d85ed0cda1a5c34d860315ce11342b38563257a1ae40d0819f0a96039c2fe86010c9a1ef42088cfb006200bc00e821b0b8e046416b8103110e07fc11f88d1048e268211fcae9072228fc40e8ee91eda08fc79640e795ce114c07382cd0d522b9a26cc35d1195108e5938b6706aa2eca1e2cb6d16560d545de42cd95ce158c2268699000a0b3412a83630782108c3728a1714560f1451d442393e227dc4fa83c589822342166c605000a2b9c2b186b905ae195c2fc869b0d2e180c46692bd0a96113434c88ab078207e457488d10b320e441668f0d07da2822166c6e5008326d421189fc800b181435d8041000a2b92020c66314ba1374571855111fa)) (q (ReplayFast.packedGroup 6 0x29ba2c7c5a10bc9154e16e86710c5d150e1118679132514ee18c8de48a3f212c18e4501a29e0bc48b544f5830a06ca100c57b0446184c100864b009a095c3fc44db8b7e0872263c141028e067c285427d84fa287c50c827d075a283a261c053114509f613e8a188957038c3bb4297817250a41c0829688cb0d541b08b9a844b110c6c341c9839208942f4444f869607c444c444b81aa050a21ec0d5032e050a217c04b0111101e4308b0e87b31e8464543d18c124caa1c3c0430166053c6bd812e86fb148c24043238bc218142a1805512d50c8635d8d06860f0ecc2c943059c4a165a17bc6d1150d0b2e1a58cda851f067c2a94287833e4b62142c68325f10a0e308861708b10a0626f8cca84e31a1c49f425f85e24722113c60b046e1802111c40d134508561a486bf0d0a2a8a105c0bb04150236215808c84230c743588118841f13f40a141d783ae0862105c27b0de908062bd85aa83cf031410841c58ac6154a0dcc243216e08f20ccd0b704020d0a0c7c2b9042a1e8a0bfc24f1b4505ee21288fc82ef02e46a2414983420a3a098c18704f21dd2093c39f1ab5041e2fc82f7082610540188501048600d411e40eb884a147a061c25f0fed02965308b8306aa2cea04dcb3917b60d545bf4095812a2c541b08b4e812b0d741ac8b00812729841ae83591605018e44488d880c32c4c1b08b4c808b0d1c34440279762259c0718ac4804311941e84015802a455c13c915a802b09d413f91628023004400a8cad0042043c08a8ca504623352010c011002a32b444686610cd20c1c18280590332018200ac011002a0b9c44640158caa20a43268021002a016400886650cc219a436586670c2217046e888a71bc6086410e806f0386009c18288a9097633746708ccd19b216c42548c00804f044c6668cb119723294022806b0196049c39a86f707160e3c664809319a1008601081a5023d008600a81a50022008434186810d0e0c7417d8119198a29dc65880270d0a1a1c1228253051232e40b081c7014a32a2013c6550c9a199433086cb0c22025200ac6550c9a20a400886610cca17141118cdc8023195404d80b700c61a1c340831d004e0bec173801504a60044010882914961c24549931d0186083c47c8e0d0b6a3802061c6850d0e049c3818d271aaa0584144409b80c61a1c340831d004e0bec04d82e7002a094c008803b1b0a360447c931d0e12131a013c09b0d0e1a04031831d05ce004401d80270226030c6c88d1f0322032c47740c3816e004407581c70cd21984343868100c60c74013830b00b2044c173830d007609140c281311a6a030c13f8d1b0caa20a46a38a4b0e121c2c3b58a930e1a4f1c083810b03ca079c030832101a64eec2c7819f0efe350c25586fe826302dc00886870d02018c18e82e70076268409340eb8d0e1a04031831d004e044c04d82e7002a094c008803b1a5636144e68126804f026c343868100c60c74173801504a6004401d80210d0a04641448161004e0054343868100c6026c008831d02321a14010828902c20b9c12281c7026202dc07541319b2202946a640eb802a1a1c34080630136004418e81190d0a0084144816105ce00ec07587eb1ac503ae00881c7002a1a1c34080630136046434280210512058418e82e7048a03ac6b980a5814a1c0a075c187002a1a1c04d81190d0a0084144814b002200ec361818700221a1c3408063063a0b9c01d855b09862684085409b80c600540378299021e045404d81bb037e03ac3428687044e237a075cd4111be2a0c0bb8d3a8187071c17387030e6a1cec9b492fd0bd203aa04dc0630d0e1a0408a810f063a0b9c00a825300220a64122809b1a8234ac26181c70186052c0ae8d1b0e06187c39d832325fa03ae69a82fb11f2349a061c0c30bae06040cc8d1b021634d4052c73526d217a204dc0630d0e1a0408a831d05ce00541298011053209141188e07038e032c04d81070e6a4da405280c30bae06646b985e91c9502961298e070cd209140ae83411ae617a49908e4a80c700540318299014a1a1c340885100de19843348305060e06646a940a58d0e1a14010801500c602941298011048a37dc0e38d3301d6052c0ae81b91abe03344878e2d0bd2052449d40eb8d0e1a14010801500c602946998655105203aa052c1690511018e0088063038a1a0c3428655089a38f41e08ddf1c5d018e0318d8d016e004400a82531bee071c01d824500b61c2c38681e7014a2a7c09840a5814a10dc71741319c5e02962c886551c79018e00a80210d0a1a1c03182891555018e343868110a20b9c41d8011002a00ec0a5811702c2018c6a688cd0e05018e01d818506f9009e6ac8d85016e1faa00ac20b0c221b2c00881df04e2008434286870532091401380a500c6040c00a805302f602c426d89eb0e1204c46d48655031e053c6d2817f1b29063e6b3817f1aed04c605880670caa1934098817f1b4a3a74728814f050e061c63b8d770eea067c2258e9482ff1a0c6ef413180ce390c7338d95030e0a1c0a787751ace112c0988e6082f71a0c68186551bbe344a031c03b0d921b2c3408687029605ec26d8ceb016e0174384870f15261c8406f8cff030e018c0d98cfd0ab60c7408982e71a1a130c08540df833a0cdc1b840a58d021a14088810f014a037c0a581bf09b63434541842081bf) (q (ReplayFast.packedGroup 6 0x9a0aaca8f048501a6013806900261b943758b40802701a40138013097a026c1a7834b068e1b440d48241161239041868b33129a2abc0948251277605543c388530add09460708e1f04b505562958aaf0552253459981291c820c349dd81550efe1e3c1bf8326848306a4013809b069e0d2c0be89cb055a3904186892f148204a44ba87910f060b244a180e11c3e28aa0bec1a9068e27ba034c1a909be098400984bd0da215bc0d2824104a218a404d834b02fa009c1a787430dd6184c62a899900d22bca130c013097a0904128862905220d1c2a6826125790a4646788e1099e2462128c6a1002612f41a384b9096e153433e825106e20c2a128c241002612f425c854d08a63eca120c53b17d505f629d817c83531b94013417d868e1da4013c17d0352004c25e80271192137c42f417d8d8a0d1c01381a904820a54368834f0136004c25e88c91c3e03840be86cf048a0b243bf878f04a20b144b3829117890b1616487870e9e1dfc3c787df0dbe25a45e392d30252069462b856f044214ac93b84f909ee180432c8be90bde17c45f5844d174d0a5615282a7055218ec57a429197de04a49dc84df1111090600984bd1f5906a61a58013097a009c464871c80df04a4034c943255e187a013c013004e12f425c4027802601a429d888f00d214ec04d884900d214ec01384610351009e034853b035201bc034853b0a560d3c1a587590dbe2fac0948027089a13dc5cc8ba50fc20eb43b9406f80d214ec037406981360d1c2958013097a0d3c1a58245052a01a4120894f15622d2c5a3827f01c611843c3875d090a1b845aa844d11b909064908291154e2c4458680e30252118412093ba852327d41b089f9014304a4230829080df091436f928880d30c346f9868f0c8a01a40378461025213dc3f3876725ce028214acb1f12d22d645638bc71766146c230812909ee1f843c18e21061a37cc2f442918fca279a13fcaf5131e2ac2132c8e9096d09863508059096e0dc433e836884b72abc4a680e3164d094694486df16b106de372861281431b7c58e406f92922504188896680d32bd455883112511004e0348251068e026c1a7806f264e0984381801309c64344063825d048a06dc17380a109c63edc86081c7093a42cc1b881850166438c085827f0e6a1d349b493711dce24dc11785411aa60fec03a90ea836f0d1c04d834f00de4c9c00984e300d209847db80c706de438c05090b3030e02cc49b805914b50286271834f04b501a600984b3068e026c1a7806f264e138c86c806901420a440db837704c90a4613c826586e2438a0dbc30d069e0d2c1228ee70172500c08f811d2182151c16d8473107102861a3809b069e01bc99384e3002601a417390d9093a0d2c12290df04ca06dc77380b928060a440c8810b0e760284382829506cd0a464f2937d1369099613c827721c60bec86641b7868e026c1a7806f264e138c0098ee7068e026c1a7806f264e138c009806905ce436405c81b721c60bec866879d21664c4c2a3819321d906de1a3809b069e01bc99384e300260992034c4e3068e026c1a7806f264e004c86c855b06de438c0db90df00d20996471825b8a8e12e2034c49d048a09e403490b3021e40bc77382c526222a2a0dbc30d036d01a60c38068836f37cc1a5834701360d3c993885121bd01be27182f68027138c25c84e30ace004c08f406981760a443bd81b680270e4c2b380690966138c04d834f0696004c968806f1f8e40fc4c1825b04ca09841448a8f228a444c87e911f019244d40e3803b1ae205da037c55b09c60e4c009849d030602dc03786c30e76358494a92fd0eae1c3c0db865d1ff609746a28fd68cbb0d1c0bb837b1fae402c12a8a1306de3fcc7f482e711f101be2b384e30a9a0464259834f069601bc14480c10e51004e271839301361274361929500263ad412d82651e76071c7894013819e01a41a78eb5130609945478f871e26004c7ba43938966156c24e834f069609141c986378db61d5c6b086c28727159c271849d07263bf43618735252a4dc438785410ee2106c2f1913507ca44fa2f1d2a70bc512ce1a584e30c6e159c08f84670966137c18e417d88ce34820aac1550e961d243c187df0cba0b2204dc17d09c6026c0bec17d0be91fd6059807e8fd70d544f344e18d3211bc2a484e109691f8e1868de48fbb2e7c1d68b928f872564265896089bb1a6426e4315862a26e204dc54901351ec61868df289671a6425b409b88de12ca04ac09501351eae1ac93b88f47131c28847778f4231e207dc0ef01f600ca0e0c1c1022d1b6e0c186da843f09dc6ae418d80d6087a001c18d00051dd6220931a8ee302c44f544df89be22ba3b5c4a1130d10f60ad843c8e4b181c4b5470380ce271a37fc52112190ae615c87a28d1f24943478adc851f141c14746f780a24b2a36dc0b315911b0e0c589d680f7092403d420f833a31da0b2c19f01aa059410746b78a0e4c0a26ec4dd1ba9140e30885028d131a5c93c92e52049029e05385568ccb0d3c55f464b89d225b231bc4e908ce12ca31ac6851a4907fe02a8a9903fd187e07181548c2731e409489988bd321b448e45c180ce02c47cd451b9766038c4b442698692146a121c27304d20d1c12145238a46124a2dfc56d0fa1165e47b82da82af15e40ab45938bc218342d445918fc6) (ReplayFast.packedGroup 6 0x17c621384128bdf17bc17689768bdf34dc8d645d3849e4a8225fc391117106b60d68c0317f612fc60841ad835a174c2608c5c835b06b462145eb8d7a185434192908bd314ec1b3808e84e318541384503869202aa159c2b305b90efe343850281e7122c30a891b113616b41df80f2828b0dac0a243398d7e0ce203dc0b100f5023e29d808e843f067410f453b8afa14ea155c60d0555110e35f8442801702e400545c38bba1a22098c0bb0261157e30388aa886320d42184545a4663db41f2922c81ef1afc07b4541827a1442171c393049e0112052c0250a1d024e04980a4857719a415d40f181e20b8a1f3c0e3090d090e1f38f648277090c09d88f2850b0d3c142453b876e2b02239c3b908e51496121850a88e715e41df84728a3713bc08e4503869a21a2227c35b0a0503ce079844e8a0703ec49c4155913616b41b181548a0314b464144fb88a202b227cc5150da50cbe19789c089ef1bc44ff44df8f46035428844738d0a0d6c239410d86d602b2080c4cf021903ce08080f289b3155c0cf8510899f235424a44cd8d9a195a079c0f3006511c60ef93aa88cb0d1c3be420988e2082217bc7c7055b1b7c3758b9a8453074c2e141a983522c2c0d48465168506a60d4835509b22c820a2c2b7033e066418540f78a061a14292834905ed02ae29286ff0c9603dc27481bf055a15bc0278437045202aa072c5df01c900060008144847f000411f42438002090a13ac00104e912ce00086f681f7000407d417d800205f2107c001041d113e000844e841300041044499800224d2093c001024d1216000898a88e7000444e444380021f12218c00110790fee00088b2867b000419e42b380020aca1eec0011055023e000808e821b000408643b5800231da1c9c0011bfd0dfe00092bc86ef00045b74371800223ea1b4c001115107ae00081ea86cf000493a40ad800202b2019c00100650d6e000926a8613117c34885731c7509461ee86eb0dd22e4a100c68304a219bc10042518002264c09e8cb70a32113411f42018002181c19c8ab70af60c24128820086730d24948425184460ef411c833104a10cde5fe872b18310c2628c835a843f0cdc99340ff8612087a078c00101fe03c20d3c1a70a010ca61c583b4864f485c8d085b724490bde190802282f3145c24c417594ba139c337829e815705e42e3817480032294000405981220172000c7b905ee00044a98866800302ac000837310aa0c9c2ef805910ba21ac1ea8de510c50c9e17b86e5064d016602c89aa864f0bdc377891485f747dc25291fc800302ac1b9805910ba000442a832705f60ca41f589aa865301641768f20864f0bac00043138bd61794188c6970c5d0c1e308827085f7016454082ed235d0bde17b86df117d0bde17b80ab00b222f4456929f1c8222c417d86970d360dcc45a889705fb0f544d542fb85ee22f471f929e85ef0c3437e42c584724a6211dc67f067208ea15dc67b0ce219dc33e812d0b8908fe228823e855b149424d42a98c1a17842758cf6852b15fc0e585a885230ca44df414580e20512140c14f000509fe1a3833a84eb1f3445b4261894a128c8f9425b84b612a4251922e84b748c4252923884a31af433f824388ee11d40194241923e24b41898920846b12946d841fd81b203b443881fc840b0c6434d8e5483cb182c2c482350bf906ae4268656834f0bb472940838106272a0bec2bb05f902f694b86c2813700e4a14406b80d609d437a406f80d6019c7f84027876610c41834013869e004c0f2802700de1b9c00981e5013601bc013817d06960d1c05e8b7b10761b440d381ab01c209420d5cc6b02524eec3bf87870f1e1d3c9dc837f25a5069e635812901c6250c3bf87870f1e1d3c10240bd8de2009a037c0270de2026c009834f068e009c0be8245147a13744f48929144a04a424e846101c61f8c0378943034e1dfc3c387df0f1e1d3c3ae84fb09ee1eac63a84850886107402187f50a8a1fa438a402782fa0794009809b069e0d1c36886cf004e2d345df896117a204a426e8ba9017a1f8c4a140bd81c611843bf87870fbe1d3c3ae84fb18ea12141fc8077074e10fc3ee4027813627e412d802709ba004c0ca402782fa0794009834f06960d1c12281ab045a1b4407192c10f921f4c3ef8751017a009c94440bd82524b4c2af80bc835705f4009834f068e12f426581ab1be60c343e18b43025201bc4a1855d0c321dfa0d5c47900261332013c53b09ca1ec44a7802704fe3844960417d80260d2c0be8747069605f4009875282fb004c04d834b069e0d1c0be81ab04821bc44a2424186960d3c1a3809b02fa06ac00982410de22aca120c34b069e0d1c04d817d0356004c094824083572aec4a08129156105f6009809b069605f44df875b04862aea0bec17d0026026c1a583470502137440181ab157a2acc1308ada83571bc455d8ab51572132c0d542818bc2212a130cad108c213dc3f387670fd614ec556425b802617d2102c7ab040a322a128c281188d090e2978ac684831bc456d41e5802617da0dbc49126a64d8a0d4c4d916c105f6009834b0ebd01a638681e4804f03844a78ab101c60a045a34013869e0d2c013801300d21bac0708e1f0e021b9462a80e3133101a6034802702fa0d54156801301360d3c1a581a910f20c3c164877f0f1e06dc4f341a98dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea429391a71e3e031488180c11fbe031c8c880af0e121c2c5299371029206141c491a1051e41443a68f1f006e019c8ce8e690ea20fac2478053026201ac8d29199231a01fc8a7849100be106c0a5814f254e36a4862407f8de2169420d8213048a01fa3a6cf1f0712468401b8563233a39a41f58053234a192422a841b092201fc8a7824504921694109918c87130fa48ce41498292031408f4149818a440c0c28148851f1c3c3908153104905268ce870f0e421c245498527234e031488180c11fbe031c8c880af071211043a8919f0ac6052424e86c302d643120a4c56302920a3c8cc90c506f627121c4c709265e294c033813100d646648c68389093a052437ec42923450e261eb88f1130a0e248cd919f084a2592293c0c5220606148ce8449018e464413d8f1f01823f7c01b8067015e36fa14ac295042d03c607885928047149c01146f5861e26ea165c1f1122e0b2c02992848de316941e044178562192a112c037016208921c6c38d083a0896112841700f91a76278855089fb13f42a8463b805e00c448485c8857700ac15d82088c1318ec3e786e11735171634b85e48a6b15e42ee869725ca1712072c69701c914c660386e517210dfe378804085ff1b843728b1a82532e646058c1f159625bc5af81292795072e8ff919924023d4c8eb803d04ee0f944c641018bc21c7a074c1f303da00ca06dc66d0cf61a74488407987ba0d0a037c351039e0d0a005c60d074615ec392837f0f7a002c28a845315be25f424c81970e4d002e30683a30e4a0d8c3de837f0af61aec3418adf0fa211a44be80db0016072c24280d525ca0bfc08b400b8c1a0e8c1b1837f0e4a1ef42bd8adf00161a0c35d846912fa1d3406d400b8c1a0e8c392839b0d061aec2bd83630f7a2b7c234837f12fa036c074812308ae031c06080af0a2e0e9c30486a30fe2195c4b2800b09d6040467481ed01c2058c3a9825b00f201bc524835d13f501be037884280f327444ec806f898a24aa005c3a709d625f4091851708d2040467481ed01c2058c3a984a900de01e40f4800b04c247c203cc4a3237d002e00587d72011002e03c80370a6a14c400546098c1a0e8c39286830d7615ec1b187bd15be11a41bf897d01b61a642fa40db8cfe074406d84848747104c07583a286ff01d4304837f000a17d2304c7250f7a152c47e45c78dc628ea2c3c06d08821bd2114c5df04510ff67ac8f5d09e63b7a10ac71f0d020ff430685e11b2e0f3448482150e4a0c8c1e192c925b90ff60fc92c91b2d0cae125855885570d2435e86090dfa0ff4333927c84cf0d1c2bd823706560aac1ee8586816b01342e388e704ce49f2035c0b500d510a6549932f0952111c3b28132884f109c214475991822312145c9a513ee0a2c51b465d83a6192a141c29d018e0a0a2c0c0190b01125e39b89fc872f0e5c24b45c98cba050c2e44753924e286c0ac89a480f324a44d480791439186630c916c8ea3467422391a28e9f230c439474d8d3617d2197c32f14991d2e4508a3889d3213c514444f913600cc0f9808e86b71474274844f06b60ee42494749a64a15620fec57b03f909d62d385a900aa09d23a3c71f12a60b323a1ca590dca280a346c68b0d1a28ca39dc6e518c50e1e06783868e6f27d41d889f08de31bc4148472f8a5e28ea395c6e30521101e0f085cd080d1ca626088108e3b26dc5dd470d809a1fe2350c6a1192d1c0600b86028817102c01945278c12149c35d8349107e1bf237fc66b0e5d1bf6206887a8def1bdc73746e98062210230fd2330b6e46ba2c3c2370c9504ee00c813a81e707c407942ab8b0e187a0fec6490555035e06b81fc82ab18540aa42018d76080211fc44d047d08ee9d3823a827702a409d4315862a28821c3c183070d12fe37484be8def0f9472e469d945a0c2a010c5770041104620882268c333c2c1f2916e897f12fc30c460780e201d42874525867a149218ac31513e505e607d81788bd715ec30387bd0c01110e1a785ea85df038c177898e83532aa43d4409386c206a41ea809284671a7422140bf846602fa078c34d0cf615f42bf80f08dd71b8c52146e783760462309c6131ed91b3607680f900651b162308808814314b405046a1920a307a203c3d5080d0cde21183368d1f03142eb44c98dbe1bac264460380560f1c4994355905e19e4498406186aa180c03046898f822efa33bc5c90896197611e864482cb092c0b284828cb34a84325c33b06e6191619d819d253118e634386bf068a06c22a2c5450c723d8c1f592288c730fc41f18f6480d301a438545b98dca2f2a2d8c5b90b6218e22dcd2291ec60fa491545b187de0f847b24595a47e48d41f58f6e880f15cc2dc87370b290f162d985b123550e96337866d07490d565be8bd306aa2cda1b0c3c5080e0d844308b4889a32a14268879a84d72f843728c96817f02fc13544238c8a192c62543598846222c1ac835d15f1192e1d683b1185d19161d783b1184517c628685f10a2518ee37786e5183913e635e84f88c733da41f2922e8c3f102c4d143d98f420f643bb852d18d1186662083ad184d12fe1d783b118410b2e16581f10cf629ea1c8c8d10722207425f42098f6e08240194581805e0f1a114c6390452160212fd23b04be236a309c2f11e59184667d889e8c17014c1e345fd884e115a27bc4f71489) (ReplayFast.packedGroup 6 0x1db420280011bae376478f83eb234a1954324881f018e398c02a85a504aa084a03fd1a30096414402f80b51e3e00e405b805d0e164dc42b18457083610dc03f40b5820e02d402590512336011c000919f233a11041c7856301861c2c02e8f1e81873914000919f00be115c20d869d080502d68ce8001233e012c828849d01862612029c4d90aa1000600091030212014c05a40c3a52e252a000c10900023f7c21585be8003012c828805f0186054400090c481873c7c02590510186466c02381090ada39a40a080d0823b04cc254873d0f6623c2061c0c30211042e1a788828213012c08e4107816e3c7a081c4251035033621984570a3a0f02063cf1f229e05b48c840c3884a02d4057c5bf2205014e21580af1fbe1c6438d8d610e42030c02990c4818702cc025905102a6060c41386da80a7012c8288053033e141c0e2849d1295014e8ce804b20a2468c0c48052816b3c7c05a919d0096414405b809b0e121c3c39080c30296054c7ef8983151e141c73486fc8187017c22b855b0ac606cc0c491a28137012c04d9050816b012c82890c5019a05340c18f1f007202dc05a87570eaa294c99b805d025e01ec73440b59e3e02dc0259051218a060c0a68824815f012c828841b085601fe01f8fde80f713c493b4053895223b2025d19d00a6468403d919b07c21294298805300fe017c02580b51fbe1efc30b80af1bae376425c8013802649f205ac053234201ec8cd83e1009602bc2ad84a50a6212e42a4854d0ace112c8818637218901fe05a919f088201fa05ac05f009610bc7ef8053234202bc2ad84a500fe1d442b391030c6e29fc862407f80a6468403d919b07c202bc2ad84a511e21ebc391858b09ad01ee02991a1009646745478fdf0262467402991a11e3e0fa478f839b084a012c5478fdf233a1dc4387872300f611e449e407b80a64684057855b09a5019e0a7838c80a74674057804b1e3e15b42b485632206468c03d919b00a62a3c2478fdf09c613b42548531018e0fac49e83c1254e178c43b91a50056168429286390b16051c033897a80f702bc2b691030ac6468c78f80b7233a0f9401e805d08521c22025c04b233601ec7ef816922060584862818302e202bc290814b0ab6017c6eb8dd91e3e00f405b81b30eae294c9d2805d234a0fbc40f91a108b210ec0d8404b80f63f7c0b4910302c243140c181710096052c0578f1f233a156c6eb8dd9016e06cc3ab872114a601fc8a78a4b02ee0fa48c891a104da06c203fc7f7086e375c6ec80c304ae02d48c8918d0ea2063203dc107218a058c08191031e3e01fc8cd80af0a42017c6eb8dd900f6468424781b1086a0f04406845880f701c4058814b0ab6017c8ce83e90ee21c2c38793710e4206cc3288187234646641078369231a01ec8c841078206440c78f80af0ab61b6c3ab8a531ac21dc408383892341041e0578563234646740678132820706fc057409da34e09ec8c8407f80fe02c478f407f815e02748d080430296156c02f8f1f0ada440c0c284f50d821d5c3aa8a5326e24e9403e91a508361164316807f2321027604e84a523390276057814b02061ebc04e919c8207052c057855b252a1c8436184f5218a056c881409d87160f84021855b1bae1dac1ed83d7130a468c2d7809d0892467c2b391a7220613d436087570eaa09146b09371109a1b0c03e9191218a106c1248107231903463b880b1134d003e9978a9307ae003c08440af8206034402f81031e3e02dc057919b007a042c2728185233a39a402e85310e1212a4092876d2346115c20d855715c2067c27890c5140a1dd40a7919f08563f7a0a0c05f0836107447e8499233d042e12880af1cd1040e057919b23423c7c1f78251020637cc06c4103a34637cc8d080af23363c7c1f784a30a6102be8ce810b015e468408191a3094206d2081c0af02160366440811e815f042c057805f09de050421280d90206116c2f086470cde0522081c0d9015e042c02f8f1f09de46748d184a90a620fac96a91a481b346740a08425233e0e3c21b8fdf086a10cc20d80af02163c7c27780d900a6375c6ec860b042a468c254853107d6469435586d3073e0b44081814b02c608948624215815e182c1ce8141084a042c277814995c2155c0cf88f282170524272871e81a3044488140c79e3e10dc7ef8425233e031c1f58441071e02c41fa841b042a0f7c3d481850e120f4c549876d0f3e042c20280d101a61a4c2bb862b0b75085678f80b1006e1ecc389805a829312748ce91a11e3e050421b84251fbe02f48cf40d9a33a02bc06a92a7218a036424e86c3252a08548d08f1f0e1e0fa43b88148842b035486280d9093a1b0c39a9371015e4a9c20d811122063c7c05b843715fa3f7a06cc0af0b024a9c06a80d9233a375c6ec8215234213bc78f828f110a166c323428f8d5646941f585310952468c2a888f3132603aa10ac4a5036b14c41f48f1e829310dc7ef40af815e050602f8456815f02bc8ce40bd87d2031a057c0bd015e047a05ec0af234202f421b84251fbe04c68cf8f1f020b0fa425280c7820a1dc205ed1a12336148c4ab8467036a10f48d190c5094602f43b540af8836123c8cd8f1f08f204448818e69016e00f402e870b0e2e0ca48ce407f848a0924126918d042a453a035ca6b0c4a0502033c14f2189017e0608fdf1e3e)) (q (ReplayFast.packedGroup 6 0x1ef42b485211066019434186b900e6051c10f822704761a8c10c830280e7114c03685690ac215ac55b80ad05aa068a036c60d0af60d8c35d8683064201b43008e8b102a095406181f680df090c7b6406d8c1a2adc22980ad0af6169c0058adf0f7a0dc40ce820c80d71954035857b0c1a1aec1b185a700162b7c31a81670c9a2602035c64d0919019638f80038bc2251a000c07f0c1e146435e80c3000207e410080030c0e02d4052405780d2278a019d1f52382450491988371f05008e25e866311ad000e000807f0d7a146430780c3004607e440680030066169402a81f70a8e0eec9f7844d0b2e07e4341805708de1414966806e80af1af40e884af00a5000e22685190d7a000403f860f0186008c0fc880d04024b7403a86b7074221640fc81cf254201bc96680570c82000a02bc68302ad008e28c86bd004604e41a482ab0da619a495140338e1a10fa000c0010402000403585190c1e000401986bd0186029402b84390c1e162c032826b12b616ac1d3851913c2295450a89c9145215dc1538729084a37e451c40658c1e17842c985ad0cf203ac47940578ba20e0a019c057056e1464307800108a200cc49985ab021a19b41854033856e146435e8001101a03ac1db83bd00ca24c44798335027e077401940658a321af4000880d01d60edc1de8065089a19bc23781450aad019630383cf0a1e142c019833522a1015e28c860f00021af421c80c300fe378c02b806500d704fc038808f0bc2211a032c5190a1e13fc0d0823e80af378c3418065004a1adc1d0806d09fd011e02086e5001b020c5274001800202bc27d400386d2195a000c073018e1af404e85190c1e030c01284090d6e021c0d084ff07420d0c338812d057a01fc04d80af00f24c942a7819b0a96060418f84f1083610ac212817900020c7400186290c82015c0828703002a011c05d800d013e42f41c39170808f42e4023814f1f99003638180bb06f6027c035915f1c2e003204fcfaf1fb63f547eb80cf089208d2035c37b050209247058a6280af0dfc85490f121f243d48798fb904920722001c11300ad000600085f30fda03442ef872b0062069c02c868d13a2277c4ea89db00d626ca000c00101fe036404f90bb22d645648b080031f9d036606c880a81ff448c88791171f7e0bc407f409d80e602bc28c84fb08a204f404e83710a1d02be3078519015d041604f80d9852206bc02040d1861a191c2f940c78a320d542a180b5827a13ea057c0171c1e180a04ec13d100e150204dc1391212021e3658669253101ce06386cb010e103428c860f016a0274057807f0d7a030c04d840d0742102403984250a32124c32484eb0d7a179c068818f02f1026e06386cb010e103428c860f016a02741d080af00fe102435e80c30136152c2a7823d1ba6006c35e83c701b2179c15c80d081b31aac35680d881a317cc2c5831d10ca186450a40c78d7a14643078087081a02d43698669013a092c04d40c38d0e4a6a04ec6bd013a143205ac6bd066a141c3698687004902be226807f010e103428c860f081202bc1d0823d03b201cc35e845109f6092c3658dd3016a1a5c2fa40b58c820a6c32b40af8d7a17c404ec0250cce4a6a043c07f0c1e146435e809d06721b4c198832d066a143c6fc88f30cde11a423a8087087e11342a384c3078e006c05740878a3201fc307809d06721af436983350a1e37e4479847708d20cb4198834505121144043801b089a151c057c0af0c9208f400286ae815f23cc33c83d10371027633385190a82026e22883b480ff14641a386bd0902211a036c30103ad01ae3138406809f0c3402780290bde273c37289e280d31b8c4ec405f868a4a4c20b4059938627fc18789dc809f0c3416a837280530c3402c80288063266c4ce830f133d00a6972830d03a6214402783950eb2217c07a805f04823da40348217003600a4016803103aa0acc1a5836d264a4acc0358e0280d300ec8e881c723ce22ec034817680bf45d42c5806280b30c4410e404f86de4b94312404b92be3d82023d0b9229a455ca009162807f0c741358063007329a4903400fa33a00048cf804b20a23c7c01c8059001e013c4c2400f80b2011c02590511e3e00e400780cb0002467c8ce838f088200fc881806d07d20fac8d091a50ada079c8d3805f2346064c09988210e6a1cf40e18e450f6610141ef85ed1cc618ac6d880b9016246447ef82530479017e01f910300be375c6ec805d0d6610dc219881f00fe3f7c0588dbb218a057c2eb4059a33a127425484a5234601648d040478096414478f80cb0002467c8ce8441007e440c023919a80b300fc2b29102801f012c82880cb0002467c8ce8441007e440c007919b1e3e011e734811d2346066c2b39323008e23c4027c7af0f664a54389805911d9003e20d919d001e3f7c0278f1e80bb159c22b404f8002467c02781052341013e01f80ae801f106c000919f233a110401f9103009641446eb8dd9151e1fdc0ae816f218a062c02791911e3e00e405c800f234215b422a86650e3d003e1f484a500ba003c384404f951e013c13687ee807f026c8ce84a9007d026e025905112963c7c94a870f013501fe32a8649013900fe025803f034a046a01fc07f1cd2468c2b1805f08ae116c20d807f0002467c8ce838f0882012c8288433086e3f7c0a9803f0e2a) (q (ReplayFast.packedGroup 6 0x5362f0860d0d060a1436981ab069a190419181f6829348f42ae912e828f000c02b4145800608b20a0c003032904fe2758662801b1b7c006413d82ba151a07ac0f5104100ee07a803a827703d4409413981ea082a099c0f5055d04c607a9328825f03d43cb412d81ea1bca094c0f50df5049607a87a6824707c42d641218cf6160c36682de80bf0dbc437805e81fb10cc378409d8c4a02741ca401f89d6007c07e866f0ce212543688d4a823b14bc29c8b28823717843ed410d8c1a208a084c4251279041e1f08ae8820b096410940ff865e0ec427440f590b61b9443a40eb8636018206dc0030f290366158865c81af16d490b40cfa7f209ca063c0750815030e2e38a2e816b169446940af8dda31ea056c2c708ba12da053c43508a9029651d80a38dca27da04fc6e5176d019e33a88eb1a41010e0218066813b366c0fd85d2813734fc2e28e3e813314ec374408f86c216c4298408d8dde1d0a044c5210509021e26d829480e7194c141406f8e8e1fb2035c0c101190176062805c807700ec6df40658da20592030c4ed023d00e635f85790d06185444d80210466082415b82ba8047190426640078c12000c42240058c2a00fc2e1806f00ca1e5401c831d109600140038061032a008c34886931651008e3988a0d0c2a212c43e836f00d615c42c985a703be0e9c9d580230f0e12f497b8a2e80d728bc22f872912c60e9c3bf847125090186003806500720c7442584eb06de008e12d8a2e800b28340328039063a008c00280071096029c2a8889b0a8a03ac2ab8457015214ec09d844e804706841ba400780ca18540038725250a4c140f9857d06a6018403c83470861001e3ca806500720c741d3884b000e164c1548571032a008c4fd89d9054e0d7460a872918c5008e59a8c8306ba2f2a003c68300c200d41a383a706a6226c30a81df03e601ac03c827f08620cfc1528671077213f40ca80230956001c67887d2800f018400392a90d1209a44bc40399136086c30a85f7148e191c338866d0b26169c039801b0072018403fc27f00f3093c1d4401b86de0d1c32088f5003501ce44d806b06de018401cc03900df16e4641406b8af62adc113848504ce0afa032c5e100c7162c523404f8a6a10e201fc74713b2107c4df402f863603d2015cf410d623d3a00fc31b1ca9007673b83e51cc90066160872c80070404001860d089a00ac00f8515007e1a0c27c8019005e007448d87a3122e0d1401a92dc8033000c28a860d089a00ac00f850b007e023c3418563003200d40324019811e000c00f85150c1a1134015850b0ac62b34091803f0b16018c02780190721013e968860d009e0e9c2d3866d0cc62852032c4df0231018e226803f00061454306802b003e142c2b18acd0246125469080e1074e018c4d88a2302b224ba031c6e5133e27cc0ac8920809f164402786e512e205645f9404f971a05644ac401f8c1a20c400f403f8d06183400184f90d7a0efc035844d0886023c38f89030bc200ac43f8acd0ac6058c08c402b88d2333a00fc44d00d6104a001c1010005006e17186568007000c00bc4ed0e3d000e306801f004219b4331801f00060074047856f0a3a113400b8741003324f408c40178c1a007c01080030cf6023c2b786d1002e006400d852100d6077c0f9805100aa17240908391061a01fa010c9010b51005e00e8017003607d43668e1b0b51007e00f858b0041007e306801f0b4e1134001808f0ade147448b852100f21ae2010c7c70c1a1134001808f0ade147434184530a42245c00f85a700560b2c1e192a710ee0224368806b074600fc0278073059e18ec1b78063028e0082027c12105a619dc1b78063010e01bc027403f8c1a000c047856f0a3a113400f85a70a4200ac18b811e8057178c08c40219bd201bc4c8897f12e60ffc91b401f811e000c2b7851d089a183448b866d0cc6167c1c882f68027147439340038ac6000c04c801f089a01ac0d0808f0bb6190403280130a5600ac2c5826b00421c7417d803f0dca1a8201fd14306f648d2015c6550005007e0328558800701942ac8003089a01ac20a81a1003e02642c5803e80071a0c015844d00d610540d0801f0102023c44d80990006183432b86410ac6055453e81f3023e0c74373835b01ae0b6a04cc5e100560194226806b082a18342ac81a1003e0264320809f0cad02662f0844d0c1a1a0c21c82a10c521a5c3fd85c303e649e427382f914cd00ae38f802b0ac618a2015c60d00d6019438f85e10e920ea2010cbe7178a2eec0108ba4800700ac001874e805702a42ac4013813602a42ac809b0c3601ac30680030026195c2ed858b0139004e015860d0d06026400980a2813b242c48c86271225026e04d858b013a027c353403f8ac21a0c4aa8655264a0974138834714f6226c21c85f30cf2036c10c803e813f183434185e1128e15842b189550ab233dc12e9324813b1134035841506d2007a04dc61b0c1a040432b408f8e3e023c035860d0bc215b42b586290cc61bfc1d4825d2565023e306871f0bc213b467b4087a40648041f48f5281071afc061406b889a01ac191871e80ff0ab4094406d8e8e1d62035c1010c1a15ec2d3836300da148428e85690ad601ac03cc073023101be03783f307d248ca039c2d90bc501ae035860d0af6169c036851d10ee4a9c66785150bd6) (ReplayFast.packedGroup 6 0x341f28e190c9239ec13d80151b8206dc682842b01e239ac7188445022a04946cc401580220f9470c863d003a192473d827b0c8600441f28e19017200f4341868700b61c443828aa50525003657480a9003a1a14004863d00221a0470a8e570ac602e432484ef1cce127413d84491b76359c0088e150c7a1924733827b08360024321800d1b7a04940db8d95027a340a006c0111c2a18f43248e6704f602e400486430d0a1a1c0068d03009a26b4122808505261ccc3bc83651a71003636486c700ee05ac21f40018836004434186850d0e000470c84371a0a06a4122824d03fe3702000c63d089a1a1434186c70d921c0457483eb001218f40088451084a10dc05880011c4e3a141b884411ca209e40c8803b00aa3732000c07f001218f433486cb001a00041258554801b18f432484370162109400486810d0a13bc24e86830b0201f42aa82f3050e060404c80d700221a0c36586810d8e1a1c02a827303b6003400a40d7871e1104341868101ae161a04cc0111c3a3a246b7827b089236ea03ec43701621094340868509de127434185810d92106c008866709e21e8c0a580991c3a342401b807d0e32294c0bb80551b890266341868108820e3c3ba80d70f7501fe004863d0d921984333844d084a12dc02940098c7a1b2434186610d0a199c06e8ae900fe002425880a907821094226850b013102a637b83ef07d2395a004c6850d06002433386610d0218f49ce83c08013002403f80dd0c7a02a407f844d0d061a04574868501e503fe34086850cce198468e40f7822634e2054c1151b2a06240088e1515d2007472b8649088e399c09c8d610952044c4768d3880ff002406e863d15d21a0c33086810d0a199c03f8e8d096a0fbc07b842080ff04546d0818501523a543248e9915d201fc73083e51ce501fe0088e2304f61a0c34283c1084a10dc740807f1a1d02a657483eb1ce5002600480a881e31a1c34186810d0a03fa054c0dd0c7a02a40788e8d1ce61a0c340868515d213bc1f280f7889a0f0473040f38b16108a078c0a91c7239cc25280f081d30fa457440db87de2ba2054c63d01b6128c2548e311cde1a0434284ef0d061a1422683c10152395a06dc63d0d021a1406d842101d103c634086870e9503a631e80db0d021a1c3a586810d0a13bc71b40db8d061a1422683c10d021a1c3a580db1c5d037636486610d021a14343866719b2037466a84b5094608c465284210ade043c3a58cc081bb0024342863d0d0213bc22686830782332406dc58b066d035e9b083df0b5e179a068c2730019033e1f683f119a902c600880b9016233e202ac05500221a0c36586850d8e1a1c0fc86e916d20f2421b80ce81531a0c34086850d0e0cbc27483b30629007600e80a5814a098c66640a587c6221a04cc6810289021e1d88ae8802318f4008884c801b0034432407f888a1702027c2bd0589006e0658132800f000c2fa8005800e0014426400b848e27ea003c5e10c1a195c00186d91096021c0278ad90036002c37c831b01da17a447e837309ee051c00382fd0149002e2f0860d0cae1b6402786410bc2001430686570db2013c03f8003113e1c9493b840d001621bc22b407f8c8217e42af401b803600142f0860d0cae1b64027801f0636046c0f781fd0c81006e2f086d9009e00142f086d906de01fc04c84250abe006a04cc36f0eb21514574407f800a178430686570016157c320401b8bc218341d44005848e040400186150132006c00285a903e201fa002c0990036040430a857b021a0014245834b03e203c40918a8f1cb10016080866d0c8e000c04c801b0632001200dc1010d0600d4054866d0af6191c18d801a8153040430a85a9132a07c400d814d085a089a04cc1010c2a03cc48d80990d7e0d1c00d8a7306fa15ec2084099820203cc001807f8f32001201cc0a90aad006e00d80030072154400086208073000c080884b0be9006e080889b0d06185401c82b700361afc56a82750cf2335a01cc01b020200e41158a7a80f3205c38f40398202006c04c8acf0072185403c801b068e01fa04cc347049e01fe325867d0ce212ea00dc1010282049c00d927900431a5c38f401b8282049c0808995074e18542d483470d7e000c03f858b0036008448d80990fe201e4011833b0ce2198c06886a90006162c04c81df01ee036a04cc5f3063a13bc210826b001e035c9114021868e185408080210b5201e4218401b80fe040430a8141004216a404c837301520f7400d409990de000c04c845680ff04040a0899500fe03741ce86b50e3d03761b582b715aa18540808021132a16a41a386bf00061a0c0748151068204dc06e80d502fa070414c8a8f04dd0546080861500f216a203fc2b7020218540a0807f0b51049e080889b0432040444d8217020218542d489950d7e226c001868315aa0adc34f887108e6049c44280dd0332284c1c2851a828b162c1ec41418af20d1c33d864111ea040400186150d0600d432b839305c616b421988fc81b712f40a080db095605120a6c6150af608dc308409f813e319207bc14d074e18342f0815100061a0c3ac80f7069209a41e6864b0bd60a943388663109612f40a081470d8a1a4c71d85770795053630685e102a216b42d386730cf615fc0a686d106761d620a8c5e1043a000c574864d0b2a13dc0a7c3c50c3d)))) (q (q (ReplayFast.packedGroup 6 0xec0028759053a096c14580b880771c7c1e0844d013500de1b785ab011e025412d402f80561cbc517402b8a5a14e45244023800201b2004c71f005e007c000874705ca0b84368867d0ce20ad46f28e3f0012008c3ac87470002039c3718a2b125e278c51d80a113dd008e0068881022d0026024811680031c7c18d802300020d1435f80370c8e01741d2871f05620d1418d82dd11fe0144011802b15861d1c1fd81eb0012196201bc023086a10cc04140238e3e000418d8d3f0e3e0ac41a2831b05ba23fc02880010d7e1d1c22a800501ca192c04e81fb020a008c40b402ba5921c7a00ec71f00ea0f02000c71f006e031435888ff022213b43a382b1068a1afc16e86ab0002036402b800f1586007424192a5049623f4366803b00ba03cc1fe81250281007638f80c50d7e0ac41a286b105ba23fc355800100ae00dc08892c90e8e036400784bd0b96122401d80b1003a0e540bf889500fa00ac7ab8f53095202ec2238130803b1c7c06284ed0d6223fc07692c9068a1afc3a3886f01be02bc22b8139003a00f201dc7471eaa44949079209030a12a405b8447025e04c48ec805f23fd00de38f80c50d6223fc08880ed0e8e0ac41a286bf05ba1aac00080d900ae003c56180370076013c06b859d2572016c04e85e5048a190c183864902e60194536804301be072c0638f55224a20dc8ec40c78e3e1ac400784bd0b9602c403e802b00960bc436e407d801e04948ed89ab0f39010e38f86b1097a04241fe807d024a02c490a92192002010c86e40c58e3e0d141588ac30d7e1d1c00f831b1a964b2407c80ed05ba03140f881ef06ce16942d180d10cb201e438f862f074a03fc063810c81a31c7c1a2831b0d7e03f440b40c58e3e0c6c06280d101fb15ac08f40d18e3e1afc1a2831b007a026a062c71f063618bc38f83450562352c561831b05ba1d1c32581cd0d9a03e4082801f010603f406240578e3e015c18688ff05620d1416e86bf0e8e03b40a1811f01a206ec53888170b4600f418941438e3e0c34158874700ae4b2408f868f01a10276158834505ba1d1c02f809c818b047c062814280af1c7c355814b0e3e0c3471f805682971c7c3a3834501b21afc158830d05ba23fc35580011c7e13ac0a5811109ca0bb488391b305d646a402f92cd23264e448dc414b8e3e0c3447f811105620d1416e874701b20bb4175814d024a3bb479080af00be00140a58f1c829b1c7c18688ff02221d1c158834501b20bb416e899700be46548848381015e001424b414b8702125a02bc74700ad02c60588ef28003123c00040b18e3e04940584147a2fe461c0748f14828b051428e8598828b14742ec41438bfa0e9203ac00508a901c60388074827b3d6c9068125242d04060808062821703c40854063814a018a06ac0f1014a035409e410b898e042a0a0d21921ba13cc90a413f813e14e4280413d8826042a042c3ff010904e61a282b1027104ee26e871e81ab035420984c6827319144f6929881170204045407580ea042a042c085146a316c40241378102021c18440038b961c7c00181358d2e04fa031c0f10131000e09a88e50dc604d40018062826b00540018113822602a427b4113800a1e4a00ac0150e8502be437845a802b190c0018015022611541dd80ae8267029407884948007000c35480cf802a1d0a001c0030d5202a4067402582020092093c3f715d104961f28ae882470eac5744121898a2ba208dc4cb15d1044e2ea8ae8821b13c4294400d8a1a0032085c51100190426289800c8203103400640ff881e003207bc549001903ce23a800c81e3145c00640dd8a2a003206bc5850241006e483801a81670e6c08440298e8e00a2021c0b3008503461a2835e819f2bb452740c987aa2ba2060c4a5247501fe51589e300fe272a05cd1e521a613cc8f4409595d20d8404983590a6e025205ac9d5061e26f2058d1270d6244fa055c58b09a902a62e68ae8814b11a400640998a160032042c3ad15d102062608ae880ff0b0c037892f05de118422f800d09c228ea03ed20f241613cc86d4001800202d200cc001003101de000810a80bb0004213405b80021d8202ac0010101013e00084b2809b00041604035800200d201ec001103d00ee00081d0806f000433f402d8002215a00ec5190019006e3a2867d258a140c055832b0c6500562e78ae880230ebc574400d8f122902004c589005a08e415e804f044604d2000caa100022ba400483ef0c7a1134006400980022ba431e86830d021a1400e8cc90012108422684c9084500260088cbd0c7a2ba400084bd003a33240678cdd0c92338413d80090cc2127400d855b0ace2a242a4844d195a099405d818519a211140998dbb0276032400a8ca880370004574801d19921a0c340868509a20ec40ca400195d2000400e8cc9003603c4660401b8002335400486850d023334574801d0ac613bc31e80a519ba19246708449002232f413d849d022a044c656801b19490076341868500021a1c3d68a9b00221a0c36586810d8e1a1c0688cb0802b052c0a1400195d2002434186810d0a00041e080a9001a108c2b184be801b2ba43418685078202a400e80090c7a190c00886811c2a395c02e856308ae19246ca84ef0182399c24e8d0304f6112401b8297026638bc06580f680032ba431e86430022106c000801d0152) (ReplayFast.packedGroup 6 0x12c2c685af0bca0a9c345804b0ae6005440c878d0cbe1e44546877f0e0e00dc17386270c62186c500899f008a181446089e500260c940148031040e16dc0658221045e078c2ff876f07f204a40918398802b0024007804b054e117402489f5028a125424980e1074e00fc3fe8763002901260048017001e012c2b9845f13ee02b43f98059007f172c980400980a20bc437280510b6e16cc101804b00b61ed401f89f70012129c22f849f13ea495c92d814f00da4b32004c6e5009601442d985b700b61ed434582a7007e27dc3ea8573151a1dfc00480e1152a0e9c36a84ad097a11fc05889f4807f15cc153868b00fa04ec4fa8059007e017c71d403f827627d403e82070ae60a9c02481e300aa00fc02fc4bd01090126182804880b71b9402885b300961a2c1538573103211743c0800901c2016c4fa89391125016e3c082a70d1615cc40c800908fa11ec3e5405982761cda02ac0d308be118c23d812d01ea1c240488d45024d0146372804b054e0b9c02889f5026e27dc161803880a3012c0548573054e1a2c09d89f7019216f44008819093e009c92b403780960a9c345803703c21e143bf873f0f1634c42d986d700250116232895d046e0dcc33d80448097188c37289fd000e1d0a000c211000100260048e20809300240de403f8012121a01cc51f000100de0048356806300249dd402980124eaa00ec1150001005e0418000802b0024164401380120bd2007c07500010036087800080130c34000c2cd002e023c0078009003a031c000800d01921aa2006c01b011e028a000c00d0116368c007808f0002004c8ed828b000e07e4028916e8027003c90c84a3242d003e063808f015e003400d800100b601640648015011602cc337801d1b460254007805b005202040248145092a124c0098a5f25c209840189019049a1ffc8bf40318a72012c04c8459000e1ce2014c029237e47c413b92550a7a031429c853f0ad6026403590170b8200da00ec56700c1005602d8059019200fc0908533005202fc91791bf24aa0ba401c89cf109a0ddc1bc400d815e023c00d8001018e003402d805900ae001c0378031019219c400a801d009202040438a972481007602b806f0cd6000400d808f018e0034338801500aa016c0a2803500c20dbc3ac854704b5005602c805b019200fc090853324aa02fc2ab922f033e42dc3ac400d811e007400a80070012114c06680350019005615180c7011e007400a8401011617940448a8f0b4a163c1398347001b0dbc3ac800c809301244fa403193fa270418789da803b02ec09e400f8e8e00c2004c05f013e001c046808b00de19bc03f86490176029c10e801d11fa206c4d7800f06e605142678557067a003404c800905e203a400d811d2431029e02f80bb00de19bc219842500a60264061802b1eba03a490c409f818e005602f84550176029c2128437002a02e4068809f019e02f42f2859b0c7e17ec0d6861d243a03a47b040bda43e401c90d80bd1ebd005605d83bb002a179490d80e91ebd034605c8c3d0236317a02fc05f018f0084037405f851a022c324806f0cde006c09e80c708661094029922100be0262063c06f00fe087447e832706e617bc4ee40c58a5614e406e856e817f4b3492a40bb81763d5c06d92088177041c0748f54817302040ca405b80b627da05bc5090e3d0186030871e816b08a438f40b39c7e1c7a058c3970e3d02be963871e814305d438f409d94ba1c7a04dc7450e3d0256319871e811f37cc38f408d8c521c7a045c6b90e3d0216331871e81071ab438f407f8d361c7a03ec6990e3d01de2ef871e80eb1ac438f406f8c5e1c7a036c4e70e3d0196372801a80bf14e42978a2e80bb212c38f405b8e8e02d2024c7470091015e3a186e1003501464de8a3103c22692027c1350e3d001638f80f1014a124c1dc8a79099e04cc30a8005113607b42ee804f01aa18fc0f2404f868e02fa01ed1891e2e03a48c0402789d61c7a00dc5990023010c38f801100a2288c01e8a4f002e281c4e580270a4201dc4d8801b1456015c027401b8e3e00f452780510036288a02bc71f007a293c0288a23140e0ecc20c895313c5006e4e5801b004d004638f803d149e014451180431396009c008801b1455004638f803d149e014451180110086272c0138a570aea254c31989e30a560a9c04280f714761a54045403d8e3e00f45034051940e1134046404f94a21bbc3148742804f1c7c49782c300de01440278a2b076613b4071807f07ce1a6c32d86630b96009a028c71f0586014451583b312a601fa028c71f09ce04ec51d8a070dde1d0c008862914a2254c348857313c60a9c054849f1529013e38f851d09ce04ec51d8a07040a278c3778743002218a45288419136200d41b78759019248ba025c71f09ce14ac29c8063020211aa024c6f513a5010e38f831b000100f6002808c8047044c38f401f8c9e029a000c247000227ec00087a480133d5c02584a5013d0006011871f0e8e00242768d3f00020dbc00f85a5007700ec01e8f6501b648ba01ec107024a3da200fc71f09da1d1c000836f003e026c22683c104fa00ee9158f6301d248a201bc1e91e4a0bb44ea400d9ea6480c074920080131c7c07585670e3e13b42a9834b1c8238fc34b86d10d9e19b43378625001203ac58c801f0e8e0dbc01b800d0166)) (q (ReplayFast.packedGroup 4 0x51402b8035008600643a3801103f20054372804100090066003805680031d1c00040059e32460c074918a80031d6400280010ab60dbc09d8027001a04cc01585c6800b009c00280850042051433784930002156c1b7813b0052000c00c83610126048492b4019829248ea002c0010eb204ec00285c680031d641b7801f000200c423c851d00da159c006813309360a7c03d8037003248dc91c84f321c500de0cb846c803302ac3ec8a93003203a4918898920f900667b589891d910006021836f006201b4000803b000600647b6923b01d248ca000c001014100c609d801f0e7627da00fc36f000a009c00f40298aae05ec029401f828a02143378493000600da002c36f001e00ec014801f0276003c0a2801700860dbc095804d00f200ac05280710266026c07d80ef06a2042c002810280571a740158f6b247203a4918402986de01b40148031000600e408c801980da0dbc03380170086015c003844d003100e60368037818248ca018c06d06de00ea014c06d0ace096a00ac015008600c403b808d016e02d401c84bd004e00a437289f713ea021c22f92a90eba26d404b85750dc62f32014c029006300243524029816e1baa00ac2ff0012005405b8068802b1b9458b40138e8e2baa004c6e500121d1c4e7400980861b944da86e50012) (q (ReplayFast.packedGroup 3 0x21c00d8693054e15cc37289f7152a005c007845d08c212c407b85d880070ccc153813680030b5c002804f00220004002809d00fe04ec006806d00123484001851d0ade08742e8803304be03a430984a513a9000628e800100e600b4426401180ae010c0028001000e051401a80270046011c0fc803c801b00240a2801d001a1252004c0050cde009c0424005801e051400c8043000204ec02b80350022001400480a5092600a40008063004a1ce2004c04303f2003c34e8047005e051a002c05700020044021800f028a006401a81f9011a04ec099869d008e051c09f800f0c920014004801a8023015c3248001001e) (ReplayFast.packedGroup 1 0x2180650016015c05b89ff0002015c00d800715d90006000801b00260ccc001801b000a017405140058152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35490 : (runProg 6 (evenMask 217) (s35490,get4 s35490 0) p35490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h11 h20 h64 h68 h75 h76 h84 h87 h96 h99 h100 h103 h104 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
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
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s35490 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R Z6994 u99 99),(R u1 Z5 1)⟩,⟨(R Z916 u84 84),(R (R (R Z5123 u20 20) u84 84) u96 96),(R Z7734 u99 99),(R Z916 u84 84)⟩,⟨Z1885,(R Z5675 u100 100),Z1885,Z1885⟩,⟨Z2770,(R Z6466 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z272,Z4230,(R Z7145 u99 99),Z272⟩,⟨(R u7 Z1145 7),(R Z5252 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5842 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6662,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z486,Z4654,Z7412,Z486⟩,⟨Z1385,Z5425,Z1385,Z1385⟩,⟨Z2330,Z6068,Z2330,Z2330⟩,⟨Z3324,(R Z6791 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z705,(R Z5035 u127 127),(R Z7550 u99 99),Z705⟩,⟨Z1623,Z5577,Z1623,Z1623⟩,⟨(R u121 Z2544 121),Z6298,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,(R (R Z6866 u68 68) u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,Z7032,(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5146 u20 20) u84 84),Z7763,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z5710,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2828,Z6520,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4395,Z7168,(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5306 u127 127),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2194,(R Z5954 u68 68),Z2194,Z2194⟩,⟨(R u121 Z3060 121),(R Z6715 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R (R Z4908 u20 20) u84 84) u96 96),Z7442,(R u76 (R Z598 u68 68) 76)⟩,⟨Z1458,(R (R Z5453 u100 100) u127 127),Z1458,Z1458⟩,⟨(R u126 Z2390 126),Z6112,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,(R Z6809 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5061 u20 20) u84 84) u100 100),Z7593,(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5602 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,Z6338,Z2598,Z2598⟩,⟨Z3615,Z6893,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,Z7079,(R u1 Z41 1)⟩,⟨Z1074,(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z7799 u99 99),Z1074⟩,⟨(R u7 Z1990 7),Z5768,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6568,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4467 u96 96) u127 127),Z7316,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1282,(R Z5348 u96 96),Z1282,Z1282⟩,⟨Z2244,(R Z5990 u68 68),Z2244,Z2244⟩,⟨(R u126 Z3197 126),(R Z6734 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z646,(R Z4939 u96 96),(R Z7472 u99 99),Z646⟩,⟨Z1498,(R Z5508 u127 127),Z1498,Z1498⟩,⟨Z2423,Z6154,Z2423,Z2423⟩,⟨Z3443,(R Z6829 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z5082 u20 20) u84 84),(R Z7616 u99 99),(R Z808 u96 96)⟩,⟨(R Z1759 u100 100),(R Z5628 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2660 u99 99),(R Z6374 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3674,Z6937,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z4150 u20 20) u84 84),Z7110,(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1116,(R Z5207 u127 127),Z7849,Z1116⟩,⟨(R u57 Z2089 57),Z5800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z6618,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R Z4588 u127 127),Z7359,Z440⟩,⟨Z1338,Z5399,Z1338,Z1338⟩,⟨Z2274,(R Z6026 u68 68),Z2274,Z2274⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6771 u68 68),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z683,(R Z4984 u96 96),Z7512,Z683⟩,⟨Z1566,(R (R Z5531 u100 100) u127 127),Z1566,Z1566⟩,⟨(R u104 Z2482 104),Z6256,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3500,(R Z6847 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z882,(R (R Z5100 u20 20) u84 84),Z7695,Z882⟩,⟨Z1820,(R Z5645 u96 96),Z1820,Z1820⟩,⟨Z2703,(R Z6422 u99 99),Z2703,Z2703⟩,⟨Z3737,Z6962,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,(R Z7002 u99 99),(R u1 Z13 1)⟩,⟨Z935,(R (R (R Z5127 u20 20) u84 84) u100 100),(R Z7741 u99 99),Z935⟩,⟨Z1902,(R Z5683 u100 100),Z1902,Z1902⟩,⟨(R u126 Z2806 126),Z6480,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z295,(R Z4250 u127 127),Z7150,Z295⟩,⟨Z1182,Z5263,Z1182,Z1182⟩,⟨Z2164,(R Z5851 u127 127),Z2164,Z2164⟩,⟨Z3018,Z6670,Z3018,Z3018⟩⟩,⟨⟨(R (R u11 (R Z515 u3 3) 11) u12 12),Z4702,(R Z7416 u99 99),(R (R u11 (R Z515 u3 3) 11) u12 12)⟩,⟨(R Z1392 u75 75),(R Z5430 u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2339,Z6078,Z2339,Z2339⟩,⟨Z3351,(R Z6795 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),(R Z5041 u127 127),Z7562,(R u7 Z714 7)⟩,⟨Z1659,(R Z5585 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6306,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,(R Z6872 u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,Z7059,(R u65 Z29 65)⟩,⟨Z1036,(R (R Z5155 u20 20) u84 84),(R Z7769 u99 99),Z1036⟩,⟨(R u104 Z1953 104),Z5734,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2837,Z6528,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z324 71),(R Z4418 u127 127),Z7293,(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z5317,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u11 Z2207 11),(R Z5966 u68 68),(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨(R Z3095 u58 58),(R Z6719 u68 68),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z609,(R (R Z4914 u20 20) u84 84),Z7450,Z609⟩,⟨(R (R Z1471 u30 30) u61 61),Z5474,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2396,Z6120,Z2396,Z2396⟩,⟨Z3388,(R Z6814 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z762,(R (R Z5066 u20 20) u84 84),Z7597,Z762⟩,⟨Z1714,(R Z5610 u96 96),Z1714,Z1714⟩,⟨Z2608,Z6348,Z2608,Z2608⟩,⟨Z3642,Z6898,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,Z7087,(R u1 Z45 1)⟩,⟨Z1079,(R (R (R Z5177 u20 20) u84 84) u127 127),Z7804,Z1079⟩,⟨(R u7 Z1996 7),(R Z5773 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2910 104),Z6580,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z387,(R Z4486 u100 100),Z7324,Z387⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5353 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2250,(R Z5998 u68 68),Z2250,Z2250⟩,⟨(R u126 Z3205 126),(R Z6739 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z651,(R Z4953 u96 96),Z7485,Z651⟩,⟨(R u126 Z1536 126),(R Z5512 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2428,Z6166,Z2428,Z2428⟩,⟨Z3451,(R Z6833 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5086 u20 20) u84 84),Z7628,(R u1 Z823 1)⟩,⟨Z1763,(R Z5632 u96 96),Z1763,Z1763⟩,⟨(R Z2665 u99 99),Z6390,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3707,Z6943,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4166 u20 20) u84 84),Z7120,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,Z5227,Z1123,Z1123⟩,⟨(R u121 Z2115 121),(R Z5816 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z6628,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4603,(R Z7379 u99 99),(R Z464 u12 12)⟩,⟨Z1346,(R Z5407 u127 127),Z1346,Z1346⟩,⟨(R u76 Z2281 76),Z6040,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6777 u68 68),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z689,(R (R Z4990 u96 96) u127 127),Z7518,Z689⟩,⟨Z1579,Z5551,Z1579,Z1579⟩,⟨(R u104 Z2491 104),Z6264,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3506,(R Z6852 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5108 u20 20) u84 84),Z7702,(R Z888 u20 20)⟩,⟨Z1827,(R (R Z5649 u96 96) u127 127),Z1827,Z1827⟩,⟨(R (R Z2717 u84 84) u100 100),Z6436,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3750,Z6967,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z7013,(R u1 Z17 1)⟩,⟨(R (R Z942 u3 3) u20 20),(R (R (R Z5133 u20 20) u84 84) u100 100),Z7746,(R (R Z942 u3 3) u20 20)⟩,⟨(R Z1919 u103 103),(R Z5689 u100 100),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 Z2813 126),Z6492,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4299,(R Z7155 u99 99),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),(R Z5284 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2180,(R Z5861 u127 127),Z2180,Z2180⟩,⟨(R u57 Z3032 57),Z6694,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4710,(R Z7427 u99 99),(R u76 Z585 76)⟩,⟨Z1398,(R Z5435 u96 96),Z1398,Z1398⟩,⟨Z2346,Z6092,Z2346,Z2346⟩,⟨Z3357,(R Z6800 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u11 (R u7 Z722 7) 11),Z5052,Z7578,(R u11 (R u7 Z722 7) 11)⟩,⟨(R u1 Z1674 1),(R (R Z5589 u96 96) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6314,Z2576,Z2576⟩,⟨Z3593,(R Z6880 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3903 u20 20) u84 84),Z7065,(R u65 Z33 65)⟩,⟨Z1049,(R (R Z5159 u20 20) u84 84),(R Z7779 u99 99),Z1049⟩,⟨Z1959,(R Z5742 u127 127),Z1959,Z1959⟩,⟨Z2843,(R Z6542 u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z335 7),(R Z4434 u96 96),(R Z7300 u99 99),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R Z5327 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2236 u99 99),(R Z5974 u68 68),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3117,(R (R Z6724 u68 68) u99 99),Z3117,Z3117⟩⟩,⟨⟨Z623,(R Z4924 u96 96),(R Z7461 u99 99),Z623⟩,⟨Z1478,Z5486,Z1478,Z1478⟩,⟨Z2406,Z6128,Z2406,Z2406⟩,⟨Z3415,(R Z6818 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5072 u20 20) u84 84) u127 127),Z7604,(R Z779 u12 12)⟩,⟨Z1726,(R Z5615 u96 96),Z1726,Z1726⟩,⟨Z2619,Z6356,Z2619,Z2619⟩,⟨Z3649,Z6920,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4122 u20 20) u84 84),Z7097,(R u65 Z69 65)⟩,⟨Z1104,(R (R (R Z5186 u20 20) u84 84) u127 127),(R Z7819 u99 99),Z1104⟩,⟨(R u104 Z2072 104),Z5786,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2917,Z6594,Z2917,Z2917⟩⟩,⟨⟨(R u11 (R u1 Z401 1) 11),Z4514,Z7339,(R u11 (R u1 Z401 1) 11)⟩,⟨Z1320,Z5375,Z1320,Z1320⟩,⟨Z2259,(R Z6006 u68 68),Z2259,Z2259⟩,⟨(R u126 Z3209 126),(R Z6744 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z657,(R Z4967 u100 100),Z7492,Z657⟩,⟨(R Z1547 u96 96),(R Z5516 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6238,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3458,(R Z6838 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5090 u20 20) u84 84) u100 100),Z7656,(R u65 Z847 65)⟩,⟨Z1770,(R Z5636 u96 96),Z1770,Z1770⟩,⟨Z2674,Z6400,Z2674,Z2674⟩,⟨Z3713,Z6950,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4182 u20 20) u84 84),Z7126,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,(R Z5236 u96 96),Z1127,Z1127⟩,⟨(R u121 Z2123 121),Z5829,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),(R Z6640 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z472,Z4630,Z7398,Z472⟩,⟨(R u11 Z1358 11),(R Z5416 u127 127),(R u11 Z1358 11),(R u11 Z1358 11)⟩,⟨Z2295,Z6048,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6782 u68 68),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z695,(R (R Z5001 u100 100) u127 127),Z7531,Z695⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z5561,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2507,Z6272,Z2507,Z2507⟩,⟨Z3522,(R (R Z6856 u68 68) u99 99),Z3522,Z3522⟩⟩,⟨⟨Z908,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),(R Z7714 u99 99),Z908⟩,⟨Z1834,(R Z5656 u100 100),Z1834,Z1834⟩,⟨(R (R Z2740 u54 54) u61 61),Z6446,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3763,(R Z6975 u99 99),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R Z7019 u99 99),(R u65 Z21 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5138 u20 20) u84 84),(R Z7751 u99 99),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1923 u103 103),(R Z5696 u100 100),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2821,(R Z6506 u99 99),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z310 7),(R Z4370 u96 96),Z7160,(R u7 Z310 7)⟩,⟨Z1224,Z5298,Z1224,Z1224⟩,⟨Z2187,Z5869,Z2187,Z2187⟩,⟨(R u121 Z3047 121),Z6706,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 (R (R Z594 u68 68) u75 75) 76),(R Z4732 u127 127),Z7435,(R u76 (R (R Z594 u68 68) u75 75) 76)⟩,⟨(R u76 Z1430 76),(R Z5439 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2382 126),Z6100,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,(R Z6805 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),(R Z5056 u127 127),Z7588,(R u71 Z739 71)⟩,⟨Z1680,(R (R Z5596 u96 96) u100 100),Z1680,Z1680⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6322 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3609,Z6888,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3947,Z7073,(R u1 Z37 1)⟩,⟨Z1067,(R (R Z5163 u20 20) u84 84),Z7791,Z1067⟩,⟨(R u104 Z1965 104),Z5754,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2852,Z6558,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z340 7),(R Z4458 u96 96),Z7309,(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5342 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z5982 u68 68),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R Z3123 u128 128),(R Z6729 u68 68),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z635,Z4932,Z7466,Z635⟩,⟨Z1490,(R Z5498 u127 127),Z1490,Z1490⟩,⟨Z2413,Z6138,Z2413,Z2413⟩,⟨Z3427,(R Z6823 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5077 u20 20) u84 84),Z7609,(R u76 Z785 76)⟩,⟨Z1746,(R Z5622 u96 96),Z1746,Z1746⟩,⟨Z2634,Z6366,Z2634,Z2634⟩,⟨Z3663,Z6932,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4138 u20 20) u84 84) u96 96),Z7103,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R (R (R Z5191 u20 20) u84 84) u127 127),(R Z7829 u99 99),Z1109⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5794,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u57 Z2945 57),(R Z6604 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4566,Z7349,(R u65 Z422 65)⟩,⟨Z1328,(R Z5381 u127 127),Z1328,Z1328⟩,⟨(R Z2268 u12 12),(R Z6018 u68 68),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u64 Z3221 64),(R Z6764 u68 68),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4979 u96 96) u100 100),Z7502,(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,(R (R Z5520 u96 96) u127 127),Z1557,Z1557⟩,⟨(R (R Z2453 u103 103) u127 127),Z6246,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3472,(R Z6842 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5095 u20 20) u84 84),Z7689,(R u65 Z854 65)⟩,⟨(R Z1788 u3 3),(R Z5641 u96 96),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2683,Z6412,Z2683,Z2683⟩,⟨Z3725,Z6956,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z267,Z4200,Z7135,Z267⟩,⟨(R u7 Z1137 7),(R Z5243 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z5837 u127 127),Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z6648 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4646 u127 127),Z7402,(R u76 Z480 76)⟩,⟨Z1369,Z5421,Z1369,Z1369⟩,⟨(R (R Z2319 u46 46) u61 61),Z6058,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3320,(R (R Z6786 u68 68) u99 99),Z3320,Z3320⟩⟩,⟨⟨Z701,Z5022,Z7540,Z701⟩,⟨Z1612,Z5568,Z1612,Z1612⟩,⟨(R u121 Z2535 121),Z6288,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,(R Z6861 u68 68),Z3547,Z3547⟩⟩,⟨⟨(R Z912 u84 84),(R (R (R Z5119 u20 20) u84 84) u96 96),Z7727,(R Z912 u84 84)⟩,⟨Z1871,(R Z5666 u100 100),Z1871,Z1871⟩,⟨Z2761,Z6456,Z2761,Z2761⟩,⟨Z3780,(R Z6985 u99 99),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,Z6997,(R u1 Z6 1)⟩,⟨Z917,(R (R (R Z5124 u20 20) u84 84) u96 96),Z7737,Z917⟩,⟨Z1893,(R Z5676 u100 100),Z1893,Z1893⟩,⟨Z2771,(R Z6468 u99 99),Z2771,Z2771⟩⟩,⟨⟨Z288,Z4234,Z7146,Z288⟩,⟨(R u7 Z1146 7),(R (R Z5257 u100 100) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5846 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6664,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z491,Z4659,Z7413,Z491⟩,⟨(R Z1388 u75 75),Z5426,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2332,Z6070,Z2332,Z2332⟩,⟨Z3325,(R Z6792 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z707 7),Z5038,(R Z7551 u99 99),(R u7 Z707 7)⟩,⟨(R u64 Z1624 64),(R Z5580 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2547 121),Z6300,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,(R (R Z6867 u68 68) u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,Z7034,(R u65 Z26 65)⟩,⟨Z1025,(R (R (R Z5147 u20 20) u84 84) u127 127),Z7764,Z1025⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5715,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2830,Z6522,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z318 71),Z4406,Z7169,(R u71 Z318 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5309 u127 127),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u11 Z2196 11),(R Z5956 u68 68),(R u11 Z2196 11),(R u11 Z2196 11)⟩,⟨(R Z3069 u127 127),(R Z6716 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z599,(R (R (R Z4909 u20 20) u84 84) u100 100),Z7444,Z599⟩,⟨Z1461,Z5457,Z1461,Z1461⟩,⟨(R u126 Z2391 126),Z6114,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,(R Z6810 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5063 u20 20) u84 84),Z7594,(R Z754 u75 75)⟩,⟨(R u65 Z1704 65),(R Z5604 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2599,Z6340,Z2599,Z2599⟩,⟨Z3620,(R Z6894 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,Z7080,(R u1 Z42 1)⟩,⟨(R Z1075 u87 87),(R (R Z5172 u20 20) u84 84),(R Z7800 u99 99),(R Z1075 u87 87)⟩,⟨(R u7 Z1992 7),Z5770,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z6570,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4468 u96 96) u127 127),Z7321,(R u71 Z368 71)⟩,⟨Z1288,(R Z5349 u96 96),Z1288,Z1288⟩,⟨Z2245,(R Z5992 u68 68),Z2245,Z2245⟩,⟨(R u126 Z3198 126),(R Z6735 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z647,Z4942,(R Z7473 u99 99),Z647⟩,⟨Z1499,(R (R Z5509 u96 96) u100 100),Z1499,Z1499⟩,⟨Z2425,Z6158,Z2425,Z2425⟩,⟨Z3445,(R Z6830 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z811,(R (R Z5083 u20 20) u84 84),Z7621,Z811⟩,⟨(R Z1760 u100 100),(R Z5629 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2662 u99 99),(R Z6376 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3675,(R Z6939 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z4154 u20 20) u84 84),Z7114,(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨Z1118,(R Z5209 u96 96),Z7851,Z1118⟩,⟨(R u57 Z2091 57),(R Z5801 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2950 121),Z6620,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,Z4590,Z7366,Z459⟩,⟨Z1339,Z5400,Z1339,Z1339⟩,⟨(R u76 Z2275 76),(R Z6028 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z6772 u68 68) u99 99),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z684,(R Z4985 u96 96),Z7513,Z684⟩,⟨Z1574,Z5534,Z1574,Z1574⟩,⟨(R u104 Z2485 104),Z6258,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3501,(R Z6848 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z884,(R (R (R Z5101 u20 20) u84 84) u127 127),(R Z7698 u99 99),Z884⟩,⟨Z1821,(R (R Z5646 u96 96) u127 127),Z1821,Z1821⟩,⟨(R Z2713 u100 100),(R Z6424 u99 99),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3738,Z6963,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,Z7005,(R u1 Z14 1)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R (R Z5128 u20 20) u84 84) u100 100),Z7742,(R (R Z938 u3 3) u20 20)⟩,⟨Z1903,(R Z5685 u100 100),Z1903,Z1903⟩,⟨(R u126 Z2807 126),Z6484,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z296,Z4259,Z7151,Z296⟩,⟨Z1197,(R Z5267 u127 127),Z1197,Z1197⟩,⟨Z2171,(R Z5852 u127 127),Z2171,Z2171⟩,⟨(R u57 Z3029 57),Z6672,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u11 (R Z518 u3 3) 11) u12 12),Z4704,Z7419,(R (R u11 (R Z518 u3 3) 11) u12 12)⟩,⟨(R Z1393 u75 75),(R (R Z5431 u96 96) u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨Z3352,(R Z6796 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u11 (R u7 Z716 7) 11),Z5043,Z7563,(R u11 (R u7 Z716 7) 11)⟩,⟨(R u1 Z1663 1),(R Z5586 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z6308,Z2556,Z2556⟩,⟨Z3572,(R Z6873 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7060,(R u65 Z30 65)⟩,⟨Z1038,(R (R (R Z5156 u20 20) u84 84) u127 127),Z7772,Z1038⟩,⟨(R u104 Z1954 104),(R Z5737 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2838,Z6532,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z327 71),(R Z4420 u127 127),Z7294,(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),Z5319,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u11 Z2208 11),(R Z5968 u68 68),(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3105,(R Z6720 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z618,(R (R Z4915 u20 20) u84 84),(R Z7454 u99 99),Z618⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5480 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6122,Z2401,Z2401⟩,⟨Z3390,(R Z6815 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z772,(R (R Z5068 u20 20) u84 84),(R Z7598 u99 99),Z772⟩,⟨Z1715,(R Z5611 u96 96),Z1715,Z1715⟩,⟨Z2611,Z6350,Z2611,Z2611⟩,⟨Z3644,Z6899,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4107,Z7092,(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5179 u20 20) u84 84),Z7812,Z1082⟩,⟨(R u7 Z1997 7),Z5777,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2911,Z6586,Z2911,Z2911⟩⟩,⟨⟨(R u11 (R u1 Z389 1) 11),(R Z4490 u100 100),(R Z7325 u99 99),(R u11 (R u1 Z389 1) 11)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5361 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2253,(R Z6000 u68 68),Z2253,Z2253⟩,⟨(R u126 Z3206 126),(R Z6740 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z652,Z4961,Z7489,Z652⟩,⟨(R u126 Z1544 126),(R Z5513 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2431,Z6168,Z2431,Z2431⟩,⟨Z3454,(R Z6835 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5087 u20 20) u84 84) u127 127),(R Z7636 u99 99),(R u65 Z840 65)⟩,⟨(R Z1764 u100 100),(R Z5633 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2666,Z6392,Z2666,Z2666⟩,⟨Z3708,Z6944,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4170 u20 20) u84 84),(R Z7121 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,Z5231,Z1124,Z1124⟩,⟨(R u121 Z2117 121),Z5821,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),(R Z6630 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4610,Z7384,(R u76 Z467 76)⟩,⟨(R u11 Z1347 11),(R Z5411 u127 127),(R u11 Z1347 11),(R u11 Z1347 11)⟩,⟨(R u76 Z2284 76),Z6042,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6779 u68 68),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z690,(R Z4994 u100 100),Z7522,Z690⟩,⟨Z1591,Z5555,Z1591,Z1591⟩,⟨(R u104 Z2495 104),(R Z6266 u99 99),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3517,(R Z6853 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z895,(R (R Z5110 u20 20) u84 84),(R Z7705 u99 99),Z895⟩,⟨Z1828,(R Z5650 u96 96),Z1828,Z1828⟩,⟨(R (R Z2718 u84 84) u100 100),Z6438,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3754,Z6968,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3825,Z7014,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z943 u3 3),(R (R (R Z5134 u20 20) u84 84) u100 100),Z7747,(R Z943 u3 3)⟩,⟨(R Z1920 u103 103),(R Z5691 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 Z2815 126),Z6500,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4306,(R Z7156 u99 99),(R u7 Z305 7)⟩,⟨(R Z1205 u20 20),Z5288,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2183,(R Z5862 u127 127),Z2183,Z2183⟩,⟨(R u57 Z3033 57),Z6700,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4716,Z7430,(R u76 Z588 76)⟩,⟨Z1401,(R Z5436 u96 96),Z1401,Z1401⟩,⟨Z2347,Z6094,Z2347,Z2347⟩,⟨Z3359,(R Z6802 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u11 (R u7 Z723 7) 11),(R Z5053 u127 127),Z7580,(R u11 (R u7 Z723 7) 11)⟩,⟨(R u1 Z1675 1),(R (R Z5591 u96 96) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6316,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3594,(R Z6881 u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3931,Z7069,(R u65 Z34 65)⟩,⟨Z1054,(R (R Z5160 u20 20) u84 84),(R Z7780 u99 99),Z1054⟩,⟨(R u104 Z1961 104),Z5748,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2848,(R Z6544 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),(R Z4442 u96 96),Z7303,(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),Z5333,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z5976 u68 68),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R Z3118 u128 128),(R Z6725 u68 68),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z625,(R Z4925 u100 100),Z7462,Z625⟩,⟨Z1479,(R Z5487 u127 127),Z1479,Z1479⟩,⟨Z2407,Z6130,Z2407,Z2407⟩,⟨Z3422,(R Z6819 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5073 u20 20) u84 84),(R Z7605 u99 99),(R Z780 u12 12)⟩,⟨Z1729,(R (R Z5616 u96 96) u127 127),Z1729,Z1729⟩,⟨Z2620,Z6358,Z2620,Z2620⟩,⟨Z3651,Z6923,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4126 u20 20) u84 84),Z7099,(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5187 u20 20) u84 84),(R Z7821 u99 99),Z1105⟩,⟨(R u104 Z2076 104),(R Z5787 u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2920 104),Z6596,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u11 (R u1 Z402 1) 11),Z4530,Z7344,(R u11 (R u1 Z402 1) 11)⟩,⟨Z1322,Z5376,Z1322,Z1322⟩,⟨(R Z2264 u12 12),(R Z6008 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6745 u68 68),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z663,Z4971,(R Z7494 u99 99),Z663⟩,⟨Z1553,(R Z5517 u96 96),Z1553,Z1553⟩,⟨(R Z2449 u103 103),Z6240,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3469,(R Z6839 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5092 u20 20) u84 84),Z7663,(R u65 Z849 65)⟩,⟨Z1771,(R (R Z5637 u96 96) u127 127),Z1771,Z1771⟩,⟨Z2677,Z6404,Z2677,Z2677⟩,⟨Z3715,Z6951,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4184 u20 20) u84 84),Z7127,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R Z5237 u96 96),Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R Z5831 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2958 121),(R Z6642 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z476,Z4632,Z7399,Z476⟩,⟨(R u11 Z1361 11),(R Z5417 u127 127),(R u11 Z1361 11),(R u11 Z1361 11)⟩,⟨Z2310,Z6050,Z2310,Z2310⟩,⟨Z3317,(R Z6783 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z696,Z5010,(R Z7532 u99 99),Z696⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5562,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6278,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z6857 u68 68),Z3524,Z3524⟩⟩,⟨⟨Z909,(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z7715 u99 99),Z909⟩,⟨Z1838,(R (R Z5662 u100 100) u127 127),Z1838,Z1838⟩,⟨(R (R Z2743 u54 54) u61 61),Z6448,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3775,Z6978,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7020 u99 99),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5139 u20 20) u84 84),(R Z7752 u99 99),(R Z967 u84 84)⟩,⟨Z1924,(R (R Z5697 u100 100) u127 127),Z1924,Z1924⟩,⟨Z2825,(R Z6508 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),Z4382,Z7161,(R u7 Z314 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5301,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2188,(R Z5870 u127 127),Z2188,Z2188⟩,⟨(R u121 Z3048 121),Z6708,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R (R Z4904 u20 20) u84 84),Z7436,(R u76 (R Z595 u75 75) 76)⟩,⟨(R u76 Z1436 76),(R Z5440 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2384 126),Z6106,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,(R Z6806 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5057 u20 20) u84 84),Z7589,(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,(R Z6324 u99 99),Z2589,Z2589⟩,⟨Z3610,Z6889,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3971 u127 127),(R Z7075 u99 99),(R u1 Z38 1)⟩,⟨(R Z1070 u87 87),(R (R (R Z5164 u20 20) u84 84) u127 127),Z7792,(R Z1070 u87 87)⟩,⟨(R u104 Z1966 104),Z5757,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2874 u87 87) u103 103),Z6560,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4459 u96 96),Z7310,(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R Z5344 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2241 u75 75) u99 99),(R Z5984 u68 68),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6730 u68 68),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z638,Z4934,Z7467,Z638⟩,⟨Z1495,(R Z5502 u127 127),Z1495,Z1495⟩,⟨Z2417,(R Z6142 u99 99),Z2417,Z2417⟩,⟨Z3428,(R Z6825 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5078 u20 20) u84 84),Z7610,(R u76 Z791 76)⟩,⟨Z1755,(R Z5623 u96 96),Z1755,Z1755⟩,⟨Z2635,Z6368,Z2635,Z2635⟩,⟨Z3665,Z6933,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7105,(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1110,(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z7830 u99 99),Z1110⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5795 u127 127),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u57 Z2946 57),Z6608,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4575,Z7354,(R u65 Z430 65)⟩,⟨Z1331,Z5390,Z1331,Z1331⟩,⟨Z2269,(R Z6020 u68 68),Z2269,Z2269⟩,⟨Z3231,(R Z6766 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z679,(R Z4980 u96 96),Z7503,Z679⟩,⟨Z1558,(R Z5528 u100 100),Z1558,Z1558⟩,⟨Z2454,Z6248,Z2454,Z2454⟩,⟨Z3488,(R Z6844 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5096 u20 20) u84 84),(R Z7690 u99 99),(R u65 Z856 65)⟩,⟨(R Z1789 u3 3),(R (R Z5642 u96 96) u127 127),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2693,Z6416,Z2693,Z2693⟩,⟨Z3729,Z6958,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z268,(R Z4202 u96 96),Z7137,Z268⟩,⟨(R u7 Z1139 7),(R Z5245 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2140,Z5838,Z2140,Z2140⟩,⟨(R u121 Z2962 121),(R Z6650 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4648 u127 127),(R Z7404 u99 99),(R u76 Z481 76)⟩,⟨Z1372,Z5422,Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z6060,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,(R Z6787 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z702,Z5027,Z7543,Z702⟩,⟨Z1614,Z5570,Z1614,Z1614⟩,⟨(R u121 Z2538 121),Z6292,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3548,(R Z6862 u68 68),Z3548,Z3548⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5120 u20 20) u84 84) u96 96),Z7728,(R Z913 u84 84)⟩,⟨Z1874,(R Z5668 u100 100),Z1874,Z1874⟩,⟨Z2766,Z6460,Z2766,Z2766⟩,⟨Z3782,Z6988,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,Z6998,(R u1 Z7 1)⟩,⟨Z928,(R (R (R Z5125 u20 20) u84 84) u96 96),Z7738,Z928⟩,⟨Z1894,(R Z5678 u100 100),Z1894,Z1894⟩,⟨(R u126 Z2800 126),Z6472,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z293,Z4238,Z7148,Z293⟩,⟨(R u7 Z1148 7),Z5261,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5848,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6666,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u11 Z509 11),Z4666,Z7414,(R u11 Z509 11)⟩,⟨(R Z1390 u75 75),Z5427,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2334,(R Z6074 u99 99),Z2334,Z2334⟩,⟨Z3326,(R Z6793 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u11 (R u7 Z710 7) 11),Z5039,Z7554,(R u11 (R u7 Z710 7) 11)⟩,⟨(R u64 Z1625 64),Z5582,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 Z2548 121),Z6302,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R (R Z6868 u68 68) u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,Z7055,(R u65 Z27 65)⟩,⟨Z1027,(R (R Z5150 u20 20) u84 84),Z7765,Z1027⟩,⟨(R u104 Z1951 104),(R Z5716 u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2833,Z6524,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z319 71),Z4407,Z7170,(R u71 Z319 71)⟩,⟨Z1235,(R Z5312 u127 127),Z1235,Z1235⟩,⟨(R u11 Z2198 11),(R Z5958 u68 68),(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨Z3071,(R Z6717 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z605,(R (R Z4911 u20 20) u84 84),Z7445,Z605⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5463 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6116,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,(R (R Z6811 u68 68) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z758,(R (R Z5064 u20 20) u84 84),Z7595,Z758⟩,⟨(R Z1706 u99 99),(R Z5606 u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2602,Z6342,Z2602,Z2602⟩,⟨Z3627,Z6895,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,Z7081,(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5173 u20 20) u84 84),(R Z7801 u99 99),Z1076⟩,⟨(R u7 Z1993 7),Z5771,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2885,Z6572,Z2885,Z2885⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4470 u100 100),Z7322,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1302,(R Z5350 u96 96),Z1302,Z1302⟩,⟨Z2247,(R Z5994 u68 68),Z2247,Z2247⟩,⟨(R u126 Z3199 126),(R Z6737 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z649,Z4945,Z7475,Z649⟩,⟨(R u126 Z1533 126),(R Z5510 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2426,Z6160,Z2426,Z2426⟩,⟨Z3446,(R Z6831 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5084 u20 20) u84 84),Z7622,(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),(R Z5630 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2663 u99 99),Z6378,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3677,Z6940,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4158 u20 20) u84 84),Z7116,Z194⟩,⟨Z1119,(R Z5222 u96 96),Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R Z5810 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z6622,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4594,(R Z7370 u99 99),(R Z461 u12 12)⟩,⟨Z1340,Z5401,Z1340,Z1340⟩,⟨(R u76 Z2278 76),Z6030,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6773 u68 68),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z685,(R Z4987 u96 96),Z7514,Z685⟩,⟨Z1577,Z5538,Z1577,Z1577⟩,⟨Z2487,Z6260,Z2487,Z2487⟩,⟨Z3503,(R (R Z6849 u68 68) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5102 u20 20) u84 84) u96 96),Z7699,(R Z885 u20 20)⟩,⟨Z1822,(R Z5647 u96 96),Z1822,Z1822⟩,⟨(R (R Z2715 u84 84) u100 100),Z6428,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3739,(R Z6964 u99 99),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R Z7009 u99 99),(R u1 Z15 1)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z5131 u20 20) u84 84) u100 100),Z7744,(R (R Z940 u3 3) u20 20)⟩,⟨Z1905,(R (R Z5686 u100 100) u127 127),Z1905,Z1905⟩,⟨(R u126 Z2809 126),Z6486,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z297,(R Z4263 u96 96),(R Z7152 u99 99),Z297⟩,⟨Z1198,(R Z5276 u127 127),Z1198,Z1198⟩,⟨Z2173,Z5858,Z2173,Z2173⟩,⟨(R u57 Z3030 57),Z6690,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u11 (R Z519 u3 3) 11),(R Z4706 u127 127),Z7421,(R u11 (R Z519 u3 3) 11)⟩,⟨Z1394,(R Z5433 u96 96),Z1394,Z1394⟩,⟨Z2344,Z6086,Z2344,Z2344⟩,⟨Z3353,(R Z6798 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),Z5044,Z7568,(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R Z5587 u96 96) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6310,Z2560,Z2560⟩,⟨Z3574,(R Z6878 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7061 u99 99),(R u65 Z31 65)⟩,⟨Z1044,(R (R Z5157 u20 20) u84 84),Z7774,Z1044⟩,⟨Z1955,Z5739,Z1955,Z1955⟩,⟨Z2839,Z6534,Z2839,Z2839⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z4422 u96 96) u100 100),Z7298,(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u57 Z1248 57),Z5320,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z5970 u68 68),Z2210,Z2210⟩,⟨Z3106,(R Z6721 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z620,(R (R Z4919 u20 20) u84 84),Z7457,Z620⟩,⟨Z1475,Z5481,Z1475,Z1475⟩,⟨Z2402,Z6124,Z2402,Z2402⟩,⟨Z3412,(R Z6816 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z773,(R (R Z5069 u20 20) u84 84),Z7601,Z773⟩,⟨Z1723,(R Z5613 u96 96),Z1723,Z1723⟩,⟨Z2612,Z6352,Z2612,Z2612⟩,⟨Z3645,Z6900,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4110,Z7095,(R u65 Z67 65)⟩,⟨Z1088,(R (R Z5181 u20 20) u84 84),Z7813,Z1088⟩,⟨(R u104 Z2070 104),(R Z5778 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2914 104),Z6588,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4510 u100 100) u127 127),Z7328,(R u1 Z392 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5363,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2254,(R (R Z6002 u68 68) u99 99),Z2254,Z2254⟩,⟨(R u126 Z3207 126),(R (R Z6741 u68 68) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z653,(R Z4965 u127 127),Z7490,Z653⟩,⟨(R u126 Z1545 126),(R Z5514 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2434,Z6234,Z2434,Z2434⟩,⟨Z3455,(R Z6836 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5088 u20 20) u84 84),Z7639,(R u65 Z843 65)⟩,⟨Z1767,(R Z5634 u96 96),Z1767,Z1767⟩,⟨Z2669,Z6394,Z2669,Z2669⟩,⟨Z3710,Z6948,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4174 u20 20) u84 84),Z7122,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z5234 u127 127),Z1125,Z1125⟩,⟨(R u121 Z2119 121),(R Z5822 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),(R Z6632 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4614,Z7392,(R u76 Z469 76)⟩,⟨(R u11 Z1349 11),Z5413,(R u11 Z1349 11),(R u11 Z1349 11)⟩,⟨(R u76 Z2287 76),Z6044,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6780 u68 68),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z692,(R Z4998 u100 100),Z7523,Z692⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5558 u127 127),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u104 Z2498 104),(R Z6268 u99 99),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3519,(R Z6854 u68 68),Z3519,Z3519⟩⟩,⟨⟨Z897,(R (R Z5112 u20 20) u84 84),Z7708,Z897⟩,⟨Z1832,(R (R Z5651 u96 96) u127 127),Z1832,Z1832⟩,⟨Z2719,Z6440,Z2719,Z2719⟩,⟨Z3756,Z6969,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7016 u99 99),(R u65 Z19 65)⟩,⟨Z958,(R (R (R Z5136 u20 20) u84 84) u100 100),(R Z7748 u99 99),Z958⟩,⟨(R Z1921 u103 103),(R (R Z5692 u100 100) u127 127),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u126 Z2816 126),Z6502,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4310 u127 127),(R Z7157 u99 99),(R u7 Z306 7)⟩,⟨Z1206,Z5296,Z1206,Z1206⟩,⟨Z2185,(R Z5867 u127 127),Z2185,Z2185⟩,⟨(R u57 Z3034 57),Z6702,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4726 u127 127),Z7432,(R u76 Z591 76)⟩,⟨Z1407,(R Z5437 u96 96),Z1407,Z1407⟩,⟨(R u126 Z2377 126),Z6096,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,(R Z6803 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),Z5054,(R Z7581 u99 99),(R u7 Z725 7)⟩,⟨(R u1 Z1677 1),(R (R Z5592 u96 96) u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6318,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3595,(R Z6883 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3935,Z7070,Z35⟩,⟨Z1056,(R (R Z5161 u20 20) u84 84),(R Z7781 u99 99),Z1056⟩,⟨(R u104 Z1962 104),(R Z5749 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2849,Z6548,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z337 7),(R Z4450 u96 96),Z7305,(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R (R Z5340 u96 96) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u75 75),(R Z5978 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3119 u128 128),(R Z6727 u68 68),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z629,Z4929,Z7464,Z629⟩,⟨Z1481,Z5489,Z1481,Z1481⟩,⟨Z2408,Z6134,Z2408,Z2408⟩,⟨Z3424,(R Z6820 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z782,(R (R (R Z5075 u20 20) u84 84) u96 96),Z7606,Z782⟩,⟨Z1734,(R Z5618 u96 96),Z1734,Z1734⟩,⟨Z2623,Z6360,Z2623,Z2623⟩,⟨Z3653,(R Z6925 u99 99),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4130 u20 20) u84 84),(R Z7100 u99 99),(R u65 Z71 65)⟩,⟨Z1107,(R (R Z5188 u20 20) u84 84),(R Z7827 u99 99),Z1107⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5788 u127 127),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u104 Z2923 104),Z6600,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u65 Z418 65),Z4554,(R Z7346 u99 99),(R u65 Z418 65)⟩,⟨Z1325,Z5378,Z1325,Z1325⟩,⟨(R Z2265 u12 12),(R Z6014 u68 68),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u64 Z3219 64),(R Z6746 u68 68),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4975,Z7497,(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R Z5518 u96 96),Z1554,Z1554⟩,⟨(R (R Z2451 u103 103) u127 127),Z6242,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3470,(R Z6840 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5093 u20 20) u84 84),(R Z7669 u99 99),(R u65 Z851 65)⟩,⟨Z1773,(R Z5639 u96 96),Z1773,Z1773⟩,⟨Z2678,Z6408,Z2678,Z2678⟩,⟨Z3718,(R Z6952 u99 99),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7130 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5240 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z5834 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),(R Z6644 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4636,Z7400,(R u76 Z478 76)⟩,⟨Z1363,(R Z5418 u96 96),Z1363,Z1363⟩,⟨(R (R Z2316 u46 46) u61 61),Z6052,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3318,(R Z6784 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z699,(R Z5011 u127 127),Z7535,Z699⟩,⟨(R (R Z1605 u87 87) u127 127),Z5563,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2512 57),Z6284,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z6859 u68 68),Z3545,Z3545⟩⟩,⟨⟨Z910,(R (R (R Z5117 u20 20) u84 84) u96 96),(R Z7716 u99 99),Z910⟩,⟨(R Z1839 u40 40),(R Z5663 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6452,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3776,Z6983,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,Z7023,(R u65 Z23 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5141 u20 20) u84 84),(R Z7753 u99 99),(R (R Z968 u84 84) u87 87)⟩,⟨Z1931,(R (R Z5706 u100 100) u127 127),Z1931,Z1931⟩,⟨Z2826,Z6510,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),Z4386,Z7162,(R u7 Z315 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5302 u127 127),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2189,(R Z5871 u127 127),Z2189,Z2189⟩,⟨(R u121 Z3058 121),Z6710,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 (R (R Z596 u68 68) u75 75) 76),(R (R Z4905 u20 20) u84 84),(R Z7437 u99 99),(R u76 (R (R Z596 u68 68) u75 75) 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5441 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u126 Z2386 126),Z6108,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,(R Z6807 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5058 u20 20) u84 84),(R Z7590 u99 99),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5598 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2590,Z6328,Z2590,Z2590⟩,⟨Z3611,Z6890,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4050 u20 20) u84 84),Z7076,(R u1 Z39 1)⟩,⟨(R Z1072 u87 87),(R (R Z5165 u20 20) u84 84),Z7794,(R Z1072 u87 87)⟩,⟨Z1969,Z5758,Z1969,Z1969⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6562,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4462 u96 96),Z7311,(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z5345 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z5986 u68 68),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6732 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z641,Z4935,(R Z7468 u99 99),Z641⟩,⟨Z1496,(R Z5505 u127 127),Z1496,Z1496⟩,⟨Z2418,Z6146,Z2418,Z2418⟩,⟨Z3430,(R Z6827 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5079 u20 20) u84 84),Z7611,(R u76 Z795 76)⟩,⟨Z1757,(R (R Z5624 u96 96) u127 127),Z1757,Z1757⟩,⟨Z2637,Z6370,Z2637,Z2637⟩,⟨Z3668,Z6935,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7106,(R (R Z163 u3 3) u12 12)⟩,⟨Z1113,(R Z5195 u96 96),(R Z7832 u99 99),Z1113⟩,⟨Z2083,Z5798,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z6614,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4578,(R Z7355 u99 99),(R u65 Z431 65)⟩,⟨Z1336,Z5395,Z1336,Z1336⟩,⟨Z2271,(R Z6022 u68 68),Z2271,Z2271⟩,⟨(R Z3237 u61 61),(R Z6768 u68 68),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z680,(R Z4981 u96 96),(R Z7505 u99 99),Z680⟩,⟨Z1560,(R Z5529 u100 100),Z1560,Z1560⟩,⟨Z2461,Z6252,Z2461,Z2461⟩,⟨Z3489,(R Z6845 u68 68),Z3489,Z3489⟩⟩,⟨⟨Z859,(R (R Z5097 u20 20) u84 84),Z7693,Z859⟩,⟨(R Z1790 u3 3),(R Z5643 u96 96),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2694,Z6418,Z2694,Z2694⟩,⟨Z3732,Z6960,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z269,Z4214,(R Z7138 u99 99),Z269⟩,⟨(R u7 Z1141 7),(R (R Z5246 u96 96) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z5839,Z2145,Z2145⟩,⟨(R u121 Z2963 121),(R Z6652 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4650,Z7407,(R u76 Z482 76)⟩,⟨Z1374,Z5423,Z1374,Z1374⟩,⟨Z2325,Z6062,Z2325,Z2325⟩,⟨Z3322,(R Z6789 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z703,(R Z5028 u127 127),(R Z7548 u99 99),Z703⟩,⟨(R u64 Z1615 64),(R Z5571 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2541 121),Z6294,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,(R (R Z6863 u68 68) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5121 u20 20) u84 84) u96 96),Z7729,(R Z914 u84 84)⟩,⟨Z1876,(R Z5670 u100 100),Z1876,Z1876⟩,⟨Z2767,Z6462,Z2767,Z2767⟩,⟨Z3783,Z6989,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z6999,(R u1 Z12 1)⟩,⟨Z932,(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),Z7739,Z932⟩,⟨Z1897,(R (R Z5679 u100 100) u127 127),Z1897,Z1897⟩,⟨(R u126 Z2803 126),Z6478,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z294,Z4242,Z7149,Z294⟩,⟨(R u7 Z1149 7),Z5262,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5849 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6668,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u11 (R Z514 u3 3) 11) u12 12),(R Z4670 u127 127),Z7415,(R (R u11 (R Z514 u3 3) 11) u12 12)⟩,⟨(R Z1391 u75 75),Z5429,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2336,(R Z6076 u99 99),Z2336,Z2336⟩,⟨Z3328,(R Z6794 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z713 7),Z5040,Z7561,(R u7 Z713 7)⟩,⟨(R Z1627 u30 30),(R Z5583 u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2550 121),Z6304,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3569,(R Z6870 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,Z7057,(R u65 Z28 65)⟩,⟨Z1032,(R (R Z5151 u20 20) u84 84),Z7768,Z1032⟩,⟨(R u104 Z1952 104),Z5732,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2836,Z6526,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z320 71),Z4410,Z7172,(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R Z5314 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u11 Z2202 11),(R Z5960 u68 68),(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨(R u64 Z3088 64),(R Z6718 u68 68),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z606,(R (R Z4912 u20 20) u84 84),(R Z7446 u99 99),Z606⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5472 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6118,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,(R Z6812 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z761,(R (R Z5065 u20 20) u84 84),Z7596,Z761⟩,⟨Z1712,(R (R Z5607 u96 96) u127 127),Z1712,Z1712⟩,⟨Z2607,Z6344,Z2607,Z2607⟩,⟨Z3633,Z6897,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,Z7086,(R u1 Z44 1)⟩,⟨Z1077,(R (R Z5176 u20 20) u84 84),(R Z7802 u99 99),Z1077⟩,⟨(R u7 Z1995 7),Z5772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z2887 64),(R Z6576 u99 99),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4478 u100 100),Z7323,(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5351 u96 96) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2248,(R Z5996 u68 68),Z2248,Z2248⟩,⟨(R u126 Z3204 126),(R Z6738 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z650,(R Z4951 u127 127),Z7484,Z650⟩,⟨(R u126 Z1535 126),(R Z5511 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2427,Z6162,Z2427,Z2427⟩,⟨Z3447,(R (R Z6832 u68 68) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5085 u20 20) u84 84),Z7627,(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),(R (R Z5631 u96 96) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2664 u99 99),Z6380,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3679,Z6942,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4162 u20 20) u84 84),Z7119,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5223 u100 100),Z1121,Z1121⟩,⟨(R u121 Z2112 121),(R Z5815 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),Z6626,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4602,(R Z7377 u99 99),(R Z462 u12 12)⟩,⟨Z1341,(R Z5402 u127 127),Z1341,Z1341⟩,⟨Z2280,Z6032,Z2280,Z2280⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6775 u68 68),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z686,(R Z4989 u96 96),(R Z7515 u99 99),Z686⟩,⟨Z1578,(R Z5550 u127 127),Z1578,Z1578⟩,⟨(R u104 Z2489 104),Z6262,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3505,(R Z6850 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5107 u20 20) u84 84),Z7701,(R Z887 u20 20)⟩,⟨Z1826,(R Z5648 u96 96),Z1826,Z1826⟩,⟨(R (R Z2716 u84 84) u100 100),Z6434,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3741,Z6965,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7012,(R u1 Z16 1)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R (R Z5132 u20 20) u84 84) u100 100),Z7745,(R (R Z941 u3 3) u20 20)⟩,⟨Z1914,(R Z5687 u100 100),Z1914,Z1914⟩,⟨(R u126 Z2812 126),Z6488,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z298,Z4291,(R Z7154 u99 99),Z298⟩,⟨Z1202,Z5279,Z1202,Z1202⟩,⟨Z2177,(R Z5859 u127 127),Z2177,Z2177⟩,⟨(R u57 Z3031 57),Z6692,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4707 u127 127),Z7424,(R u76 Z584 76)⟩,⟨Z1395,(R Z5434 u96 96),Z1395,Z1395⟩,⟨Z2345,Z6090,Z2345,Z2345⟩,⟨Z3355,(R (R Z6799 u68 68) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R Z5046 u127 127),Z7577,(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5588 u96 96) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2564,Z6312,Z2564,Z2564⟩,⟨Z3589,(R Z6879 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7064,(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5158 u20 20) u84 84),(R Z7778 u99 99),Z1046⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨Z2840,Z6538,Z2840,Z2840⟩⟩,⟨⟨Z334,(R Z4430 u96 96),Z7299,Z334⟩,⟨(R u57 Z1250 57),(R Z5326 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2221,(R Z5972 u68 68),Z2221,Z2221⟩,⟨Z3107,(R Z6723 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z621,(R (R (R Z4920 u20 20) u84 84) u127 127),Z7459,Z621⟩,⟨Z1476,Z5484,Z1476,Z1476⟩,⟨Z2404,Z6126,Z2404,Z2404⟩,⟨Z3413,(R Z6817 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z774,(R (R Z5071 u20 20) u84 84),Z7603,Z774⟩,⟨Z1724,(R Z5614 u96 96),Z1724,Z1724⟩,⟨Z2613,Z6354,Z2613,Z2613⟩,⟨Z3647,Z6918,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,Z7096,(R u65 Z68 65)⟩,⟨Z1103,(R (R (R Z5182 u20 20) u84 84) u127 127),Z7815,Z1103⟩,⟨(R u104 Z2071 104),(R Z5785 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u104 Z2916 104),Z6592,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u11 (R u1 Z398 1) 11),(R (R Z4512 u100 100) u127 127),(R Z7336 u99 99),(R u11 (R u1 Z398 1) 11)⟩,⟨Z1316,(R Z5372 u127 127),Z1316,Z1316⟩,⟨Z2256,(R (R Z6004 u68 68) u99 99),Z2256,Z2256⟩,⟨(R u126 Z3208 126),(R Z6742 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z654,(R Z4966 u96 96),Z7491,Z654⟩,⟨(R u126 Z1546 126),(R Z5515 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2440,Z6236,Z2440,Z2440⟩,⟨Z3456,(R Z6837 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z7645 u99 99),(R u65 Z845 65)⟩,⟨Z1768,(R Z5635 u96 96),Z1768,Z1768⟩,⟨Z2672,Z6398,Z2672,Z2672⟩,⟨Z3712,Z6949,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4178 u20 20) u84 84),Z7124,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R (R Z5235 u96 96) u100 100),Z1126,Z1126⟩,⟨(R u121 Z2121 121),Z5828,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),(R Z6638 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4622,Z7393,(R u76 Z470 76)⟩,⟨(R u11 Z1355 11),(R Z5414 u127 127),(R u11 Z1355 11),(R u11 Z1355 11)⟩,⟨(R Z2289 u100 100),Z6046,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6781 u68 68),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z693,(R Z5000 u100 100),(R Z7524 u99 99),Z693⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5559,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R Z2503 u128 128),Z6270,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3521,(R Z6855 u68 68),Z3521,Z3521⟩⟩,⟨⟨Z899,(R (R (R Z5114 u20 20) u84 84) u127 127),Z7709,Z899⟩,⟨Z1833,(R (R Z5652 u96 96) u127 127),Z1833,Z1833⟩,⟨Z2735,Z6442,Z2735,Z2735⟩,⟨Z3757,Z6970,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R Z7018 u99 99),(R u65 Z20 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R Z7750 u99 99),(R (R Z964 u84 84) u87 87)⟩,⟨Z1922,(R Z5694 u100 100),Z1922,Z1922⟩,⟨(R u126 Z2818 126),Z6504,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4318 u96 96),Z7159,(R u7 Z309 7)⟩,⟨(R Z1207 u20 20),(R Z5297 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2186,(R Z5868 u127 127),Z2186,Z2186⟩,⟨(R u121 Z3046 121),Z6704,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 (R (R Z593 u68 68) u75 75) 76),(R Z4727 u127 127),Z7434,(R u76 (R (R Z593 u68 68) u75 75) 76)⟩,⟨(R u76 Z1423 76),(R Z5438 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2380 126),Z6098,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,(R Z6804 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),(R Z5055 u127 127),Z7584,(R u71 Z733 71)⟩,⟨(R u1 Z1678 1),(R (R Z5595 u96 96) u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2584 u58 58),Z6320,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3596,Z6886,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3939,Z7071,(R u1 Z36 1)⟩,⟨Z1058,(R (R Z5162 u20 20) u84 84),Z7783,Z1058⟩,⟨(R u104 Z1963 104),(R Z5752 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2850,Z6554,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z339 7),(R Z4454 u96 96),Z7307,(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z5341 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2239 u75 75) u99 99),(R Z5980 u68 68),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R Z3120 u128 128),(R Z6728 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z631,Z4931,Z7465,Z631⟩,⟨Z1487,(R Z5493 u127 127),Z1487,Z1487⟩,⟨Z2412,Z6136,Z2412,Z2412⟩,⟨Z3425,(R (R Z6822 u68 68) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5076 u20 20) u84 84) u100 100),Z7608,(R Z783 u12 12)⟩,⟨Z1744,(R Z5620 u96 96),Z1744,Z1744⟩,⟨Z2632,Z6362,Z2632,Z2632⟩,⟨Z3661,Z6928,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4134 u20 20) u84 84),Z7101,(R Z87 u68 68)⟩,⟨Z1108,(R (R (R Z5189 u20 20) u84 84) u127 127),(R Z7828 u99 99),Z1108⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z5792,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R Z2926 u128 128),(R Z6602 u99 99),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4558,Z7347,(R u65 Z421 65)⟩,⟨Z1326,Z5380,Z1326,Z1326⟩,⟨(R Z2267 u12 12),(R Z6016 u68 68),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 Z3220 64),(R Z6747 u68 68),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4978 u127 127),Z7501,(R (R Z676 u30 30) u46 46)⟩,⟨Z1555,(R Z5519 u96 96),Z1555,Z1555⟩,⟨(R (R Z2452 u103 103) u127 127),Z6244,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3471,(R (R Z6841 u68 68) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5094 u20 20) u84 84),Z7688,(R u65 Z853 65)⟩,⟨(R Z1787 u3 3),(R Z5640 u96 96),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2680,Z6410,Z2680,Z2680⟩,⟨Z3722,Z6955,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z247,Z4198,Z7133,Z247⟩,⟨(R u7 Z1135 7),(R Z5241 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5836 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),(R Z6646 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4642,Z7401,(R u76 Z479 76)⟩,⟨Z1368,(R Z5419 u100 100),Z1368,Z1368⟩,⟨(R (R Z2318 u46 46) u61 61),Z6056,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,(R Z6785 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z700,(R Z5020 u127 127),(R Z7539 u99 99),Z700⟩,⟨Z1611,(R Z5565 u127 127),Z1611,Z1611⟩,⟨(R u57 Z2518 57),Z6286,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,(R Z6860 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5118 u20 20) u84 84) u96 96),(R Z7717 u99 99),(R Z911 u84 84)⟩,⟨Z1842,(R Z5665 u100 100),Z1842,Z1842⟩,⟨(R Z2745 u61 61),Z6454,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3778,Z6984,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,Z7031,(R u65 Z24 65)⟩,⟨(R Z969 u87 87),(R (R Z5142 u20 20) u84 84),Z7757,(R Z969 u87 87)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5707 u100 100) u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2827,Z6512,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z316 7),Z4392,Z7167,(R u7 Z316 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5305,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u11 Z2193 11),(R Z5872 u127 127),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R u121 Z3059 121),(R Z6713 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 (R (R Z597 u68 68) u75 75) 76),(R (R Z4906 u20 20) u84 84),Z7440,(R u76 (R (R Z597 u68 68) u75 75) 76)⟩,⟨Z1447,(R (R Z5442 u96 96) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2388 126),Z6110,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,(R Z6808 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5060 u20 20) u84 84) u96 96),Z7591,(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5601 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6334,Z2596,Z2596⟩,⟨Z3613,Z6892,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4059,Z7078,(R u1 Z40 1)⟩,⟨(R Z1073 u87 87),(R (R Z5168 u20 20) u84 84),Z7796,(R Z1073 u87 87)⟩,⟨Z1975,Z5759,Z1975,Z1975⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6564,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4466 u96 96) u127 127),(R Z7313 u99 99),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5346 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z5988 u68 68),Z2243,Z2243⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6733 u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z644,(R Z4936 u127 127),(R Z7470 u99 99),Z644⟩,⟨Z1497,(R Z5507 u127 127),Z1497,Z1497⟩,⟨Z2420,Z6148,Z2420,Z2420⟩,⟨Z3441,(R Z6828 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5081 u20 20) u84 84),(R Z7614 u99 99),(R u76 Z797 76)⟩,⟨Z1758,(R Z5625 u96 96),Z1758,Z1758⟩,⟨Z2646,Z6372,Z2646,Z2646⟩,⟨Z3671,Z6936,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z4146 u20 20) u84 84),Z7107,(R (R Z164 u3 3) u20 20)⟩,⟨Z1114,Z5198,Z7837,Z1114⟩,⟨(R u57 Z2086 57),Z5799,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6616,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z436 u75 75),Z4582,Z7358,(R Z436 u75 75)⟩,⟨Z1337,Z5397,Z1337,Z1337⟩,⟨(R u76 Z2272 76),(R Z6024 u68 68),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6769 u68 68),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z681,(R Z4983 u96 96),Z7508,Z681⟩,⟨Z1564,(R Z5530 u100 100),Z1564,Z1564⟩,⟨(R u64 Z2464 64),Z6254,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3498,(R Z6846 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z864,(R (R Z5098 u20 20) u84 84),Z7694,Z864⟩,⟨(R Z1791 u3 3),(R Z5644 u96 96),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2697,Z6420,Z2697,Z2697⟩,⟨Z3733,Z6961,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z270,Z4218,Z7141,Z270⟩,⟨(R u7 Z1143 7),(R Z5247 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z5841,Z2151,Z2151⟩,⟨(R u121 Z2964 121),Z6660,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z483,Z4651,Z7409,Z483⟩,⟨Z1376,Z5424,Z1376,Z1376⟩,⟨Z2326,Z6066,Z2326,Z2326⟩,⟨Z3323,(R Z6790 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z704,Z5034,(R Z7549 u99 99),Z704⟩,⟨(R u64 Z1616 64),(R Z5576 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2542 121),Z6296,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,(R (R Z6865 u68 68) u99 99),Z3563,Z3563⟩⟩,⟨⟨Z915,(R (R (R Z5122 u20 20) u84 84) u96 96),Z7733,Z915⟩,⟨Z1879,(R (R Z5671 u100 100) u127 127),Z1879,Z1879⟩,⟨Z2769,Z6464,Z2769,Z2769⟩,⟨Z3784,Z6990,Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35490 ok35490)
