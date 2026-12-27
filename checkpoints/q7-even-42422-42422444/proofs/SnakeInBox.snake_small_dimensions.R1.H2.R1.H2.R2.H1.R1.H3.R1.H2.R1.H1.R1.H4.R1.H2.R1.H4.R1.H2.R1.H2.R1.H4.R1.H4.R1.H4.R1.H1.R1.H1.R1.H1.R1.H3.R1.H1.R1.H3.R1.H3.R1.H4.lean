import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s31427 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 8781587017975575740452) (lf 90117)) (node (lf 1008911880453062800) (lf 105557411561496) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736546106338197510) (lf 1144008871808630828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121098343) (lf 6272631650169745866760) (lf 8121098343) (lf 8121098343))) (node (node (lf 221195) (lf 9060319256) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 85767007567900) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 9150449851752004452406) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994799) (lf 6272586616372495335436) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7674638256168252833928) (lf 94563100622859) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849709) (lf 819749693805658152) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577716375) (lf 8265123246295321624660) (lf 16577716375) (lf 16577716375)) (node (lf 136905775325369) (lf 7010501419716539875348) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043492070650799079562) (lf 136347495530507) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 368669) (lf 1080992560946429992) (lf 368669) (lf 368669)) (node (lf 140202699612367) (lf 1103490771094913056) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473693) (lf 7674701303260138422298) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335431) (lf 3506533) (lf 7305793449980110340134) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1053936877918584856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436383241) (lf 1008911876090232884) (lf 5436383241) (lf 5436383241)) (node (lf 1925227) (lf 7969759126551875895304) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 136347495104523) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 8633850931400998748188) (lf 97318390292645) (lf 97318390292645)) (node (lf 131956429430990) (lf 1008911876090331200) (lf 131956429430990) (lf 131956429430990)) (node (lf 1657386792661942320) (lf 6494001588452941152268) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1220629) (lf 105562444922932) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 123151745187880) (lf 1466531) (lf 1466531)) (node (lf 6510288921) (lf 9150593986731289870426) (lf 6510288921) (lf 6510288921)) (node (lf 140204310257855) (lf 7674737328758622568468) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 121506840682645) (lf 1117012562409111563) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819292335) (lf 1144008871808237612) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 1103512763743715396) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 7231889376796291186720) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 909834889216999492) (lf 4630618117)) (node (lf 56628540153895) (lf 1116998268757737496) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 1008922871206674484) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 8191237149027105013768) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695889) (lf 1035913683047514123) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 864776895462899740) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 8855446067257749012544) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 7674737324360576057356) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 131950724382772) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 1080969471201902632) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510733439179) (lf 1080992560946430052) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 6493992586751244533782) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 128649974808587) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 9150449846254446313516) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778806307) (lf 6124985639985762959368) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 8191291205416773091360) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3473791) (lf 7969930296323065118788) (lf 581639)) (node (lf 22542605918217) (lf 119853479051288) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1117015860944044084) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834670) (lf 828743704692031500) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2214731785) (lf 116557561364520) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 9150539909450900865052) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 116554944118860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 8191048004439824875540) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233365) (lf 105562445217856) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261814) (lf 1117009263874179112) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 1103496267042521096) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 7969885235038023893014) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293657) (lf 1117024658312331376) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 9371900847131911159852) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 7674521149379438624776) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 7969786163542802956324) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 828759099599880230) (lf 286731)) (node (lf 2886000675) (lf 123151745089560) (lf 2886000675) (lf 2886000675)) (node (lf 5436399685) (lf 9150638997438796218412) (lf 5436399685) (lf 5436399685)) (node (lf 8121016361) (lf 7305649318299359805448) (lf 8121016361) (lf 8121016361))) (node (node (lf 1269899) (lf 116557561364504) (lf 1269899) (lf 1269899)) (node (lf 15771984035) (lf 85768618180636) (lf 15771984035) (lf 15771984035)) (node (lf 16040845519) (lf 1116992771199696950) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 6272613637970259607564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812127763) (lf 1008900880973791243) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 981879282806915112) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568621060246) (lf 9150593983432754987092) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 136905573990584) (lf 8781388850795878055956) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 15944730714125) (lf 1008922873824018516) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719620923834398) (lf 1144046255204073512) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9371954918371161129118) (lf 1103503965503078436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244321) (lf 7674755346455666966554) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3441003) (lf 8191246172719034187814) (lf 1597579)) (node (lf 55528357437477) (lf 123151745187864) (lf 55528357437477) (lf 55528357437477)) (node (lf 729169) (lf 1080969471201902644) (lf 729169) (lf 729169)) (node (lf 1630363545429098570) (lf 7674638242969750470664) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385041) (lf 774704900767711243) (lf 385041) (lf 385041)) (node (lf 130303739125925) (lf 85767007666204) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898670224) (lf 1080969471202000960) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057660081) (lf 7674611223571009454092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801155093) (lf 116553870114827) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 131948911951912) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885013) (lf 1117012562409193562) (lf 16711885013) (lf 16711885013)) (node (lf 140204243140798) (lf 7969930269934786052116) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 990879889489084556) (lf 123152013983755) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325151) (lf 819749696892747820) (lf 17114325151) (lf 17114325151)) (node (lf 123709890961569) (lf 6124949611188743929864) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211569) (lf 882806692772347936) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 1071964475802632260) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 6711509016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 1080980466318344244) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1062978719843958954) (lf 8191246156226359771144) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302663) (lf 1116978478823964700) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 8486367050803601473564) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 1053947873035321408) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 8781559983183671934988) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856673923078) (lf 139646432870411) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 119852807847976) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 1144050653250650212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 6272640665065582018582) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 136348770959460) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1008900880974053420) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 7305577260705321746440) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 7231871364596804927524) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1630343) (lf 9060319243) (lf 7969930297422576746566) (lf 1630343)) (node (lf 2751782921) (lf 126450683117592) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 131948912345140) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 7453151215494289850380) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436088337) (lf 126453166161960) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 9150593952646429409308) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 119853479051340) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114800375) (lf 6493974571253223391252) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573015638421438472) (lf 1116998268757737483) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819194011) (lf 1117012562409111592) (lf 12819194011) (lf 12819194011)) (node (lf 12913288357932668928030) (lf 134702523580428) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227927) (lf 6272613645666841002010) (lf 3227927) (lf 3227927))) (node (node (lf 106113677910173) (lf 85764591550488) (lf 106113677910173) (lf 106113677910173)) (node (lf 5704818755) (lf 8634058105779951190060) (lf 5704818755) (lf 5704818755)) (node (lf 131407143297191) (lf 7305604282303086018568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539277) (lf 1071957877390688292) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 855785095410728998) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 139646432772120) (lf 11476967587) (lf 11476967587)) (node (lf 5973352519) (lf 9372062976718496792620) (lf 5973352519) (lf 5973352519)) (node (lf 7584129065) (lf 828753600028393480) (lf 7584129065) (lf 7584129065))) (node (node (lf 42334217805837) (lf 123151744958475) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 1116978477548240924) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 981884781036519478) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762365821102) (lf 7674566187574735667212) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013707411) (lf 1053936877918584839) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1080958476085461032) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 9150621005030519259220) (lf 1777753) (lf 1777753)) (node (lf 16376496348) (lf 7674638249566820237332) (lf 16376496348) (lf 16376496348))) (node (node (lf 10477894764999764770828) (lf 1117009263874179083) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575599) (lf 94563100688428) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 134703329247300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 7231862355198526914592) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7969786166841337839658) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 136347495333912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 119852807847988) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 972878683709308936) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385055) (lf 864776894657298443) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 85768618278940) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933443) (lf 8634031095177303195712) (lf 5704933443) (lf 5704933443)) (node (lf 132507124760752) (lf 7453277316283856453644) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117108525670547) (lf 123154362794036) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 1035927976698888232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1080987063388242016) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 6493974572352735019030) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 1080987064931844192) (lf 2214846487) (lf 2214846487)) (node (lf 4362592289) (lf 9371765739143089799212) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714764448) (lf 7305541231908302716936) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473717) (lf 999900283084193824) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 972888582535184458) (lf 13221601413)) (node (lf 127005875298467) (lf 139646433067032) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 119853479051316) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 8191291192222633558024) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695903) (lf 9328558120) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1035913683047907356) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 9150620994035402981440) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859763) (lf 828744804740546580) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 1053942375476805643) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 131948912148520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 9150666053121420951658) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 7305703369191469744150) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 1117019159478976523) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1144008871808434220) (lf 13356277955) (lf 13356277955)) (node (lf 6778560549) (lf 5903633718300100444168) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 8191102056431446442020) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 85763786211339) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288670217) (lf 139646433263640) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 1080990361923141684) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 8781316788803793485836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456909) (lf 131950724382760) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 1116978477548732444) (lf 62125695672337) (lf 62125695672337)) (node (lf 14967054535) (lf 131948912345164) (lf 14967054535) (lf 14967054535)) (node (lf 17114783975) (lf 7453205263087864905748) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404368998033136959498) (lf 119852807847947) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752076954) (lf 1117015860944044072) (lf 12752076954) (lf 12752076954)) (node (lf 15101321423) (lf 1103489670912180246) (lf 15101321423) (lf 15101321423)) (node (lf 3424537) (lf 7674566195271317061658) (lf 3424537) (lf 3424537))) (node (node (lf 123705863938193) (lf 85767007469592) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 8486511174787770613804) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 6493974564656153624584) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424597) (lf 7674728330355460833316) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 936849888703545382) (lf 1335429)) (node (lf 12013854883) (lf 981879282806915096) (lf 12013854883) (lf 12013854883)) (node (lf 5973270537) (lf 1116992771199516724) (lf 5973270537) (lf 5973270537)) (node (lf 991345) (lf 8191102041038283653128) (lf 991345) (lf 991345))) (node (node (lf 95118293082253) (lf 126452897726488) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 774704902915325980) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223377) (lf 9150639002936354357302) (lf 6510223377) (lf 6510223377)) (node (lf 7584211025) (lf 7010501415318493364236) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161207443) (lf 1116987273641295883) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 105557411659816) (lf 3691421747) (lf 3691421747)) (node (lf 8120901717) (lf 9372062998708729348180) (lf 8120901717) (lf 8120901717)) (node (lf 1720444884563640382) (lf 7453367392674450538516) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 86322065875085) (lf 119853479051275) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 94564711301164) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457250336) (lf 1103490773510832196) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326247) (lf 6494001599448057430048) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 7674728336952530599984) (lf 2483101701)) (node (lf 11074289796) (lf 105558217064472) (lf 11074289796) (lf 11074289796)) (node (lf 99740291233317385788735498) (lf 128649974612020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307900137643) (lf 7305793433487435923464) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187979) (lf 954848892238331932) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907596) (lf 1116978477548339228) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 9150566950839874437184) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 936849886958714892) (lf 811091) (lf 811091))) (node (node (lf 116558702747794) (lf 126453166161972) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015777091751) (lf 954868679756480552) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224209946) (lf 9372063005305799114848) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 7674566193072293806102) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 1117015862219309152) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 8265006130714777223212) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 5534689829625983565832) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 7674728328156437577760) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3359103) (lf 7674737355146901635140) (lf 1105927)) (node (lf 1035927981061849222) (lf 1080980466318344216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12248998395249496195084) (lf 1144034160575987764) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574823) (lf 6051198665889813790732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957193) (lf 9060319272) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 8043735265026314502172) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 9150666030031676768320) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 8191029990041315360788) (lf 2007253) (lf 2007253))) (node (node (lf 18143619768329) (lf 954868679756480523) (lf 18143619768329) (lf 18143619768329)) (node (lf 12886417590) (lf 1008922871206674472) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 1103472077786349576) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 7305793441184017317910) (lf 3260687) (lf 3260687))) (node (node (lf 35736342732825) (lf 1117021358502264843) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 8486457131592242069548) (lf 13624729795) (lf 13624729795)) (node (lf 7449927719) (lf 6493929528659879837704) (lf 7449927719) (lf 7449927719)) (node (lf 3162443) (lf 7969759141945038684196) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9664798854) (lf 94560952975371) (lf 9664798854) (lf 9664798854)) (node (lf 10994736873683535806474) (lf 1144046255204073496) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027448519) (lf 1144042956669141044) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735759) (lf 6493929530858903093260) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14026940553) (lf 94561490010123) (lf 14026940553) (lf 14026940553)) (node (lf 91882494582086001678942224) (lf 9150638988642703196188) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14967005383) (lf 1117021358502264908) (lf 14967005383) (lf 14967005383)) (node (lf 16577781943) (lf 8781370836397368541204) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407060603027) (lf 9328951372) (lf 120407060603027) (lf 120407060603027)) (node (lf 532525) (lf 136347495727144) (lf 532525) (lf 532525)) (node (lf 140202833862815) (lf 1103492969715548186) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 7674611231267590848538) (lf 3277083) (lf 3277083))) (node (node (lf 1008894837821505680) (lf 1080949679992307736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13222035588) (lf 1035922479141126188) (lf 13222035588) (lf 13222035588)) (node (lf 7584145509) (lf 7674566185375712411656) (lf 7584145509) (lf 7584145509)) (node (lf 3359067) (lf 8191246171619522560036) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 8781650068370359042084) (lf 155653)) (node (lf 1335331) (lf 5100601368) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 8634112148975479734316) (lf 15503777987) (lf 15503777987)) (node (lf 925799) (lf 6493992579054663139336) (lf 925799) (lf 925799))) (node (node (lf 352267) (lf 5100470283) (lf 352267) (lf 352267)) (node (lf 15772000427) (lf 954848888546983964) (lf 15772000427) (lf 15772000427)) (node (lf 16040714443) (lf 954863182198439990) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485263) (lf 7231817308207136849932) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1204243) (lf 954857688062918700) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 864785690750451752) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577519767) (lf 981901273710936148) (lf 16577519767) (lf 16577519767)) (node (lf 136905708437720) (lf 7231862348601457147924) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1286173) (lf 136348770959436) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1117021358502264872) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 134702523777060) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522845) (lf 7305793443383040573466) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3539301) (lf 7674728331454972461094) (lf 1597575)) (node (lf 1351717) (lf 1116987273641295896) (lf 1351717) (lf 1351717)) (node (lf 729157) (lf 105559827677236) (lf 729157) (lf 729157)) (node (lf 61030076801099) (lf 828759097586614280) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 774704907479523466) (lf 136348770959384) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329751184) (lf 105559827775552) (lf 123159329751184) (lf 123159329751184)) (node (lf 132507192107217) (lf 828753600296828940) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801122323) (lf 5100699659) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466515) (lf 6711312424) (lf 1466515) (lf 1466515)) (node (lf 66526963769369) (lf 1035947767908565082) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203773386943) (lf 7969885233938512265236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506840682637) (lf 1117012563684425818) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819292319) (lf 819749695282135084) (lf 12819292319) (lf 12819292319)) (node (lf 123710025179297) (lf 5460866824533992112136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326251) (lf 7305676353091263610912) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 936856486981271620) (lf 4630683653)) (node (lf 56628540203047) (lf 116553870311448) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 116554944118836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1071986469458690250) (lf 7453376393276635529224) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302667) (lf 1053928081825431563) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 7822284264148849655836) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 9150593972437638709312) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 7674755338759085572108) (lf 2007267) (lf 2007267))) (node (node (lf 30238650343447) (lf 136348502523956) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 1116998268757737512) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510733373595) (lf 1117021358502264932) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 828752501456273430) (lf 3227913) (lf 3227913))) (node (node (lf 10805829787) (lf 131948912345099) (lf 10805829787) (lf 10805829787)) (node (lf 106115624272032) (lf 9371810775139363586092) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181492323) (lf 6493920521460625080328) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 6494001601647080685604) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 3506559) (lf 8191291225207982391364) (lf 1122439)) (node (lf 2751782949) (lf 1117012562409111576) (lf 2751782949) (lf 2751782949)) (node (lf 5436465227) (lf 1144037459110920244) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 7010429357724455305228) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473609) (lf 123154362794024) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 981870487385358364) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 1080980466318344268) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 8781343814799604269076) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945329673) (lf 1035933474257109003) (lf 48929945329673) (lf 48929945329673)) (node (lf 16644571321) (lf 119853479051304) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 1103500665089097736) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 8191246163922941165590) (lf 3227925) (lf 3227925))) (node (node (lf 87046200935750735069642768) (lf 1144046255204073483) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 8265123224305089069100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 7969669054559328321544) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440973) (lf 8191147092427720228900) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 7231916401692590342182) (lf 548875)) (node (lf 3422871587) (lf 6711214104) (lf 3422871587) (lf 3422871587)) (node (lf 5973270597) (lf 9371999926323713490988) (lf 5973270597) (lf 5973270597)) (node (lf 843817) (lf 7674584199774221926408) (lf 843817) (lf 843817))) (node (node (lf 1400971) (lf 119855827861528) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 1035913683047612444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 1144014369366573110) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 7231844329804901122060) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5570224147) (lf 94564711235595) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607889) (lf 1008900880973791272) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108004269683425430) (lf 9371954912317672259668) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2007277) (lf 6494001592850987663380) (lf 2007277) (lf 2007277))) (node (node (lf 1946378253) (lf 1035944469373550603) (lf 1946378253) (lf 1946378253)) (node (lf 96114251527134608588390430) (lf 1144050653250650152) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 134702523793446) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 6125057710773940551712) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3457387) (lf 8781650069469870669862) (lf 1335443)) (node (lf 55528894308389) (lf 6711312408) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352457) (lf 1116998268757737524) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545429098538) (lf 882806691161735176) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647185) (lf 774704907143184412) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 954848888547082268) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429430928) (lf 1116998268757835840) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507124990160) (lf 7969759128750899150860) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 46732801187861) (lf 116557561364532) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 136347495333928) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 9150666044325327929434) (lf 16711950553) (lf 16711950553)) (node (lf 140203706269886) (lf 8191291198819703324692) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 990878240020267148) (lf 1035951068658057312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140200551833775) (lf 8486322023603420708908) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709890896033) (lf 6493884492663606050824) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244337) (lf 891813892027105312) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 936857586492899398) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 128649974611992) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478159274122) (lf 1117009263874179124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071985919098699946) (lf 8781541966586139164680) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433735) (lf 94567328481320) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 8633941003393546321948) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 1080969471202197568) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 100060658843659) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 123151745384488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 9150666050922397696102) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 828753600967917590) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 139646433263627) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 94564711497772) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 7674512142180183867400) (lf 15772442819) (lf 15772442819)) (node (lf 3522881) (lf 7453232293481722200100) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 123154362793995) (lf 8781650087062056714310) (lf 1122313)) (node (lf 26940786647049) (lf 128649974808600) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 136347495727156) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090855) (lf 7674512144379207122956) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5436219409) (lf 128652189450280) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 1035913683048103964) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967054547) (lf 123152013983820) (lf 14967054547) (lf 14967054547)) (node (lf 16712130791) (lf 828750302298767380) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1116998270033264704) (lf 1269787) (lf 1269787)) (node (lf 12013887643) (lf 123152013983784) (lf 12013887643) (lf 12013887643)) (node (lf 15101321435) (lf 1103472078591655956) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 7231844337501482516506) (lf 3277079) (lf 3277079))) (node (node (lf 123705863954589) (lf 774704900767711256) (lf 123705863954589) (lf 123705863954589)) (node (lf 5704884293) (lf 9150566939844758159404) (lf 5704884293) (lf 5704884293)) (node (lf 135805189808295) (lf 7674539163777948139528) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 7674701308757696561188) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 882806693175001126) (lf 1106053)) (node (lf 12013838499) (lf 94561490010136) (lf 12013838499) (lf 12013838499)) (node (lf 663623) (lf 954863182198259764) (lf 663623) (lf 663623)) (node (lf 991333) (lf 7231871349203642138632) (lf 991333) (lf 991333))) (node (node (lf 80999653353768227677749252) (lf 9060515864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020251173) (lf 774704901304713244) (lf 3020251173) (lf 3020251173)) (node (lf 7583965261) (lf 1035927976699265078) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762097385646) (lf 8191075021639542636556) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161191059) (lf 1053936877918584843) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564880016) (lf 1116987273641295912) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6510288981) (lf 9150639019429028773972) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 891813891221798932) (lf 2089087) (lf 2089087))) (node (node (lf 88521223397525) (lf 1117009265149542484) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575583) (lf 954857684640104492) (lf 12953575583) (lf 12953575583)) (node (lf 53332287299617) (lf 134703731900490) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 7305649331493499338784) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3260783) (lf 7969876238833885413418) (lf 1089541)) (node (lf 94569074278532) (lf 139646432870424) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 123151745384500) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407546245347) (lf 999900281473581064) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647199) (lf 864776899690758172) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 1035913683047710748) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 9150539929242110165056) (lf 5704933395) (lf 5704933395)) (node (lf 132506990543024) (lf 7969786150348663422988) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 117108525670533) (lf 6711312395) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091763) (lf 1080963973643681832) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 1117015860944076896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 828750302432985110) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 1080987063388209163) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 864785691555921964) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714698912) (lf 7453115184498247565320) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506485) (lf 1071957877122252832) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 7305793463174249873470) (lf 11074183301)) (node (lf 127005875364007) (lf 1008922871206674456) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1035947767908483124) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302050988) (lf 5534689831825006821388) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1695919) (lf 100064618266664) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1053928081825824796) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 9371981922920320254016) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1728691) (lf 7305586274501646270484) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 1080963973643681803) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 136347495530536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 9372063010803357253738) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 882806692101259286) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 1117019160754192486) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8043735273822407524396) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 6051207670890045292552) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 8781397866791225835556) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79174032212100) (lf 85771235328024) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 1117019159478976536) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1117019159478976564) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735783) (lf 6051207673089068548108) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026940557) (lf 136347495235595) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446953) (lf 1144000075715608604) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967054487) (lf 136347495727180) (lf 14967054487) (lf 14967054487)) (node (lf 2089207) (lf 7674566191972782178324) (lf 2089207) (lf 2089207))) (node (node (lf 10671595675) (lf 123154362794060) (lf 10671595675) (lf 10671595675)) (node (lf 11946770586) (lf 126450683117608) (lf 11946770586) (lf 11946770586)) (node (lf 17114603743) (lf 1103490770423824406) (lf 17114603743) (lf 17114603743)) (node (lf 3522841) (lf 8191075029336124031002) (lf 3522841) (lf 3522841))) (node (node (lf 123708011454621) (lf 981870486713761816) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042021381) (lf 8634085127377715462188) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108012517094375590) (lf 828750301493461000) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473749) (lf 8191237164420267802660) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 972878685722574886) (lf 1597573)) (node (lf 15235080355) (lf 1008900880973791256) (lf 15235080355) (lf 15235080355)) (node (lf 581641) (lf 105558217064500) (lf 581641) (lf 581641)) (node (lf 8121098281) (lf 6494019600652427411464) (lf 8121098281) (lf 8121098281))) (node (node (lf 95118293049477) (lf 126450682494987) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288702989) (lf 7822194192156302082076) (lf 3288702989) (lf 3288702989)) (node (lf 101553901350691461298487312) (lf 9371999931821271629878) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584210993) (lf 7231862344203410636812) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013756563) (lf 1116987274916986924) (lf 12013756563) (lf 12013756563)) (node (lf 1499315) (lf 5100699688) (lf 1499315) (lf 1499315)) (node (lf 5973385241) (lf 1008926170010091610) (lf 5973385241) (lf 5973385241)) (node (lf 1720444884563509310) (lf 7674728321559367811092) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 121506572230805) (lf 1035947767908483083) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200686117047) (lf 1035922479140732972) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401054597152) (lf 1103492972534120516) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162411) (lf 828753601639006240) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 7674737344151785357360) (lf 4630585349)) (node (lf 94569074278532) (lf 981890277923356696) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416439491) (lf 136347495530548) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411962059) (lf 7453367386077380771848) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187975) (lf 981870486713761803) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 819740899189112860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 1008911876358930496) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 7453340366678639755276) (lf 811059) (lf 811059))) (node (node (lf 116558232961156) (lf 128649974415371) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015777091735) (lf 981890277923356712) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 1080990361923141732) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3514795) (lf 7969714098252183502870) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 1144037459110920203) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 864785693166534700) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 5682263782215928414216) (lf 6913040483) (lf 6913040483)) (node (lf 3162431) (lf 7674737335355692335136) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 3383707) (lf 7969885260326791331908) (lf 73735)) (node (lf 1035927981531652230) (lf 1117009263874179096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495239061920104460) (lf 123152013983796) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324327) (lf 6124985642184786214924) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731789) (lf 5100601355) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 954848889621086236) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237781) (lf 9372026958916594040896) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 7231817312605183361044) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233367) (lf 981890277923356683) (lf 48930482233367) (lf 48930482233367)) (node (lf 136352328261814) (lf 116554944118824) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 134702523547656) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 7453367393773962166294) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777241) (lf 1117021359777448042) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 8634031084182186917932) (lf 14161600707) (lf 14161600707)) (node (lf 6912794663) (lf 828744803935240200) (lf 6912794663) (lf 6912794663)) (node (lf 3195211) (lf 828759099465662500) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9664798852) (lf 9328558104) (lf 9664798852) (lf 9664798852)) (node (lf 10994736874783047434250) (lf 774704900767809564) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966989007) (lf 1117024657037197364) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735727) (lf 7231799293808627335180) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879587985) (lf 94567328546860) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 9371999917527620468764) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14967005335) (lf 1117024657037197388) (lf 14967005335) (lf 14967005335)) (node (lf 2023607) (lf 6125057704176870785044) (lf 2023607) (lf 2023607))) (node (node (lf 14698127515) (lf 126450682920971) (lf 14698127515) (lf 14698127515)) (node (lf 532509) (lf 139646433263656) (lf 532509) (lf 532509)) (node (lf 14967070927) (lf 1103472079396962336) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 8191120065332397817882) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880453079196) (lf 1116978477548142616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 116561454579844) (lf 1053936877919043628) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121016421) (lf 7969714090555602108424) (lf 8121016421) (lf 8121016421)) (node (lf 3391835) (lf 7969903257133114802212) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 6494019617145101828134) (lf 286725)) (node (lf 2617548835) (lf 116553870016536) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 9150620983040286703660) (lf 15503843527) (lf 15503843527)) (node (lf 7584145449) (lf 828752500516749320) (lf 7584145449) (lf 7584145449))) (node (node (lf 614411) (lf 9328754712) (lf 614411) (lf 614411)) (node (lf 11745452195) (lf 981870486713860124) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 1008906378532192310) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485231) (lf 7305604284502109274124) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 954857684640038923) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 94563100622888) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621060294) (lf 9150566961834990714964) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 136905708437688) (lf 7453223277486374420500) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236565) (lf 139646433067019) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 1144042956669141032) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587343) (lf 1103486373316771876) (lf 17114587343) (lf 17114587343)) (node (lf 3178785) (lf 7674728324857902694426) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3359083) (lf 7674737338654227218470) (lf 1204363)) (node (lf 55528894275619) (lf 105557411659800) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973254153) (lf 1035933474257109044) (lf 5973254153) (lf 5973254153)) (node (lf 61030076604459) (lf 7231916385199915925512) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774704907278172292) (lf 139647037456408) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577771) (lf 9371720694350722990108) (lf 130304007577771) (lf 130304007577771)) (node (lf 131955422773392) (lf 1035933474257207360) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192107185) (lf 828755799320117260) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29139004497941) (lf 9328754740) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187621) (lf 126450682724392) (lf 3557187621) (lf 3557187621)) (node (lf 8120901657) (lf 1053962166686482522) (lf 8120901657) (lf 8120901657)) (node (lf 140204243271902) (lf 8191246162823429537812) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 720662262378037388) (lf 1144034160575987723) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325175) (lf 8043600165833586163756) (lf 17114325175) (lf 17114325175)) (node (lf 123710025113761) (lf 5682227753418909384712) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 7305703374689027883040) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9463472261) (lf 3506547) (lf 972885284000301124) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 119852807847960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053955576127045770) (lf 1035944469373550644) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1071986469458690218) (lf 7674737322161552801800) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433739) (lf 1080949681804935196) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 8265006121918684200988) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 9371954901322555981888) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 7969903243938975268876) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 136347495333899) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 1144019866924613672) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 1117024657037197412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 7231862349700968775702) (lf 3260681) (lf 3260681))) (node (node (lf 10805829783) (lf 136348502524004) (lf 10805829783) (lf 10805829783)) (node (lf 106115624206496) (lf 954857684640301100) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772475619) (lf 828743704423596040) (lf 15772475619) (lf 15772475619)) (node (lf 3326271) (lf 828753601907441700) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1237127) (lf 9059893259) (lf 8781587035567761784900) (lf 1237127)) (node (lf 26940786663433) (lf 123152013983768) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 126450683117620) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 7231790286609372577804) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5435957257) (lf 9328951336) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 9150566931048665137180) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 1117009263874179148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 6051252713483388846100) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233353) (lf 1053947873035026443) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819259563) (lf 1053962166686400552) (lf 12819259563) (lf 12819259563)) (node (lf 69825498701915) (lf 1103463281961631756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 7674755344256643710998) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919787536) (lf 1144050653250650123) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 981879283478380588) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 5903651732698609958920) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 882806693040783396) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 7305703377987562766374) (lf 286739)) (node (lf 6644097059) (lf 131948911853592) (lf 6644097059) (lf 6644097059)) (node (lf 581701) (lf 9150666019036560490540) (lf 581701) (lf 581701)) (node (lf 8121098341) (lf 8191093033839028895752) (lf 8121098341) (lf 8121098341))) (node (node (lf 1663115) (lf 119852807421963) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 1053928081825529884) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 8855392018564662329398) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762366017710) (lf 7305631306099873546252) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 94567328940076) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 94564711235624) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568620961942) (lf 1080980466318475348) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2007261) (lf 828753600833699860) (lf 2007261) (lf 2007261))) (node (node (lf 18143888187405) (lf 1053958868151468043) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696719070564040734) (lf 819749693805723692) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690018385) (lf 134702523826218) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 6493992592248802672672) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3506539) (lf 828759099868315690) (lf 1597587)) (node (lf 55528894341157) (lf 126450682724376) (lf 55528894341157) (lf 55528894341157)) (node (lf 663561) (lf 1144019866924613684) (lf 663561) (lf 663561)) (node (lf 1630363545428901930) (lf 891813890416492552) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385035) (lf 85765396856843) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 981870486713958428) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1144019866924712000) (lf 1728595) (lf 1728595)) (node (lf 132507124990128) (lf 8191120057635816423436) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 83417800140907063963435012) (lf 119852807651339) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 139646432870440) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 9372026973210245202010) (lf 136904298930389) (lf 136904298930389)) (node (lf 1148553160883421374) (lf 8781587009179482718228) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 990879889489035404) (lf 1035951066443415563) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 9371810785588483047582) (lf 8633895976193365557292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709622460577) (lf 828739306377019400) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 936849888300892192) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 972886383511928902) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 131948912148504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1144030862041055284) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177963) (lf 7674755336560062316552) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695879) (lf 9060122664) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 9150449837458353291292) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1116998268758032448) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 6051207677487115059220) (lf 2023603) (lf 2023603))) (node (node (lf 12282159251) (lf 954863182198259723) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 6711509032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867210) (lf 9372026979807314968678) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 1053968763756265483) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1053936877918847020) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 7969660047360073564168) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751668233) (lf 126452897726475) (lf 8191327260602071187536) (lf 2751668233)) (node (lf 3288670245) (lf 131948912345112) (lf 3288670245) (lf 3288670245)) (node (lf 6375989323) (lf 139646433263668) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735787) (lf 7969660049559096819724) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731940489) (lf 131948911853575) (lf 9731940489) (lf 9731940489)) (node (lf 26941055115281) (lf 1053928081826021404) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564352199) (lf 1117015860944044108) (lf 14564352199) (lf 14564352199)) (node (lf 2040055) (lf 7231844334202947633172) (lf 2040055) (lf 2040055))) (node (node (lf 10404098780955983101962) (lf 1144019866924613643) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752142506) (lf 1053965465221333032) (lf 12752142506) (lf 12752142506)) (node (lf 123710025195727) (lf 1103472078725873686) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 7305631313796454940698) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454623) (lf 85765396856856) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778626117) (lf 9371927868729675431980) (lf 6778626117) (lf 6778626117)) (node (lf 1108016365720846534) (lf 6051252706886319079432) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375445) (lf 8191210142822503530532) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 891813892429758502) (lf 1138821)) (node (lf 15235063971) (lf 94563100622872) (lf 15235063971) (lf 15235063971)) (node (lf 5436399625) (lf 1008906378532012084) (lf 5436399625) (lf 5436399625)) (node (lf 8120999977) (lf 7305658325498614562824) (lf 8120999977) (lf 8120999977))) (node (node (lf 81000833945388945089052676) (lf 6711083019) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 6715389547731715719196) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1080963973644058678) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372022478413690945710) (lf 6125057699778824273932) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 1080958476085461003) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564863632) (lf 1144008871808172072) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769429) (lf 9150666041026793046100) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 7674701299961603538964) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223397517) (lf 1144030862041055243) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114341567) (lf 981879282806980652) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 134704671424600) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260711) (lf 8191093047033168429088) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3285391) (lf 7674737340853250474026) (lf 872488965)) (node (lf 11544076450) (lf 100060658843672) (lf 11544076450) (lf 11544076450)) (node (lf 58829979639883) (lf 6711509044) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407546245323) (lf 7231979435594699227144) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 647215) (lf 85767007469579) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 1053928081825628188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745107) (lf 981890278594658368) (lf 1745107) (lf 1745107)) (node (lf 974947) (lf 882806691430170636) (lf 974947) (lf 974947))) (node (node (lf 85771907383428) (lf 9328951348) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 1144014369366392872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 9150639026026098540640) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260675) (lf 7231844335302459260950) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 1117015861950873696) (lf 6375612447) (lf 6375612447)) (node (lf 4362477601) (lf 7822284272944942678060) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976446263456) (lf 7674476113383164837896) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522869) (lf 7305766425083811184672) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 7674737351848366751806) (lf 13221666949)) (node (lf 819750800901554310) (lf 116554944118808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920104516) (lf 1053962166686400564) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1957999) (lf 5682263784414951669772) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 100059182333963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1116978477548535836) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522401300) (lf 9150639008433912496192) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1108019663920054450) (lf 7674521155976508391444) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 13745439023113) (lf 1116992771199516683) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 139646433067048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 9372063014101892137072) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 891813891356016662) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 1144040757645852683) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8265096202707324796972) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 6124994647185017716744) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 828755800930730020) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79174032212100) (lf 9060024344) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994466657705893576714) (lf 1117021358502264856) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 1144040757645852724) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058063) (lf 6124994649384040972300) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715081) (lf 136348770959400) (lf 10805715081) (lf 10805715081)) (node (lf 62125695639569) (lf 8634112140179386712092) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577667271) (lf 139646433263692) (lf 16577667271) (lf 16577667271)) (node (lf 17114783927) (lf 7969714097152671875092) (lf 17114783927) (lf 17114783927))) (node (node (lf 120407194837147) (lf 123151745384459) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465551409306) (lf 128649974808616) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101321375) (lf 1103486372645683226) (lf 15101321375) (lf 15101321375)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454609) (lf 85768618082328) (lf 123708011454609) (lf 123708011454609)) (node (lf 14228693186) (lf 9150593961442522431532) (lf 14228693186) (lf 14228693186)) (node (lf 1108016365720617126) (lf 7231844327605877866504) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490133) (lf 7674737337554715590692) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 999900283486847014) (lf 1138823)) (node (lf 12013887651) (lf 94564711235608) (lf 12013887651) (lf 12013887651)) (node (lf 5973352517) (lf 954868679756480564) (lf 5973352517) (lf 5973352517)) (node (lf 925737) (lf 7305676339897124077576) (lf 925737) (lf 925737))) (node (node (lf 6346382602072256233604) (lf 128649974185995) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020201997) (lf 774704904525938716) (lf 3020201997) (lf 3020201997)) (node (lf 132506252353743) (lf 9150666024534118629430) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856716849) (lf 7969732107153134878732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 1144008871808172043) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 116553870114856) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 8634085152666482901082) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884026638398) (lf 7969876226739257507860) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 121506572230797) (lf 1053962166686400523) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117039) (lf 1053936877918650412) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025212113) (lf 1103500669115629636) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 7305658338692754096160) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 882809992917844030) (lf 1409392645)) (node (lf 11544076420) (lf 105559827677208) (lf 11544076420) (lf 11544076420)) (node (lf 129206509461699) (lf 139646433067060) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411962027) (lf 7674728314962298044424) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302673) (lf 1008892084880637963) (lf 1302673) (lf 1302673)) (node (lf 1062946280693858444) (lf 819740900799725596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794259) (lf 8486511185782886891584) (lf 1794259) (lf 1794259)) (node (lf 679987) (lf 7305793435686459179020) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 128652189450292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 1008911876090232872) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 1117019159478976612) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 6125057705276382412822) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 126450683117579) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 8486367059599694495788) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 5903624711100845686792) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 7969885240535582031904) (lf 3211583) (lf 3211583)))) (node (node (node (lf 188423) (lf 3408255) (lf 7674755369545411149892) (lf 188423)) (node (lf 8486322024707295297670) (lf 1144030862041055256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 1035951066443415604) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324303) (lf 6272559594774731063308) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 9328754728) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 8634031075386093895708) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 9372062987713613070400) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 7305604288900155785236) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346057) (lf 1008911876090232843) (lf 48929945346057) (lf 48929945346057)) (node (lf 136352328261814) (lf 1053958868151468072) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 1103489669972656136) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7674728322658879438870) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293661) (lf 1144042956669141003) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 8855392013067104190508) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 7231799291609604079624) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 7231916400593078714404) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 100064618266648) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 85765396955164) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 1144046255204073524) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485287) (lf 7453160222693544607756) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14027071633) (lf 819749693805658123) (lf 14027071633) (lf 14027071633)) (node (lf 91882494649641645491159056) (lf 9150666010240467468316) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16577716423) (lf 1144046255204073548) (lf 16577716423) (lf 16577716423)) (node (lf 2039929) (lf 6493992585651732906004) (lf 2039929) (lf 2039929))) (node (node (lf 14698143899) (lf 128649974611979) (lf 14698143899) (lf 14698143899)) (node (lf 434221) (lf 1080990361923141672) (lf 434221) (lf 434221)) (node (lf 17114587355) (lf 134702523744288) (lf 17114587355) (lf 17114587355)) (node (lf 3326235) (lf 7453277323980437848090) (lf 3326235) (lf 3326235))) (node (node (lf 8265006124671624773776) (lf 94560953106456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 116561454579844) (lf 1080958476085919788) (lf 116561454579844) (lf 116561454579844)) (node (lf 843877) (lf 8781370829800298774536) (lf 843877) (lf 843877)) (node (lf 3440987) (lf 8191264186018032074788) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 828755801064947750) (lf 155659)) (node (lf 2885984291) (lf 119852807553048) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 9371981911925203976236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991335) (lf 7231862342004387381256) (lf 991335) (lf 991335))) (node (node (lf 1155211) (lf 116557292929048) (lf 1155211) (lf 1155211)) (node (lf 15772016811) (lf 1008892084880736284) (lf 15772016811) (lf 15772016811)) (node (lf 16040714439) (lf 1080963973643862070) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452495) (lf 7453178237092054122508) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 954857684640038952) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917878626533526) (lf 1008922871475208276) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1121531563521802424) (lf 7674584206371291693076) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888236557) (lf 981901273039798283) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 1117024657037197352) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17114587295) (lf 1103490771363348516) (lf 17114587295) (lf 17114587295)) (node (lf 3211553) (lf 7674737332057157451802) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3391851) (lf 7969885243834116915238) (lf 1335435)) (node (lf 29140078370853) (lf 116553870114840) (lf 29140078370853) (lf 29140078370853)) (node (lf 565257) (lf 1053947873035026484) (lf 565257) (lf 565257)) (node (lf 58830516477995) (lf 7305703361494888349704) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253969) (lf 85771235426332) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 864776894657495068) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 1053947873035124800) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507191877809) (lf 7453250294686092181516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46731190542357) (lf 116557292929076) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557072917) (lf 128649974415400) (lf 3557072917) (lf 3557072917)) (node (lf 15101272277) (lf 1080983764853358682) (lf 15101272277) (lf 15101272277)) (node (lf 140204243271870) (lf 7674755343157132083220) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 990879889489084564) (lf 123154362826848) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114325167) (lf 8264961094718503436332) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 5903588682303826657288) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178801) (lf 855785095008075808) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 999906881764573252) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 123151745384472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212746) (lf 1053958868151468084) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1071986469458493610) (lf 7969885227341442498568) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695883) (lf 1116978477548142603) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 864776897073512476) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1035933474257403968) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 8191264172823892541452) (lf 2007219) (lf 2007219))) (node (node (lf 10256524826167014998022) (lf 136348770959412) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 116553870311464) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1144046255204073572) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 8191093041535610290198) (lf 3293449) (lf 3293449))) (node (node (lf 12819112095) (lf 136347495727115) (lf 12819112095) (lf 12819112095)) (node (lf 106115221553312) (lf 981879282807177260) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007363) (lf 7231790284410349322248) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7010510435711887654948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 100064618266635) (lf 8191327254005001420868) (lf 1368199)) (node (lf 3288670247) (lf 1117015860944044056) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 128649974808628) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 7305577262904345001996) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288604689) (lf 126450682626059) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1008892085149630492) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 1144030862041055308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 6125039689778361270292) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421454868) (lf 1080969471201902603) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819259547) (lf 1080983764853276712) (lf 12819259547) (lf 12819259547)) (node (lf 12913153249393756454942) (lf 1103466580496564236) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211543) (lf 8191291199919214952470) (lf 3211543) (lf 3211543))) (node (node (lf 87046201075363972785569808) (lf 1144050654123114616) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5167947843) (lf 8486484153190006341676) (lf 5167947843) (lf 5167947843)) (node (lf 135805726941351) (lf 7231817306008113594376) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 972878685588357156) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548899) (lf 3440993) (lf 7674638259462424887334) (lf 548899)) (node (lf 11208532131) (lf 136347495235608) (lf 11208532131) (lf 11208532131)) (node (lf 4765294601) (lf 9372026947921477763116) (lf 4765294601) (lf 4765294601)) (node (lf 925797) (lf 6494001586253917896712) (lf 925797) (lf 925797))) (node (node (lf 1155085) (lf 123154362794008) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 1080949679992406044) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965263) (lf 8265123229802647207990) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 7453205258689818394636) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 1035922479140667403) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564880044) (lf 1053936877918584872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108007568218308758) (lf 1117009263874310228) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1941725) (lf 7674593213570546450452) (lf 1941725) (lf 1941725))) (node (node (lf 1946329101) (lf 1117009264881107028) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 864785690750517292) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018337) (lf 1103489672657010736) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 7010501426313609642016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3539307) (lf 7305703380186586021930) (lf 1597603)) (node (lf 55528894275589) (lf 131948911951896) (lf 55528894275589) (lf 55528894275589)) (node (lf 729097) (lf 116553870311476) (lf 729097) (lf 729097)) (node (lf 1630361895557480490) (lf 936849886690279432) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385031) (lf 85771235524636) (lf 385031) (lf 385031)) (node (lf 130304007577765) (lf 1008892084880834588) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 954868680830386240) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919390896) (lf 828759097855049740) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 83418980732527781374738436) (lf 119856096297012) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 100062269456424) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007636) (lf 9372063002007264231514) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162371) (lf 8191327227616722354196) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 1053965465221333003) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 9150404810258172526636) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 7231754255613330292744) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391797) (lf 972878685319921696) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 936859785516154954) (lf 11074117765)) (node (lf 127005338427555) (lf 136347495530520) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921869) (lf 1008926169741606964) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 7969930263337716285448) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433759) (lf 3489988619) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 85768618475548) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 1144019866924908608) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859795) (lf 6493929535256949604372) (lf 1859795) (lf 1859795))) (node (node (lf 12282224791) (lf 1008906378532012043) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 128649974612008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867162) (lf 9372063008604333998182) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 6494019608349008805910) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 1080990361923141643) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1116987273641558060) (lf 5033746499) (lf 5033746499)) (node (lf 1053968771877191842) (lf 8191020976244990836744) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3211591) (lf 7969741127546529169444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79790579942186610048679940) (lf 85770966892568) (lf 8781650092559614853200) (lf 79790579942186610048679940)) (node (lf 2751766537) (lf 136347495727128) (lf 2751766537) (lf 2751766537)) (node (lf 7449731147) (lf 1053968763756265524) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090831) (lf 8191020978444014092300) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715085) (lf 131948911853579) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 1080949679992897564) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564352151) (lf 126450683117644) (lf 14564352151) (lf 14564352151)) (node (lf 16712130743) (lf 7305631310497920057364) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590831888008332066826) (lf 116553870311435) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752142490) (lf 1080987063388209192) (lf 12752142490) (lf 12752142490)) (node (lf 140202833862875) (lf 134702523662358) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 7453205266386399789082) (lf 3326231) (lf 3326231))) (node (node (lf 106113677893777) (lf 864776894657298456) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778691653) (lf 1008900881242652716) (lf 6778691653) (lf 6778691653)) (node (lf 1108016365720846502) (lf 6125039683181291503624) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391829) (lf 8781505953182282924068) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 909828290939273254) (lf 1204357)) (node (lf 11476983971) (lf 954857684640038936) (lf 11476983971) (lf 11476983971)) (node (lf 729159) (lf 100062269456436) (lf 729159) (lf 729159)) (node (lf 827433) (lf 7674593206973476683784) (lf 827433) (lf 827433))) (node (node (lf 81000834017446539126980612) (lf 9328951320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 7084324429206577840156) (lf 3020251149) (lf 3020251149)) (node (lf 7584096337) (lf 1116992771199893558) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 828752500785184780) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 100059182432296) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 9372026969911710318676) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563640414) (lf 7305793440084505690132) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506840682651) (lf 1008926169741606923) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691372719) (lf 1008900880973856812) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315872) (lf 1103489673596534846) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309863) (lf 8781388857392947822624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 7305766433879904206896) (lf 1409359877)) (node (lf 94569074278532) (lf 1116992771199516696) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 126450682921012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245291) (lf 7305766411889671651336) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 81605370723245044590002182) (lf 954848888546885643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 1080949679992504348) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698586323) (lf 8634058116775067467840) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 909828289194442764) (lf 974931) (lf 974931))) (node (node (lf 954848892909928580) (lf 126450682724363) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 105558217064488) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 9150666047623862812768) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3318163) (lf 7305631311597431685142) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 1117015860944044043) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8043645201829859950636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013430876934635680) (lf 7969624018563054534664) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3359031) (lf 7305793446681575456800) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 7969885257028256448574) (lf 13221798021)) (node (lf 1035923583015338118) (lf 1053958868151468056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12248998395249496195084) (lf 1117012562409111604) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574827) (lf 5903624713299868942348) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 105562444922920) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1144000075715411996) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 9371999937318829768768) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040053) (lf 7969669061156398088212) (lf 2040053) (lf 2040053))) (node (node (lf 48929945346069) (lf 105558217064459) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184567) (lf 981901273039798312) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 1103463281693196296) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 999900282413105174) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 1080992560946429963) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 954857685714108460) (lf 15235326147) (lf 15235326147)) (node (lf 7449927751) (lf 6272568599774962565128) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 7231889378995314442276) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9195012228) (lf 9328459800) (lf 9195012228) (lf 9195012228)) (node (lf 90068884478223274941366282) (lf 1117024657037197336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1117021358502264884) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058031) (lf 6272568601973985820684) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 139647305891880) (lf 11879456905) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 9150620974244193681436) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564253847) (lf 1117019159478976588) (lf 14564253847) (lf 14564253847)) (node (lf 2023655) (lf 8191075026037589147668) (lf 2023655) (lf 2023655))) (node (node (lf 10537361555) (lf 6711509003) (lf 10537361555) (lf 10537361555)) (node (lf 532533) (lf 131948912345128) (lf 532533) (lf 532533)) (node (lf 140202833862863) (lf 1103489671180615706) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244315) (lf 7453250302382673575962) (lf 3244315) (lf 3244315))) (node (node (lf 864779649745649808) (lf 1053928081825431576) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 116561454579844) (lf 9371954890327439704108) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870067985174806694) (lf 7305631303900850290696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 7969885242734605287460) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1071957877524906022) (lf 1204359)) (node (lf 15235113123) (lf 1035922479140667416) (lf 15235113123) (lf 15235113123)) (node (lf 663621) (lf 981890277923356724) (lf 663621) (lf 663621)) (node (lf 991273) (lf 7674611221371986198536) (lf 991273) (lf 991273))) (node (node (lf 702640716170477700) (lf 136348502523928) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068262641749675245580) (lf 8486276978811053899804) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 132506252353681) (lf 9372062982216054931510) (lf 132506252353681) (lf 132506252353681)) (node (lf 7583965233) (lf 8781388846397831544844) (lf 7583965233) (lf 7583965233))) (node (node (lf 7748434236364146507923) (lf 105557411659787) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 119852807651368) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 8855446081551400173658) (lf 8120967257) (lf 8120967257)) (node (lf 140204310388927) (lf 8191237155624174780436) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521223348365) (lf 1080983764853276683) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117023) (lf 1116987273641361452) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025212065) (lf 1103503967650562116) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244331) (lf 7969741125347505913888) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 891820490707484740) (lf 2483134469)) (node (lf 1368103) (lf 1035933474257109016) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 981901273039798324) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411765419) (lf 7969876220142187741192) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 85771235917852) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 8855256896282189807644) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 8634085138372831739968) (lf 1728707) (lf 1728707)) (node (lf 1666396739890462770) (lf 7969876222341210996748) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 116558702747780) (lf 131948911951883) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802102669479) (lf 105559827677224) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350171) (lf 1144040757645852772) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 6272631657866327261206) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 126453166162020) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 8633941012189639344172) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778806339) (lf 6051198663690790535176) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 7969930276531855818784) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3441023) (lf 7969903274725300846660) (lf 319495)) (node (lf 26940786663461) (lf 1008926169741606936) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920055308) (lf 1053965465221333044) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438324271) (lf 6493920523659648335884) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5435957261) (lf 116557292929064) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 8855392004271011168284) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 981901273039798348) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 7453178241490100633620) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 105559827677195) (lf 18143619751945) (lf 18143619751945)) (node (lf 16644513974) (lf 1080980466318344232) (lf 16644513974) (lf 16644513974)) (node (lf 15101304989) (lf 1103490769484300296) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 7674737329858134196246) (lf 3178773) (lf 3178773))) (node (node (lf 35736342700049) (lf 1117024657037197323) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 9150539918246993887276) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 7305586267904576503816) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375437) (lf 7674638258362913259556) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106507) (lf 105557411430411) (lf 106507) (lf 106507)) (node (lf 11611234467) (lf 864776894657396764) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 1144050653250650164) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994831) (lf 7674521151578461880332) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027202705) (lf 864785690750451723) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 94561490010152) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966907031) (lf 1144050653250650188) (lf 14966907031) (lf 14966907031)) (node (lf 206716307161176) (lf 828752501322055700) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698111123) (lf 131948912148491) (lf 14698111123) (lf 14698111123)) (node (lf 434205) (lf 1117019159478976552) (lf 434205) (lf 434205)) (node (lf 14967070879) (lf 1103489671583268896) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 882806692369694746) (lf 3440925) (lf 3440925))) (node (node (lf 1008911880453079184) (lf 3489988632) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14228693124) (lf 1116987273641754668) (lf 14228693124) (lf 14228693124)) (node (lf 6913040425) (lf 6125057697579801018376) (lf 6913040425) (lf 6913040425)) (node (lf 3473755) (lf 8781559996377811468324) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p31427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x272051c087014513a636c84e889cb1b6427244e18db21382273c6d909cd1c1636b87048e0f1b5c3835075811241d20c0c0890301475637587028403012c100507180ce41c28e9c2e722a147460e2911980ca44628e7c081020e06140b651cd8b9600c28a0c0e32281472e32686b2a39303bc04fc087013d471e03281c502a13bc67788187030a39a2778ce8f03123bc28e2c2c501ce0ecc17b51c3803e00b420351c18b5a12a22d1c1c90b4607e28dfc589237b12f42a951bb8c9e0ae28dcc66d0e5546de07e84a4a25f44bc3e1c8070f851f763e387dca36b02240e791a2a367071406a51b1805e0ff28d7c2e10d291d660248072816f1d6405b50f9808a018c87c51ad809208028d5c3bf06b146a6024909a80f302f40648078a34f03fc8d2c47901a9468e07f91a188f60352038c021003201c28cfc0f7233b018c03c407b809601ea8cdc083228945ee1e7917aa247448c05b51078592441a8ccc0ff232d1f3e3e787db90aa1f6a8cbc08b05aa0352223c08d088d465618480d4a32703ec0fc5125816e44940a351918a4e0fda8c7c0f12319112e046844aa31b019c16b80d4a31306e40409188a3170cb43cb51898212461e1969144a30b03041894097806a025a8c1c7430f3d1d763ae80b6a3031c541c6517f89ba14ba8bec05b02b2051a8bdc62508711d4e3a980b6847b08f4123484190ae210435f517980a604d28bbc05b04c200e403751758e861eaa8b9c15901c209941618796a22f0ecc17e479780b644bc4038797048a00340029116a25f016c3a3876d225d448e891824aa2e31c541c547c1906a1f028b7c28d061945b63b487768f43201c3d0516b84220ae23ebc7c70fad45a60cf90b0a2cf013c1539165842208ca3aac755016d458e16d86aaa2c3043403281d102a143f603390fca27b12bc2674275810609d284cc7690f112b7603180472131295e3d088070ea11fae04380f1055a44f239cc7390fd527de4fb812502522b724fbca57025627da8afc2d704a91cee257851d0e7543f616b90fca2bb14ac1af515b90ba1fee42b87faa2b31da43cf51578b2e12ac37f484d909e21323adc75b016d1fbe42b87eea2ab07cc1e2510181de440242cc85b10b243c28a9c015216d454623e80d4a29f12242c4513581da44d2884c06503a244223cdc8530f3545365d083771785452e02490b6a293018c07c80788f27211c3c951478f121d0e4238742a283017c132914080ef018c0238076a28b017405b9125029544ae07e85ad03fd1e763ce912b05f1450e0238200a28300dc037474b90aa1d2a89fd10505f1444635f9111103144f6027809ca267020c02f8209226609dc3c8913b90aa1e72891d1230f2544e60f983c6a26f017c89940dd81ba0a6417c5135810e011404e4739816e1ce43ae47578eae02da3e8c8470fa144ce1048246a2630f3c200512f80de000c0a2512d8092425a895c8550f5144a6046912788ee03523d6c7ad016d1da64238768a24b1da4891c8470ead1eb63ac90a902891cde39b87aca203021c0cf91008ecb214c3b2511380ba00e40708159220701bc05b91030e7d1de641a87788f1f444c3c75121836e051288fc8530f1d1dd642a8774a23b1e140f1511b817a0c3288cc10d02a11dae3b588350f29445e0a2806f222b1d94889c8530e7d1d8642a8760a223216c41f510f8e6e1e5a886c62922172174413c857104d442619d8150847b1e5c05b87370eb508d611a80190479441e1048244a20b02dc3d3910390a61d4a880c04d013943fe03382e321fb083c12a50fb809601ca87cc0ed00e943de3398726a1eb1b642948706a1e7086410d86d48e7713443fa86ff0e76214239ec73d10b143c636e871a8f5f215c3d7473d8e7a212437f50ef8dde1b5c1ab87068e071b5c38150ed8dba1bfa875d0a5006143a63f884d0a1cf1b9438d47b790b61eda872c59521c71fbc42b880ca1c32eec86fc377173143761bf8a9ca1b712bc268484390861afa3f8c84f0fe143663748726846f014c11b50d78fda1fe642d87f8a1ab03ec18650d383e616da868c6bf0ffa213c42150cf86de0dc4190828aa19b431c36a50cb878a4326185830301a9431e015802d0b9d431610f82e10515430e16e828aa1831654255c84d109e203a250c4a1018212aa85fc21304220dca85ec36f06e6022c10882df051542ee1ca836ea17313fc27c811ea16b157485a50b780c601da85ac1fb03f2071c1e0450d87b21432859c08d08fe0f6422550b1821a04d2857d0af1c9e104c72350af8852105c72247bb826a00ac11c43898f1e214c3d342fb858a0bec1c487a710a61eea856c0c101a207e2855c7d3215320d43b550a7818e033401850a58426085436a50a38dda1c0a850c6ab0d660b6c84fc48901a9427636486cf0a11080607a909683f7080405e81fa8e131b5c384509b80c6426607b8074a12f018c03a509585b61a4a286c08d08fe110a283c50d0d96141a849c5ab0e21424628485070dee423a842c08d07a64212847c479211b01a41e88406a11707242d2908988f61622843c06308f2101a039c06301f201ca842c4770885420e37085230dfd4206219862c9037215c40d507f886614ea83ec5e920e141ee38c9079909241de42d8858a0eb04740c050738d9e1b2c2f985ed05ca095225dc6e10dfd12e625c84bb006141c610b82dd04b9) (ReplayFast.packedGroup 6 0x4abc436807d0a9e05d496087250d824ac2960c67b0cf2035495d849f0b654afe33d80d4a57b1b6495852bb83e207ac06a52b18c6a4a0c4d68573255e1c4495886511336243c2a7838102f6230295cc84d097518d64e79283135a4abc042807f01064ac44cd856f12f618d42a8854d0d961ca439286552572273431692b3905a1f9c95952b9839a0b9c94189ad10da01f4042807f01061a0c06a92a70c6e3a9c079926b0b6518d694189ad0ade4ae437987250c6a4a9a95cd1db09061a3c17392b78de61ca295ac08500fe4ace249845aa5634a0c4d692af0102021493985390a76262c2b184ad0de6149c28285af211e1382957c081010a155c2ae92aaa55b020404285610ab64aae4cd927313154aa618383c4a53f0a0c3225283a50620b43f3928f810a01fc951897aa5074a0c4e686f3010a020c3168655251e1c9a941d29f25064a9e94787110d8e24dc1be890f254b0a0c1b6528f926e0ddc947529f8102021403f929f118215842ad898b133625ec93987ff0fca4a8e248845aa53f4a7c1bd8962a53f1bcc1ca87270cda273c94f92a1a536230294fc081010a15842ad898b133625ec9399291253b1f943ff529b86fe24da94cc3070d5d4a0e9419297939e4a563289286a5074a0c9465293a51226f2948c08500fe4a02946d28d13794a3e1ca8962a51b4a24945c9cd0c9e4a1a944c085010649d2941c08500fe20b43f39282a50f243c942c37d126d239e11488e6a50725ec940c49508b549fe0eb83c48e431c841b7527ba4f61ff293ec12b126d49ee42686fea4f311ec24f80d4a4ef0214041864d137a273493ac5bd0c5d49ce257853a8f030204042807f0322116c3f28780a4e31bcc396526f80be1f543e8910f0eae0024123526d810a11bc3a9526b810e03bc06a526980a2027a933c053047107f607e81fca157072407e91a0908b017442290ab029549960c68092a4c70b141d98386a4c31714321525f858a0ecc92ec75b0f860e1a92dc55f03594966022809ea4af0b6c353847d0d1d49562a39074a3cf030405f91e70b8a1a42929c53f0b3a1624928c6f30e4d4826049920903c5493e07b807aa49b13bc2a6524b83960542924c1bd065a0512923c4bd0aae15ac2a65173859208248b9479d851e081c3ce485b85920824196885aa39b17348e652458bbe179436a52438b9e1b52920c6d90e2148fe04381aaa47b1584388523ba1f2069291cc3dd07b61b5291bc1a3013d48d625a84e0a46720743fe8534a2b3456413d485b90b609ea918c6790e4948be25785348f1f08148bb878f048948b62d281fea4571bcc2b98728a453074c0a85227802e425a88ec7652239489632692238cda191a8d9c065236548863548710a43f034c25141fd8b4a07f290ec3ad24370c6c1b952198ca20aea90bc39301a9485616c81d52345427e0ea909ea4271a4c34892118b8a1922907c66f01a9483602b83f6a3a7074403291d2a417175420352098e961e1a8fdc48923f5481e16185d90d36198a84fc2e7213d48163b1874ca4071d8409752018ed6092a8ffc64d0c9147f68a381e2a3f71c8c8f351f98ed2051a8fbc453012947d60178238a3e7429411c51f188f2128a8f7c02f07f147b636b8710a133163c0f19099028d47ae0a387650ebd47a63a9911ca3cf0b9c34951e5899a04ba8f1c02104654786243908c90b7216c3cf51df86560d628eec3bb06b1476e3798724a3b30b9c8e4c48701a91e76160879d04ed469e39182e7075946261e883f8a2fb03cc050517b87a20fea8b9c09314ae09da899c0fd03f144c60d1871087ab0f5c1ea86d4a24301bc88a9120a2471bcc2b98724a22f011c84b51139026165285ac13b0ac206a2851c0fd0945216e3c9910686a701340cf91c886970d2c3668352847b017c11e485780be448a42ac1b12225214e1629116909f02148bd4847859e4622422c46d2261210e36b90a2907f158485a47bb80a61eea03ac06900e920ee03491a6907306c48be4837836245ca04bc07f012d20d6164913280df016c037416d810205b2122c05f048909e6041827884ef020c13b416f810205ba0b8c08102e1024e03f809288030184200424980be0922126c05f0499091e02f82468497017c125414b80ba052a0a3c05d028d052602e8148828b01740a24437810a10da04ac07f012920c624a845484f7020c13d4439810a10e240ec84f10851ee642787b88ee3213c3b84815909e20723f0c8570fc11cce42387328ec7211c3b1475390a61d4a397c8530e5d1f6642988308f9b214c3ec47cb8f9a1f2a3dac7cd0f691e963e687a48f071f343c147738f9a1dca409c8151025200640a88008feb20543fa47e7902a1f9a415c83b10551f9641d87e4903f20ec40f473590b61cd2412c85b10491f1e3e3883890131f1c4044807900e20da402c83510091e2e41a878a8e632154398478d90aa1e3235fc8450d7d1cd641f86be80231cd400847338e660042398c73100211cbe3978010a3af06e41658386a20f017c88351218212017489051cf835e473a8afc06722bd43d637690f4a18b022c86250c38116430a221c08d0885029604380a48143021c050507d80ce41f212ac06704a91116046844488930234224425d80ce097212cc06704b1095e033825684b7019c12d428b81160a2a271c6d909c5101e034840682a301940a8409d810e)) (q (ReplayFast.packedGroup 6 0x1ed43fb50b5810e009400a8089216a0692992c4b70aa54c8e38781a8a64300d4037531f84720aea98ec65105714c6e00a80270471488e046808b24454c662b985b0a62f159429b5315903a217a350c2e90d414c4e16e821704ad4c4616b9306a61f2d6c1f68b46843b087410f86d4a61b1b5410f8372a6171fec4068596a613020c160875aa60f083c12b47cf88d60f3c20087cf08711cbe02f82050e5d4c1607d83bf06194c0e23783cf0bba1002980c10922494bfe042846d0ea54bf616781c10ead4be602692f8a5f716342b452f981e20a8c05052f78dc61c6297ac0fb25e7071c06a52f181f64bbe0e480d490b3216442452ed895e14da96ec06525b94bae25e928ca5d316f42e952e7a52a03540448372a5cb113c2268e64a5bf0d8437681c725bd4b8e736815d1ca54b86221864aa5bf07fc295870786b21c1a96ec0690a0d4b6e2438724a5b303f40778e6aa56b13c41ee87250bbe101a958c3bb23bd4abe14782749e7b081c79e52ad806a113c04a52ab8a6610da950c05302754a6e2f4825ca3cb06dc084816c8087010c8f2529581160b7c06a528f85c60952945c10502123952253c0a10ca2129a892c05d2249460e8c18274a50f0a44942c20904e949f602b8030a4ef171c37c86d4a36f030405f87230d21417e06980c100e2095a76cc69d05f9137e23f84de9da73b5c76c84f11da527561c1827306d9274640088630ffe20ac32b86290d6b1ad438b431586ce4872187c315017e0c3a4e7c38f139b0c6c1b6499b9316266c595861118d5266e30d860d1645262e63d8b290c2a31a24bdc3c7242a16da49bc81310c5226e3f8885e88b31574270413f897a153a09cc13f002e04e20bac17525410ffe32b871882eb0ffc0ba899b08b2274444d85291315226e28892c1113604a449b417588b227442ad86d702ea1c42487c2df075905d648789cf02ea27540428083250e193c4e6897b259e26f641687e7256926b625b84e0921f156c22c89d10dae4a5438848e78c9a1c42460c0f3094d137e1ec840687ff05d44ea8081010a01fc26f89ad07fe23044c5855912f64a3c4cd43ff87fe11644e888e713161384365870291cf137c4d69285121e0ffc22c89d10dae144c388865112f612844de89cf07da124c83044dfa50e26f4958845913a21b5c042807f0e221944327897b139e27341f6849324ed0ffe1ff897b11ce137c1f2845913a21b5c042807f08ba1f7c41289bd25122734942890f2067193c3884ebf80aa0fe2473c97b07fe01541f28121010a01fc4c583f707a6117404080850fc61f7c3f887f909aa49cc289899b248e26b21ffd29b11ce0fd61fa801b07fd239e94d898b11ce0fbc4de48e7a536262c8db89ad11ce144c460845913a21b5c03f80831d7e40cc155871091cf4a6c4c591b7135a144c460845913a21b5c0428083137a0fbc473905f20661c44042807f0c7225ec4e6849124ef115c965928891cf4a6c473805707fd239e4de929b131646dc4d6890f0a26239c03f8e9d00a20ffa8dbd29b1316230422c89d10dae1c4494d898b11820214040927d24e6266c03f897b07d611743ef882524ee15ac92385af0b6211dc8db527da536262c46087ff105605d44ea808501064aac4e792cf251649f2955c45913a21b5c93b8710a4fb11648f689d091834aac4d692af0aae157c3fe897b133623043f883eb095e49f426952ab810a01fc28992ab255a23044bd849107d6115c3f187f124fa1352955c08500fe1ffc3f2897b09220fac22b529b82ea2754040808500fe15b44cd89630aba25ec4d6928f89224b0c3ff87e508b5359e3f2845c90db15942cb456d8ab212dc271445988b2212c6b34459904e116493b87fb0102021443689ad255e1c4436286d90ada4aaa436c7e1251d11663fd87e108b24abc94789ac88b326f44e787e110da021403f897b08b2262c1f8845c88b31fec3f0808500fe4a6c27383e50926116296bc4b709cd4b560bd81aa9acf05d44ea86dd1ace26b428f86fea5a31f8440652cd8df6143a94bc6fb069d43b696592ce89cb12d42724d6782ea275436e8d670dfd35d6415862e9acf21b42888519131615744b1c4b509c521b6950896310da266c87689ad0242157c38886d913161464960486d90da258e968929690db12f487689ad0aae1c442b6c55710da01f4040807f126e0ddc1bf837d12c6230448792cd02f635d42a78d6707260e442b6809901a94b4e1418372a5a318344de52cf8cae18b2966c3830aae05ec1b792c78d8e1c42962c1f3078543b6962808500fe43b442587e108b625ea876c17513aa4b1c4c5851521d94b2e41287dea58f12d496352c9901a1652963d2a1258a05d44ea86dd0ac2226c29186ff10a2204c2ca85630aca4a344cd52c5892225ea961c5650a714a6e0408085095a12dc94d52c18102021493992bd895e43a687487fca54f212c37f52938ab64a360bd854ea50707842cd417582ea1ffc4159283251a4a9c94989cca51b05d43ff882b25194a0e94189ad2563157c95051958602465231ac6c10e2105d6040808502ea12b431a929b8a76266a31ac635250626b42b981750d961c943368679255e21b403e808500fe020c261929b088a154294dc6cb0e4a19e433d87290a96073406a849f06d216cc9358ea682eb020404292bd131649cc4cd929b118218d494189ad0ae6) (ReplayFast.packedGroup 6 0x17d6031858b09ae17d481393911b95409e2c585f509ae01a4031902727223912449c6131125413636786c90a15409e2fa939100d2018c857806309ae21f48bf8fbd881a38f27c1c2cf23153db637b93928beb17d426b80cd017601a420d842f084e3db425190689edb21f4034917f272241622fac41b09ae033405d80691ed917c62fa86c90be13db62518f209ec34e2c7834f55819202ec0ff4f5388364132789cf5302b23ea226bc87d00d2018c20984d71c5a10ac7fb904d1eaa45fc7894f558826018c03484d71c5a01947aa8155204d3b4e0c692049d0b3a147b681891d193a160c681851d0922063b2814489af2204210842b0826123424c887d00d2019481384d71da63ef48bf8f5902b23eda769c0c9017601a403380650046004c0fc81ff03260eec1fc8f592042414c4238f8289af409c44084210856104c43e806900ca3b4c9e193c502aa3d847ac852f09ae4f029e2c4131102409c032842b1da64f0c43e80691e4a3c8c27593c10a5d3b4e0af81591da54f0e03480651e6e055477753c1819202ec011801303f215841fc84e6a77f1b7438b488190fa220428f8521113d2206034841300c6019c70a80651bbe123424c80c9017622046fb81f903fe0eec71b81bd065a0b3c4238de9032a064c6d88dc900fe04148a2488190fa01a420980631c8e01946ef8491083e38e48bf8dc902a622029d3c6f1274d4eee3889301819a008c9dd4de5836e4c026ddc6f32725369e2ac8710938b245c4a1822d138936966d28dbd1b46061c6dd4da59b4a369c0c48de49b4b06340c28da4a77b008c00983f8a40b0254902812ea777193422253b980d2018c2098dc8a76f438c26a48998dd21c1243ec87d111e409c44c5057860e0f1a813c49111013c5e0349027082a108478b502780d2018c6e484091b8d3fde20a8421207d3cce011801307f5233637783570e0921f643e8899082601a40338063002600842168e15119a237e13182391c1123360318069003e004c46685290276237c0948dc891a704a426a487d80c63ccc44c80690e121bb47fb93b721de01a40338065082a4ee47b09027077621f482b806d065a234a7fbc0c9017601a40338013004207fc9dd84151f7a409c43a82611fed4eee0348063276f008c0098e4708124edc71f53b980d2019c20a8fbd10fa409a7dec06900ca10547b081591f79090e8bb873f04861d4a7fbc2391fed3cce3768f32a76f4e4c1fd4f339e664e4e0348065096a142a799cf33111e144c4434f338a3614844c44899a726210a43ed1d510ea226443e4ddb82a6376a768cf3302b2057c7684f339dd6055479953b5849a1dac0a54de19bc2054c6e553b3803e004c09d506b89b61c42815c1591f6140a683590290bae40aa835c5db0bb241aa9d8c6ed0e09444e889871aa75f1c5c889d11310c54eb62ad817b034d4eae0ac815f1da94e9e03480670ce617d29c9d39327224e9c29488cd10ea01a400f801311be04ec09493a988363c829d3c06900c6008c0098e45081a38f429483faa727004c010939104724e4a44cc24111314e960348067083609a481253a39bde099c6f853a184d209c47cc539f872a0f129cec55b0e214e6e6e182691e154e660338065074a4e5e18d8354a727019c0319393272b3f341348e0aa727019c031826304de385a717ce2f081e410a9c8c0cd0176128a9c7c26504c23f6a9c6c84125914e2e009802104714e262a18442a70f18fc32085eca4c706cc9315385858608f2110c6cf0da608829c1c31b06dd4e06102937f85a2091a9bec04b216d4dee8538406a6f3121c203464b8b8a192a9bbc0d1018207fa9bac67f0b8a17b29b9c0c1017e1c8c34a53718dea1c9a9b7d0f304a94d1e2998170a30307041699180821306dc084814aa66301740df875a8f470eec1b642f5897e0f8436a42f185920932176c1bd029509de0428625041209dc11e8247106a1e6417887c70cc509de17682770f4644ec3e3875505ea198a176c2ef05da4c669988662a457120c31d83e108890d0e2b991232456149c99a9319268e16bc8e88343096a1b6428284e1211e177c36a536d90561ffa9b5d36b26da27d40948adaa6db04940958a54a6d728ac558812718854da63748702a6cf19cc9b2c6f10e494d8e25a86fb0da94d861f784d50fe61fdc40f87b50ba61aec194535f8abe16ca9aec4bd0a9a137c287535b838e4a524e8c56513a21ae435b93598c52442c38b49d18aca27449a944cb8d72132c2e953578e1e06a40d3804d01414d563f38820a6a7159429a5211811a022c90853519c22404c2079014a69f274c30288f4a1ef1bc487b4ea585323a929a6c55b035139fe04680890ab6154273dd34d1cfe113473d534d889e11447ae534b8dd61c129a4c02704a94d1e25a85730de61422911c64d24454d1635f87f5099d4d0e0438025002a02249a0c13b03554cfe3fa86bea67b1924325864d0d254cb62ab932ca677021c00a808b004e4c7a98dc08701164c6c15a5339810e022c183931ca66f1c3c15c532b810e022499553358aba149c4b1533388de199c998c8070eb54cbe2ab81f8a00b09ac802532d811a02242b78550a657157c0f981a8a64b10cc314492b886614d245cc51721b5222604680890ab24c92439c873117221ec09588889173049c092892a90e721cc457812911714ca6219862ea64f))) (q (q (ReplayFast.packedGroup 6 0x450439f87410ec21d2c071803700b204bc2638f331f6e0fac1f480950b463a347d191671f2621a4397402189ae123c010848d026e01940348f5f020a057c07080370046004c21393a520b201bc1fb8741098e480a247c021091a04dc0af80e1017601a403380650026060c0c6818509ae40947af8ec11f0e06c404e828d091e1fac1518ff5206a45dc10282c92305123e03280691ebe019c812903b091e4504132918b0e7e41543cd8369250a40d226bc42d0919123e03482c3059e0b2481b8369205d008601081b100ca01a40da8f631ae6123409b815f02424e442ce84d7276606b44374021819a02ec251848d026e1aa43c488470e86057c034806700ca00847a6810523f10086247815f01c2033405d9177004221bc2af8e1a804301a400980210472361a423c48d026e057c090925b09ae21ba3afc01323c51aa62c5848d026e057c07081e309af01a409b848d091e06349de84271d79123e0c180bb0026027a246c06900c604dc0328d5f1c5a377c082875f1c8e12346fb81530362051c3b48789091e135c72285a7108e036c35448478b4e162c031806900ca377c0d881531abe078c0c686a889af162c031806900ca377c0d8810502a6051c3b487890176004c07481e30306063404f8db0891f018c03480651bbe04dc716848d1bee06c40828153028e1da43c493911c8a03a426b81e3030606342478db089af164426b448f81d2018c03480651bbe06c40828153028e1db439b90a900ce385405d80590026027414688671c3a211c1518497091e389c43582c3016d219e031806900ca377c0d8810502a6051c3b3913b00ce38541649284908f02ec009809d051a019c03480631c2a211c1518e091c4e097c16180e705f114f60c6853c908f02ec00982a70139168e04182090e6114f606d8094891b01a4031875f1c8e01946ef8105019a02ec433848d09463912246cf55075e018c03480651bbe0eec71b81bd00ce38541df8e2705860cb40a5876d0f860e2c38985a301d612348a2884700fe37a40ca8db0891b018c0348d5f019a0324233848d08c6123c7248e431362162429e93ba90cf01a4031875f1c8e16b40328ddf1c9604142d181f306c5168e033806900c638540328ddf019202ec2d181f703f239241df83bb0b5a06fc7138e371c8a0b0c075832d08ce45146e788668ec71bec1aa475f80c601a401180130ebe131c26683f71c711d7e031806900ca377c0ab812113121d7c6d880bb0026027c031806900ca377c0ab85110242221c2b089628ebf018c03480651bbe04143af8de9036e47ac78b475f807a018c03480651bbe04140338e150196032400f8181030604bc3af87630eca1d3492481471c6e029c0d88369012637dc70e828d05224c1471349898a2201a4032856d0a0e15ac43e89890a3e263a78bc03d031204ba769c7630eed392e2968f3304ed21d601e80db1da504de09b9391277a21d413b4d5780d2018c6fa8df9081237da13bc06900c608367de82771c7104de43a93bd232201a40318137041a38e46fb85ad04ef107c722420d80c610346fa85ad1f7904de9e48875277a4644106806900c6355c09b8f1704ee38e2354d3b31b6109de0318069083e39140da8711019601a4031805900423cbc354864d0ca21a8c9808e270516392c72182c31c3a11d42ec82769e2f46442938f16a767033405d8e1b9c36129278bd3bd10ea018c9d9840d1b8d04de00f80130b4e15742af81371e2d3ef62098fbc9e2f018c78b8dca9aaf018c00f80130db204ec6ab4ddd80ca018c2068ddca79321d49de806900ce018c70a840d1c2521d62138874a78f0cb441b51fd82b247f403753c58dee143a810c5ad272121d620d93bd00d221d47acc42d20b121d69c88069277a106c8c88067204201947ac85ad1f6e056413488748e73159c404876e89371ce424d53c18eba4ee64048566a73308141225397832a027a9c5c6d3240b1b342875191841a45fe2b192dca26f038c13282c3215f1d4c892873f000601ba83cc06900c6106c8574f1f884e10bc82d420d9e3e106c1064f61841208f2106c20d1e3e01a47b08427277a416a7b6c2c9226d3d862178f1e8f1f09843c74f2f819a02ec2524f25a0f2439a78fc20d084701a40318f1f082e108c9de8e389e470fe47094f1f80c601a472393bd081a38fa70dc01322fa37263288710936b097c9c249ab85220a6470049a78cfa1c9a4b9cdab1c060a5470d49319c9a11446da45f58dea4e62106c20d0bea149c9d9488fa3fa45da2fac9ab10fa08348bf85f5041a223c4b980630042269c47192671c0e08ac49849738bea25ca4d5cdc90bea21f44da8f6d0c0e26aa6e4c5f510fa26d403189890a3237247998e3f07de269a6e7c6fb272d25ce4d383ed12e537262fa888e841b08340348dc91e424ef478b4dc9841a17d403180691b923c942178f230b4221f44da8613134d083610685f51b9e4e4420a8f1e911f223c03688e29e3f3d840338f0f04c2238a6e7c20d081e106420a80230026373c79791911e3d373e99a80230026373c1fb8f1a9b9f008c00985a107ee3c72106c063041a21f42958dcd081648146e3420d80c6373c2fa8063041a102c6e39205111e14944da52058046004c813d33507ed08360318dcd041a4cd42d09026841b018c9c893b91b95082e106820b0e69409e6e58f331e2d) (ReplayFast.packedGroup 6 0x233c387807f08b520f631688cf0e1e021403f87ff0fca116e948845b1212122c41e85b703e61e0a3f5c1750fd60a7a43cc36907891fae32786a10ac618b43878081010a0df43c187eb0fbe1f9483b87f9102214e4483817b10f2241425b85530c72273c1b888fd07060e54873891c90f318b44cc88cf137a225448484950b2a145c43c48958e1e07cc2db81a901e64d5a3f5c62d1332193c467808500fe11743f583f112091fae042807f119e116c245845d07ca18b494889090c9e1c3c04080830a4e16dc27484590392440425b87eb1d0e18e47404175853e05d4350483d8c5a233c29389c113191a86350864f0f030ddc1be88fe8d4318b41bb896482eb0a7c31688cf0f02242494887df0ff22254350883d118622a41ca872906fa05d2461c70f25d520f63878081010a193c4c6927325d62672350c62d119e4a443f288950fce20f440887df0ff212543878081010a1a8446d88a90c9e2774961899c91530df40408085123a4b0c48346a18e1e0e54350872903ae1b2c366859b217614440c984e2912b18b43c147e98d9a0db2350c3950e560f1432a86a08f070dfc1be88c30c9e22a23c0c29f0c5a233c38788950b5e16c424581d701fa07b40f9878113521e0c1bf88c28f07021403f88cf0916116c3f487830e1e020432780a3139604840c8837d1151272e040808500fe138c274856d20ea42147434781853e131c09c87810c9e028c4e58129025621c24e5c08500fe020c72e86391cd11e0646189f70f01225631688cf0a4e26a44de889493831444042807f09260fac22d87e30fe21354094889c912b1444042807f09260fac22d87e30fe2135409488949333266448549bd8a22233c042807f07e211743f188150fe213542678327099526a64c6864f06fa24124ccc64f138124264d7864f06fa2422316c62d133202140419289259e272a4ccc9bd119d05d637886e902ea180448c462d86ee233c042807f010618b4959862e927f0e5495b493b83e64d7a46dc17b10d518b6040808501061ae42e185bd02ea257c37883950e4e1ca432a862d105a1f9c40092910a76236c4d44915841e0952467c8cf12ed236e2b78998919f233c46d490186fa245246dc8db06fa240246dc65112fd233e30888da85df0c6c1a6429f9bba24fc14f82ef010a01fc327893a85df23e417788ce9bbb021403f864d127724ec4918933105f4a243d2c82d0fce0fb422e429f80fe020c6ee893f0ca2193447c893b12664a2441787a5053e08a44674ddd919e1844499439b87364dc26ddc2d704b536c601580170471366600b802d07f1361e36885f29b0306c40ac8f829ae71b4c1a84d5787764b7a4dac28f238926c624182e10c7e1a3a4c7c48903aa1c8c2c442f184120bc24c4c3f125d1238e1bf8381173d236607f80fb0b692296307888a913f0dcc15090bc91271bec27f83509117187430c8b78910f1dac0a4487d81da4962437cbef07e22f52435c4b70a9d21a62e4803090cf0f34226843690cb18fc2224847842e430a3f5c19320e91f2607a919c8ebf12042a485888ea31d443af8a9304562a723afc22704522ac23a8ca7b151208b453e473d861a19441894731832e4cbc0c0472f8abe372219bc10d066e0542354c1d107591a36107825c8d171a2c069868c84ef0a0c15b4137a2da05c202cc5dd26fd0086010841b00b200849de8ddc819316b436c86d70a5d016602c841b004101669de8059026e008403186a902a6032413b85ad0e5d09de9de82768e5f10346fa40c98242033406480bb10fa14bc25a84e70ac207e42518d568d534ef401086a900c64e447de46a980b2224c295889e8b470ebc1b1459d82424cd226bc73d0e2d108e10289b487cf15240c0420b8362135a02cc02120f2167409b842302aa0084207803708320414090806700b20f9c432917f0b464cd42b9856b110e229444584af099e1fb43fc85350a6e11ac1e781b7028e1d9c3b787750e621f5c20086e30416473c7cf45a38042106420793bd20cd167606680bb094604dc2118021082a103c20c812120c20334064806900ca008c009850707ee15b46dd858889af039c892448f90261f22246c1b107d304140a343e7a722169496e42ada04e128a010d3bd004212340348f1f20420272065c5ad094502762138f58812f109c6cc4021891a04dc034806700423eac7ce809d1f4a025c06582b1055a3e4c13080bb0026027c0348d81019a1c4446c855f0946238c2488fba819702ec00980a0812f01a40328f37020a019c7ce8121278600dc02c802300263a3403f80d9012e032c3a68093012a0a343af8f9322ee08143a087310ec20f9c0978fb7098e0fda065c0691d1a03640338f9d02424f0c01b874304d201ba04bc0691d1a03640328f37020a019c7ce8121278600dc06580bb1d0a0fa47da81bd059e0cb4924918b0eda09843e18f93070e0ebc186828d0542025c7d143e9819602ec03483b906d23e8c8b7809780ce01a47ce82090592036403f80590046004c13a879f0f421ccc3a8809707ce0fe47db409d826e01a403280211e6e04140338f9d024212349e1914105861cfc3cd876524923ed41f4809d1d1a3a141b492871f45027609b848d004201a41f4818302424f0c0338f9d22821d1c39b82c304ca038c05d8013013a0a341bd82f687d301a40328f37020a04849e180671f3a)) (q (ReplayFast.packedGroup 6 0x2b6a0b3ca251f46304c183827f04fa09cc9eb8ff508622b3c8f685570a82150c9048f9d06fe2bcc5738abd15d61b9432d9025105220ac3b888610e321bb4287838326d627d40a083c50a2e075c0b34f9da7ae4082567ca251f46304c13993d71fea10c4567837f15e22bcc36e93b315d64fc47ce53b38dba4094414884d0a321bfa567c37f159d3e8e1ca8fa30e52150c8e2c6cd2175304e512830704e64f5c21893e5238a311c6269275105621843098c4b23da15042a19209182619543564c1398261b9438c838327d1471613f827d27ae3fd49f58ab518f230e41f893ef18ee47b42a0854324124ecc9ef8c6f20431bac81091c4a7671bb49d953df98722ad418393d708624f7c42e93f527d34fa41e253f598f24f5c1c1839325ee195494c91a727e711dc22253ef87e21b742fd8c6f27de4fc628884bd25354fbe21892a727bf1f843f793dea7d70c1c139843124ea20a441688150fce4fac9f6c3f113121174111808f05794fae218827324ea20ac430830704fe09f49eb8c3d0c2630ec8f685410a864fac9f78c36a7d7196c9f553e588622894183827f04fa4f5c61a8c4318da4f9463591ed0a82150c9f68c6527df1bac8e288cd2043120c915825520414fb663382730cb64094415886127d74bdc1c183c527064fa61b786cd27cf0c8c8e3850ea7cb31b4633827308621b7428c8f9d87d63e728d7c6b30d5a11dc8d753e3874a492637a8728944b3fd45618a2504e63fd42188acb06ee0dfc5638ac124ea20a440a8989045629fa512c27327ae3fd42188ac3249247b42ab85410dda14142888acb1f0e49d41f78829105a1fc43f384d527c60dec0938a24a7c72aa4557849108a949267fa92491ebe0dec9f0c61315614f7e26a818f08b94f7637b85eca7b70c6c93b53d998ce185459353d787b211fc22253d58da60dba7fac55b02f63fd29e9c18124391fa63f48728a40b48141b953d1a1a246429e7c36d039a06029e6c37f116d4f2e09592c0a7931bcc36a46078c3e181c5b944b9811a12e427084e307a604c4018524ba4964922467c08d006204d446753c381a20eb29ddc7fb25914ece2888504a74b0ddc666539186320ca2066c02301994dfe1bb8cbea6c70ddc66b535786ee335296ec4af25b94d1e094873aa65f0ddc66e52fd86ee32e265bc377196d4bee1b18d82a5eb1b941c28718a07731ac63f903b18c14bae01692df803604ea96ec6ff10961fbc3fd84d124e604840b581aaa57b05cc0d440cd819a112a396c3a50e594ad607e81a8a56720044318716a5371bdc282528d8a564a1e37685048e5b1bd439652858fea208229dd36d0a75499636e851524f64642559cab306f6309292cc1cb022a0602929c0fd09513d661ca8f58a4970dfc1bb8acca4932ae41bd8c2aa46f0eb41b75209871e4e0a901c37f15f140ee81d9190a3fb0bd422551f9870605ac1b751f7a1ae134a8f5d2bd232132c61bb8cb0a3c70c5c1b746598dc6196438b51c5919a09542f84f638dd617b2565cacb1ec5469e1ef802d0dae1bb428782f5063605428c8c4af26a5460e018832322ff130436a516f8dd248c28b3c1f70b65430e25790c324e5450630a8a7ea18b315462f8c7718f212bc28a93532187435c26746358c6a48c285ec4c1029a4b324f7c12b025227ba84cd077135141e63fc880aa0cf006c11c50558ff249ca81dc5bd1aeb35d43ff503789061aba81ac51509a940be18282bca04f033c0ff485990b21bfa812c5c30cb618c2810c5f3235d3fd62a786c50e213ef696786571f6b20ac43087189f4b070c06a4fa38c6a1ca27cfc3ef25d13e7695387ef104e133c35c862e9f270b843584f8798460dec5584ac39f0e0dfc1bb8ac29f0f2aac1bd8c1c9ec72ad41bd8c2693db07844f64f5f9846184c6154f598e561ca437889b09eab0d7c1e14f4d8dd21ca2565c37706fe2b2a79bc2e10d213cce30a8b189e5f145428b8a309e3f03848fe4f1789ea4ad276cc05707f13b0606d92089d7b06d484c486589062192746c0eb1db1392e02f92fc9c93119c97d4e43839e494a422c1bf1089386e368836e8e63070c39842778c9e09da6f4c41b1e3d274632b89d09bbf06ec9a34ddd8db24d8a4fbc0df23ed277616c92f4939700f493249c1859609d2429c0e710a5213e235884e8f07156c3c148db8ab2236a433c46310cd1d7e0e7875e87cf073c1f3453d807a14f21a1c6f3068526f6172929a93530e14873499983aa469a48ec55b25d5242e08a924a83fb07240fe490981de48da483c0f700e924160e79254920318f486248ff8c720aac22d40a58ca2193422d80a50182028c05086a100361122052c6510c9a116c22384450d42006c052445b8b3220f40504175853e05d422d864d0c9e240247ec447088a12dc467c3d309cd230e223844507be4a32454c3f909c120f600c801b105f0a2c06984448fd71c3c392872b0d960da42a7478382f61542350c70f0c5b05ec2a786d306e5166605f80c1051600bc222445b82ea116c14f44a789120b8406a445b86fa116c467808500fe129c417890a894f233c042807f0ca220bc4e1445b93ae19444894175853e233c3878081010a020c31681750ac61a843f5883d0a72267422d87e510220df43c1891302f615ac48484950b32075c0d482ab0132026c7bb8f790902129a44ac4950b29116e31680850d42) (ReplayFast.packedGroup 6 0xa2a2cccbeb23222fd2265c023099515060b5831706e5132e223847709061aaa22dc18127a60dc2011c5410046194422d84cb0b32194454d459986fe1506011865108b6132c5c983811555132e011870f0e16132c9b38a950d421504569837f15da2be42fd8af48a83008c265870f27d616641ca870b152a27ac2a0837d15311a8638786a11186120c3f54a998ca22a641bb8bc095334d9c3288a9906ee17ec5de4a998ca20ddc5dd45418e1e4fac2cc83950e162a549b386510862150454c837918552a6654c8a9d06f22bcc553927504e61a8254cc379184515062a08b9e952f05442874599a6021944046872b0fd2120c33d859901a92a563748f4d22de1c94222922b07be153c1b386d4952709cc93a49eb8046132c1bf838113d527c61ca87e893d719444f58b9f1e9a0e5441749eb8ca24d9c2a044cb8046194422d84cb15d61944771454b8a364d82265ca9306fa2a4c011865108b62a7c5548a99159e2a941f880230ca2132c55191d50a221d444f5898902522b4441044cb8046194438593010e1e27c41bb8a970a962a54372831907e216f49eb84c90996206441087350fea12b426a85112535132e0118651182513261f885bd064e132c4c484c922212b3e1bf8a929533008c328845b15322a4a554c0230ca2116c86e8a92953f19442188aa9159e0dfc54f8ad7154940de18d89cf071e1bbc1ab884706992e361158b14959f194454cc37f15312aa632890dc9527008c328845b08622a4c9f78aa907e22bcc93a829705262b3a579c3f115e52b5e7708829102a304a554c381155120f61bc8c1a8a971be40469209139e152c41e821d27b600c2549c0230ca2116c9eb843117322e445d08b8d152616f41f8832b27da2b5c5cf91d50a22284c09384d50fe61f9441584550c52122c32a90370d6217c42e4915e95af008c3288ad688b71c3c22d86a0a7df0e045584b8d8ca21c2c5c6831b27da1be49f78483245611141ef86d4a7df4f5c32885f127de211c4e753ef8df24f5c32885ed0be20f841298445018211dc18686b0a7db19445cc8b9b0bfe2bfa9f5c17d0752153c3658728a2c7458c35953e98a961b529f3c0cf03ed4f961be8c2aa7bf30249d9c37d18ed4d561bb8c6aa6830ddc55851f586fa2eea8a0c379184d3e8e3fb877302d13e7663f865b18e530de30b8b2483171ba439240238046062c61b91f51f4645047ce531f86fa2a5a8fad1411f4646be5498379154d45062ad8635118531be22e93550ba530de011818b06fe3e8c4174ad398ce17f46374a9d986e17ec61a4541973217ec5cd418b831618b4011854115a62a6c555458d97b60df46234541831618b40118ad30a822a742c6510d86fa2a8a7cec37d06ee2a5a54ec023031618b4569854127ae44342a093d706fa2a6454e8aa3154a0ddc8f68a970a86273c7ce837306e22a5442e86d107061b9438c86550cb63d8c54f510d86fa18b454c8a9d154a1b742fd8a9f1f3a212c9f886fe9f3b206c609454195264f8455c86d727ae0de48f68aa70a82150c4e7837306e21b3436883910e0a0ee49b789f50d5a17cc34a462d8ab618b2569c02315a63b8e1bf8ae695a70dfc5694ee18b86196c3144ad383164f5c01184311dc63e742a1837106e60e0c368831b15a616f41c088e317422e343728ee1206f195432d8f6317353e76771802323da238a77cc0ff06193b8e0118ada9dc3443438c4ad387022e62417c37b15a5116e417883d08b63b8a0c5c02303163b847ce8ef8a0430df45ed4f9d9fea2a6e1be8a9a9e670ddc1be8bb49df3008c417883d08b62aac2ad8ee382f64d02770c37f0046062c5dfc3811725062e01182730862062c7fa8aeb1fea2efc0c7927510520df440a8a9918271d444c44bbf95522a4c55883f124ea2bce414882d102a1f9c4c4829d08b92bae55a858d86fa2a820c7c37d1539062e011882f107a09cc0c1813d15d60dfc57384310702238c5cc8b9123da49d41f885570a8620a44168b970fe21f9c22e84550316063c770858d09a92bae1bf8ada95cf0e045ce4adb87022b5e5cc861515fd2b561be8bbe95a70e045c7482f805600b44174167809e027a011c08d1fea059c56991ed0a860dc41b9832106362b6c56a916f088a008c00d919504720ada56acad715aa0eb256dc0bd01a2111400d809f263d2b4e0b38ad515a52b5e05f80d30602111415c801b013d2b5618389f5056e0ae4222804f23e92b4e7fa924b1fea2b5456993e095ab0dec1bf8f3318452b4e1bb9141158d2b463fa84d4959f26249aa845c957b0f842e74abb9dc63be40c38e70944b155c38849f588ee40da4f8c4c502fe153a0b3c27f04fa28941838fa302ce47b42a192091f3a46ba0b3c9f102ce28947d18c131fea0dfc3098ae093e3059c5128fa318260c1c13f827d04e64f5c7fa843113e247b42a0854324123e744fa837f0bfa2bd24fad27506fe20a4416882b102a1f9c43093ed15ae2aec56886e50cb61c641c183c506de1bb49f349f182ce28947d18c13060e09cc9eb8ff5086227c44fa83f1157a2be457d86dd0bf62bd49f886ff10961fbc26a832709971bfc425881b0fde132c2674abd944a3e8c1bf8c1293eb0dfc56949f1a4ea0dfc414882d102a1f9c9f6884d15aa2b5c36e86ff0a3a27c20b3ca251f46304c7fa816706fe2bb20b3ca251f46304c7fa816706fe)))) (q (q (q (ReplayFast.packedGroup 6 0x48d27f9c6d106d9063e01186d90ab2236c3888651031e3fcc471c8e315713fce0c780230ab21b64388865111b62b6e1bf910c831f008c46d818f27c2063c01186d90ab21c443288ada9c5b08a4596418f80461b642ac87110ca2236c1bf818f06fa185453d4d258c2a2c52677c6f70da933ae1138b6a9963030423b916698eb156425b882f80ae014c27340a58aca1ff442f92c323f243c2011c0a5105e163401180a5105e111c2418477188e194494c8cb09807196c770910b25ed20be0118447105e03445dfc4492166469a5cec6d706361bbc36a482f973a20bc0528023216610c4223844901a611dc241802f07c22f9c14589cf177e300c5f38c4586fa2f7a601c43101a611dc24189cf177e11dc24189cf01a62fc46014c3786fa2f4a601cbe706fa2f5c2fd8bd8977f2f9c61f8c4d177e2aac49d8c410aca2bec6228bf18dee33125f3c65125312ed62b28afa973b008c0528b9d17ce412c223848306fa2ed432886aa97cf0ddc5ce4bc386360dd25d8c32306d92e760528c43014a008c62590b3088e11240688483005a0f7c1f085fb188a2e7437b8a96973b1be42f64afb9dc2442c9fa4aa586ee2a568a08b9c905f008c1ca872b0906111a39dc73b105d230e116822b160520be41791ae8e770ddc1bf931e8a830dfc0c744cb872a1cac3f484830cf6230c22540a5814a008c22384c98de648c222dc3f12185029601190b308920f7c264928d0996008c22384770e1e13243288449003600b4052843108b6150439d8a9515430df41bf8aa0952b16bc2888a9527ee04ec0d5816b21860fc457a4a959a4a350c36e934714d51cee2a0837f15f5150657393fa88b71cec01184cb0e1e194405284c9088e11dc2d7851101a61124017828b00360f7c01680d1216610c42a0845b1276273c0c081512409116e22d813b035605ac1be8aeb21860fc41bb8bb28a831cec01184cb0e1e1944264854106fa2ffc5f286dd268e287239dc4310046132c328844709061124069802f051611dc38784c9014a16cc2a0870b07be00b4068808d0e7624ec0c090cf077a1ac239dc73b0b7a006c016845b15522a540c184af27b638b409d83ad0dba06ac1b6816b062e4344939473b973231ac62886dd06f2308c49d936b0e7628aa2a0c44708ee16bc28884310a820df41bb837f178624ec5524541987a31b45d08c5907e2500a264c4cb0ca2008c223844907c2120c85984c91ec6150456986318c620df42fe8c0295eb0df45e6463186fa2fea2a0c023099611241f08447090642cc2648f630ca2034c017828b07a611dc218863115ea2ec42de8c37206e0df45f384af0a822eac5f883190dca4f425f3c5fd17cd30de575854106fa0ddc5de4bb199d633bc2a0837d17f12bd68378af50a8230da57ac5fd18a52a5655485410e6b30941bc8b9a8c6311241f08447090642cc7b1865118ea11241f08447090642cc7b18c1306fa1c62264c0230996194421884c923224fdc8328c67218a0fc461c44c98862008c2658651014a111c241844907a6006c017823b01a60a2c3878af5152a03443858bb10c62273c9f886dd1fe612bc888837d0b7a2f245d383f106321cd426487ed09a53fce980837d0a2a1b745e38ba507e20c6437f84c910961fbc81a4631805e0a2c1f083df216618c49ed83ad06da1b34662c2550bed2ec694d93d2952b2ec454a8c6118762e7c62b903b0aca0fc41498ff2952b331454a911118660fc4579927505260a5c74d4cc5972e44445ca4bb1a1ba31aa57ac431280a111c0698449005e0a2ca008a9d139e2bd46628ee3204a14541be8bb10dc24b72a02cc7f187a31b46318ba118b20fc428a9403895e133c57987f324ea207c1498988a8030dfc1c08ba0a7ff42cc223844901a2469a9fec12909a14fee55a8b9d1276450257dcc7915f624ec9b15065a0ca4fe61be8bf2a7ef2fa41be8c54a32331e41be8c0aa0cb4994603c37d18112a6e12a85f28e3317f46034541895e170c32d86e31dc21504414885d103a2a6c38c4d2386ee2b1a677cd1b20ca348a675cce919d633bc2b286e30a8221749fa506f98b630d46288c650aca124432d906e98eb31b42fe8c74a09711dc2234aed86ee2bb2812c37d154938b655c8b9f26be0de40f98c2a984338b47fb904a8c6310c4610863125fa4fdc54c463188623084318837d17e2182458545418b8612bc3fd8827108249cc2a090248c63499428a837d0dba2edc5f385c30cb61bfc4258849104e41dc31892f50e3209cc5d28383139930865548acf23221594932880118e6218c9fa4acf959e30829fbd1910aca200443193f506ee33429fac65b0dc61c5a832c65b07d6124483253f1a7da12bc9f8837d0b314fc62de87ff100220ac93a837d04e6273c5d783190dca1afa9f6c37d17d54f4e1be8bfea54f0c6442092a6a6030df45f1529ba2de499491bc37d17dd45be1be8be4a22312bc2de86dd232215943fe87ff100220744158863062e49d44ea90f0a1bb31449328c5a9dc70df46084cc586fa2fda609c37d18012bd61be8bec95db0df45e04aeb86ee2b5e1be8bb695a30de45cf4acf86f22e5a554cc1f06f22e5254eca9d153f0ddc54f4aa3a43a433a54fc37d17852a765d0837918592a6e1c1831706d92a661bb8cc2952b185458f49eb86ee3312461c02f05151fae36692368a8309cc2a046a18056) (ReplayFast.packedGroup 6 0x111a7d3cfa718f3144c63c52dd803200ac09d52d197a628641f5849102524edc2ca52c987d61244289929ba1ca44f294cc7fd0fe244f2946c49719c53ec60bd855b1f614a1e02881aaa47f10cc83f85390d72158c3148655031548d609d90dc921f0dcc487836e9f631b4c262833100323ec2902c65723f31b9438b4ad5872a2b528e2c3ad219d46c62408444a35f158c2ca51a7825222e28b3c2070e661e7c13a4bc586fa2f12888c563127d31e625783eb0922444489e84330fde31e4964515782e6065c8655141895e10cc289911187d612442678455221b1f943f9416d8ac62b2a008c16d0ef20042860d0c10dfd30fe6178c3f188e349462050dd834e06ac07780a0a1a312bc83f50c5803246c2848c4af262d420e2be891ca0f3146c7ac47eb95da1faa825caed1895342e7998fa6988b31146254a5d9a16148c52e502586420db27d9d1d121213ec609d8c9a9f4f2e4c1bc8c1c9f0f3e1c630851318953e1e28f851918813d66533851314b527c606189f09e4b2ee41b64ee18112009c1984d4189022ad263ccc790aca315265bc433196d34962198491196d348e2238b918902120c0c5483d907a2e4265bc59520f214e2658cb1906f22bfa64dcaf706de071c0d34c5d86da0f14629c2d501e20c42615c52926d1304e1b7837101162ee25fcc08901160dc25f8c0b9018607fc85a4be7977200c40bb833097730c841918030976b022491f4ad586e20dbc04586cd15a92eae06980c106212e968e28aca95ef069c0d580ef03fd2b9e16a828a95ab0e54867837115a70b8439347af86360e9437a87af06a91cb618d872d074a1bd4568c36d12021b52565c3950e512ad61e98444954710cc4e84aa186fa2fd254bc45525a21652516c1ef0789288625a852909c127c606781d5219d21361be8377177118d618d83a506dd18c618d83a506d9132e1be8be8831f12d40c742258c32184c6a040cd9eb227c2052c6dd0dc2326a011c08d00461b6451680cd044a042c0528a2d08920f8422384832166132c63b8f6315a5132e052810b27b102965168447090611dc0858023099619445f380a50c6a18c48f64635888e120c23b8be726ad02965168447090611dc2658be70ca2042c011937f014a18d4318c561159502960858a2d088e120c23b8be7196e042c5168447090611dc5f39363145a111c241847717ce11241ef801b005a00bc06880cd2166042c01184310dba2b2c2b084b90a221bfc42680a50d9a0c6c54b44cb945a11241f08447090642cc08584cb180e3d8c31844cb821628b40118ab509964fe45508449005e111c069828b139e1bf41e983df011a15842738aa307060df46058be914422eb42b28f2521052ad60858ab386ee2b52516c0230ab2236c08586d90e2219445168ae7156928b636c85590e22194446d8aa0919f3e9c7d987151f61042e0858023119e42cc22483df031d233e01184b702164f5c0c744c9845a08ac585418f8a524a1a085c0230db202340c780cd021608962ae904b0b66111c22480d301a200bc016801b07be0f4c11288cf09ce064c388865105160cc4867921d0d9a48c2085c18f088e13240c7844907c20f7c01784470906034c08590b300461b642188a2d18ae318463f856515f62acc6394a2d831e042c22483e107be00bc223848308ee034c85980230db210c45168be715ee4cbc559837715a12bde5f392fc95a3330c5da8cd0945b063c0858023145a11241ef83d30ac2139c017844701a60a2c1f08483216602342188aed139e2a8c1c18bf106fa30446018c049547433c0c98f54945b042c56d47eb95a230aa3dbc22d04562c4a255c37f15ed042e0c784470992063c22483e107be006c016802f088e120c23b80d3021603348598023086212ac5f382250516273c3098c5b18a231b460b8a2b0aca420c57d884d1a4a3192255c18f08920f4c1ef802f088e11dc06880d300461b640468aa30216063c22483d307c20f7c00d802f088e120c23b80d10182034c06690b300461b6425587b70ac212e428881ff0fd617ec5168ab3a7b62fc2516c6dd184a31746298a2d0aca07848ab47eb985a30f46318a3303c20fb42488fb88f6f11241f083df005a00bc223848301a2034c85981810bf62acc9ed87eb198912ae085818f08920f4c00d802f088e11dc06880c1019a008c3db8561097214440ff8ba518a2308c62d8a2b0aca07842cb84ab20492e966168c3d18c628cc0f0849106c63eb23dbc10b1f0d1ebe423836c8cbf0de45d0433186e60dbc16f828a8217063c06680231a46111c2248477090600bc016801b07be2f9c11284cb021508962ae893b119d042e224802f088e034c23b848317ce0a2c4e783d307c20f7c1e4801b019a42cc36c84311962158425c84e70e221444090817517ce2fe42de8be706fa304c36e85fb0dfe18544258849109a1ebc41387b724ea18a432f8ba5063221041948225045e09d43cf87931eda0cc402e810b0e652e965d58ba5174e349666286cd0149304e5f38d2497f3304c36e86ff06fa212c4268be517de209c0528ee10d9a33145fc4cb1888e112401783df003600b406684770906233c38786aa954715742d98cb109ce064c388865105162a8a691c61306fe008c36c8d230ac20ddc6e491f4a0df12442ca506586fa2ef281ac31b1bb932c6068855d1961409636e86ff0a22)) (q (ReplayFast.packedGroup 6 0x21bc40d832506360c5c369818f144e0df40c78c77183216f4372829318ae12bc2b2881d0ffa2a9429a4293831e31dc2de817b0ab6154c218829318750c96481886f031e206c1928ba727652ede1c190e6974f063c5d3837d139e09cc5db8c56974f063c513837d031e306462b8ba702d62b3c1c1836d04e62ede552903a974f15941b7838321ce21743f78f2f176d0c960bd83250661289e1be8c7e9207063c4818a26962b12fc2e38cee95e712fc93b4acf8aca42448ad90e69203195c902910b0c55206e40d84cb159e206c5798ad502d605ec58a890117922ea43709111174d24064808af297931bcc5658563174e1b845dec37d182d2e9e28a829717652c5640d8b0197ae0df46214af39036438440d837906fa308a567c81b153f063c510cbff06fa31aa40dc613031e288440d8b9f15da246c48b86f315aa2b2c9288a5f82e6161441e8c0d0c222c4a40dc81b12070de454f481b9206288452f818f15aa49440b5881a9553250c41e8c7a903719541be8c770b7a206c552c43318752a7e0c793e494bf063c8418a2986fa315a510c18f072a2884513caed173d28860c78379072a4f92493c67326ce1ab490a86aa8f9b1f343a44297a4f64bb2149c3f115e618bc149829692071bcc4378d0b15aa0e54565808902e61c9c2c28927120620f430c8bdc92031bcc5658585072a1c9c56a817302ee02244e785f506361ebc98b8901107a13ec14580d5279200640f7870d027631740d6492786fa1834493883d1891286e30a8b2094332fd41be8c6091731b84953486f831e3112426d3b725d120f633d90c90e3328b406a429da50a4ba20c7c29d031e132e5f7837d18b5063e14e818f17e60df462f418f853a16f438c84cb206e20f40c7884d172e2fdc5f18bc910de2f5450d8ba7095e04a43728319267e134a426c8b906fa16f46198c411452318c60a83f1095e1b9428d9345062e2a4a41ec4cb0dda1c642de829d15aa0e54565816b21b230ac2b18655107a2f8c5e48bd50866206a41ec83d06fa3104257884c852f0a5c63748b9989e297c680822d0a9704a42a5484d972e30cc620843307e214d457987fd24ea205414992e8907b4c046274719923a1b5c25e817b0dda3094191831b0af6420c2ad857f177a46fa265c29d109a0a74567418fa06e063a192c55b26fd0a7641e903709962fb414e8ba117661594192837d031e2a945eb4325831e289a14ecbed107a40dc38c829d031e0df450c8565064a2f6c9648bcc864b0df49f8832522822852192c5bd06fa04a419288b90fe6207c4c48617160928661be93f714322f4c2de81290a2e4d84192c12906fa08ac1928b09160212bc45c86e5267d0a7638c8bed107a40dc2658a9f031e2aa414e8b14831f1bb42b084b50a522884271805507f204c41e8818f2452142a14ec29d18f22e6e30b8b1a962b185c58e4a9f8aca28ce30b8b1e8e332fb42658b9b23222a7c2b18a3306fa2f4438c91d5228214a45f04a338b7a28cc5c68c3d09220fb429085950ba620544074a9f89962fb454f837d0c2e2c52607c52912c52a7e8c88b9b1466303c11a8b8d153e008c61e8c790a4210cc62685291ff5303e3088b2c97db20f437690370dae05ec2ad891d097a15ec2bf8553184a0c8c5dec1510dda4f5c222850b003614a491a4bb3a2de31425d0cc0106fa31b25c6cb8d06fa38b25c6cb8d17412e6e5f6837d18b12bae61c910b0e392a7e63e837d181d1ad635a862a907b3ec42658c3715d620f454f4a9587de339a41ec83d06ee0de46708a950aca10cc7d38afb0a5247545cd4a9f89962bac61b8a9f184e2ecc5de4c27a776159461384331f4e2bec29491d50e6934960b591e295d730dc5754ce186f2453254fca9f185931560d38af7019e071c8674c479f6a30e62de862a986f1b5c0bd855b0dda247425e857b0aa63094222832300360f4c86e8a21027530969868330978f08a44ff4bb787de44f23b9c773102d2e5607a81ac95eb43642448f4c903749cc9b68628902301a48e444cb8dd2204456a8acb02d605ec2b18c2b10362aa48108af52592132a554cc5518724b24623481b9036289c5528a5519c2340c2908d24954b144c55292c915512a961be8bca944f310c61a92c918a1206e40d8a27178a12441f68c37086648fc3ef84549037131c28983ef154a0a7440d8aa986fa4b4240dc37d178d0a761f78513172a30c42488595101a206c3f08989053a117a552d29925d920467d892df154a20445db837721062aa25dbcc2506fa420c5db4c25a106307a408c81106f20ddc6158b9290232ef44084c1d886611525decf3306fa17f45de852923a9204636b8c1d1836158424883ed08661c442fe84550ca630943f291d526ce20448d74fb1a1be47d46114aa5898e3ec45758bb3107a45045524bb397662acc6134bb3a65e45041be8bb2a7e3185c5834a9388660fc489e90c30fe605ac4158a9306e54f461ea83f895d72bac55452df95662a527d8c17b0ab63ec49bf92930aa60cc42c085830646111496f8af6a1bf0de486f483d86ee20f29ddcbb306fa306a9dbc7f9103148fe3fc8825247d4dfe00c802b2469359e6b387fea6c7069c0d49357809a04ea9a3c2e526dd4cbe8a08c1aa0f741ec37f4c3f81a2128a513ca270a4230fa8d7c511235d4c7e32a856303154c5e1709250a5fb4eec29a52f78902) (ReplayFast.packedGroup 6 0x23f4604822d18ed23f621987e091b705ec2a948b989961b6400893350266157c42484b509c21fac37693d083d707ac0c9890e909b213483f486f817e02f41d6485987c62ee22fac5f5179d212e24e849f25cd18a62de862890930044265852d0fd51ebe3d7871090830df458f483d803204ec92d44cb8c26132a413c2d907591ad61d290f68c4f1be42f744cb8022157c26583170d8e1b34191831b0c4e1ad438887eb03e61ebc6228827107a301c2de93ed095e0fbc14e9345045a30443728bae907b30ec63b8c1918ae31fc1f885bd095e1b949a2482783e6157c40dc17b26c51ebe1ca83c50d4a1c9a396c57326cd1ad626586c70022157c3964627802214ac313463186b21c12313c6cd0e0516fe00a813b1769132e2df84cb27bd188e06a83910789132e00885bf0b82132c3f08a93179e0df461d45f584522d4a265c5bf099517062b5891c8b7f00442ccc52b108516360949360853b0a7489e44cb8c2e2d821f9d0e90a6d0a5e0b989f08527185c5b3422586fa2c4210fc3a902e60dba0c7c3a70cf61c9a091c3a715a60db2052c56109c5004600884cb002202945fd837d18cd0296052851f044a048c10f831b014a00440c78bb3052e2e842b28292852f0044052821f0636048c366818f072a2b2c2b18f5503ae165c1f992b9101d089611285610246087c18d83210d9a1b4c0528011031e05ec48e90830aa6158c2bd88fd0266245c149c7af1741089610f8317014a004440d8ba1052e08945d98b010aca12bc1494297814a00441128011014a206c10f8ba1123a158c36e86ff0ab605ec1918a5e85271b7437f926510962124413884120ee189c31186b4843f0a5c0918a27014a0044149838f139e16646ee821f05160b5428f8bb317421b742b286ff10a2204c93f8596852702940088293002202940918297144e2ecc36c84b510de2e840c7885887e72ef45d44297944e206c0528011174208945d985650dba0a5c58042938a4628741be8a2a844b1454580412380223ec2052ca9f0023184c0c78a19031e236c008851f0a4229d2008c5f511b60044091829307e60c6c0c78225014a2acc1be8be9154a302a112c5f511b6048c14986cd15660e5456a8acb0e4e02240b98489004220f411243f386361b4c0bd92930ac6063c1f980a50dfe286c318919087e72b5455942938246236c0c78c068247236c0c793d918ed004646d8293002214542c640118bea0c6c14988db103602940c18943152e0df45f48c0b122624445ed8bad095e159445c86ff0b7e170442588490fde1fec83b913d09a2424487883f30246004254bc5f511b60a4c40d86d32526158c0bd855b0636029419186ff14bf2144409859703ae4d8a008c1b90021250e46d93d90525236e30988da922f14449c984b8920718a49b6853891b7250c46d8903052615842de85f506361b4c0c7837d175e245c5f58a5f123630442b286e5179e10cc57d9359152e301252fc18f122e17d4366839515aa2b2c928808914bd250e2fa818f11b6315c18d8c191286251c48182930ac216f43698aa118fe15943728c3b08662bec6399359152f19545e6896309ce14441f28a96979b0c8c19086d10d9a04cc0188aa9880617b2550c5f5031e251c366839515aa2b2c92881730b0a183c55448db852615842fa83210da6063c46d817b0aa6158c2bd88fd02662f3421885630ac20df448b84b90a222a845e74bcd886215844a184b90a2230ec550c3ed152f124454b4a1b97e2158418d88db02f6420c2bf8c55238a04cc05f81ff014206a247ec56111f917d63098a1b0bea063c5504bc98dee1b54434c5c710d12e9e1be8b0a960705ec1b74a1b8bea286c2fa818f18c12a9637f85650c6128a61bb837d160521662b287af8dba18c437f472d8ca61c42318c84910a241dc40990f10b2e0e0c0eb8f54852f18bc1c1836f02d60a5a317c6dd10b117d6309862e8b3317d46ee84b50ac21b6437d8ee10c621ebc2cc872d043e13cc09984e107aa2f9a317c18f05261b645148531096a240c437862f139e482437d8235108e05cc10e828b017e034c16a858923fa2e9c2b28aa506fa2c4c1158fd11fc609948ce8e0c954b31dc5cf8b2b04522a947fe4ba7831e2e9a317c6d9096a21bc5d385650c5e2f340b5837d0aca30245d785bd0dca2f44139836d07061c6c42e87fb17924b0a5e8cbcf086635d49614bcd86de0dcc612838304e61b6c37b871b10ba0df44138c09180a196c61c462f8db212d44378ba70aca31dc60c86e5179a05ac317827306da0e0c38d885d0ff62f42317cc770c5e20b44008bd1987610cc9614bcd98ee0dbc1b98c25070609cc37b8f9d15d518be63b85bd154a18ba5d3cee318fd28a60c78a270fc121be1ca86f315a249423f0ca2917d516662b087af096a258c279872c85272a7c0c78a19031e21bc40d8903052630445cf8c090b7a2e9c36986cd0da20c6c5d787e117d612bc40e87fd0b322f262198bce8fc3063c604891b182205ec2ad92930aa6158c4f8857b08622bec60287e1219e0dc4170884727ae17da3f0c91b122e0e0c1c890e701aa21740f787e1179e06a41f8808f08b92e9e0c78c11144e2fac2578565174e05ac84887fd0fe2469c511481d86321b9440e4ba7a4120dbc5d7838306321b9498a90e6944f05ec198817b005e156c48e84bd064b15ec22285528527))) (q (q (ReplayFast.packedGroup 6 0x4a455c527b94e604a463952658cee37ea5b0cb5b0c262d82746c0eb1d19420637c83548a77240c21990810d7214ea481c4331205497e8288dbb0d5948fe0e481c3174948f61b5890515a148d604c82bca4531b6491e5217843a0a2a8fac6d50bee43cc8fa51fd84fe0dca8f7c01923dd47d6171834104a9478e8f184f10be1478e171833926dd37662448dd8a39f1bcc2c3872897f7073c5fd51c9897a0f7a8e2d1ed06c50bde885826b05ed369e36c8da6a35f062c90a90d899c3011467051a1a66a1574293919180aa13828c2d3e906e545fe327828306e20db4368811b07ce192289bc489226d309e2e28c26a2eb1584273516f8cd649828adc08b05c237ea125c2cf049540f614a845120793dae345868f09121ca276ec5af01fa16c2741ce83031206147454e839d0606347b54d3b9cce3bbc0c38edc8c1318248ad8b79170e17e45bf4b7d96f22cac1168b1296e7089c1148c6a8c1318245be8b770c022dca5bec5fb0c1a2df2304c6090c2a186c69d515ba2b635143028d3ca2b717fc3088d4aa29b185c6a25147a6920352885c039221544de17386909c3b099400244179c42105c70e512784b6095c19f90f2a2371e1c3ba91ce85ef45d417b5111a28e01ba885c26b00dd2ad623b8ab49d9f465c4e7835e99733b3c65c8dc2a20b020c0408e809d1b0b1c8828e8c90b7398c7298e5b10b63972878c1531cc1439e0248238a113074c84450e1842e0b7412a50b1808e42c286fc0470275437607a81fea19f002c007823ca0ff09bc6e0507b85b6461484a50798ca20ada828c2e504b541262948702a07b2c1430b8bcaa077049c26a50378b8e100c2f950318d9e153c2a983e1236140be98a871aa05b156c8f64fa39f461352815c4810885409e36986cd0a1140862b3816f0eea200a7fec5c50bdd27d64fa866f0c853fee1b883c5038637ea5f3c05717cd3f8e19384d2899f438c2674fe1a15611e42824fd5850e09f40084fb58386022407e91269f4f06fc1f44f9d81f2018c0ea91a09eb3022c16e80d49eaf041c0d7816e9eab06fc0a54f5381f23cee2d08bac9e6718fc79b4ecf82be05647674f2f8cda1ab2771c66d0c8921ae2ac886a9dc3171474e4ed782f64f52390c6cd0d9605ec39092929c673d5c8158e329da31b4436483509d670c6c9524eab8ca20c1c3564ea59d3a0a0c7f94e9d8c9e4a7a746c2c71d19390e23d8e42891b054c2464c278c9a309a46dc55b11b5272e06d89ca986f155c61b49438ab6250a4d6c5591359090e02f82429c63021499947ad80ba1eb2447c1b324bd1d16070888e800b1e543a2806f000a091a6f2c0811bc938b618282ff01a9388e37886890e4d0fde02a83f69bf703f48a84de38e4e0b840918371023606026edc679257d376616d92f09b8b0e7c1ce80d49aeb07d41e24d2f8aca439a685c9cf071e0a841e24d01813240ba670c0ed014132e60af81531bb131e63ba874098ef179c36a4c6383e6496a62fc4af09a5317637c85f298b302fc8134c5586ee312a627c1c7034931160188177182531065f68588987f071c4874c378ad604fa619ced11be6376c6e24c2b963a0fac58d4c278cd61912612c6f722fd305e044808b06e530568168ea51fa9302e81e90470e2a41225f3c08d17cd30262c4875f17f707541b74bf797ee40c475982951fc12fde5fb828f05323aaa5fbce9d05223f62186c0b9018a0c324a1c17912852fce8df855093ef034c4fb4bed817a30fa5f5c0cf223527de060830c808301044fb4be98ff24b0a5f3c3d300612f4e68c8bd31a712f6e5ed8ef51b9a056476b4be18cca1f1c3e24bdd860e0af25edcbd51bc6057c79d4bd582a605546fd4bd39aa633fc8a08d2e87bf0f7c22148598da61b4442c4bd185c6095a5e6c2e70d292ef62428406864b156c1924a1b8982047a192c4c502f20c942ad8a1b0a9e11140bc90a696872d0c3594bb38df20c7436a4a97952e38149c78fc4863b0c745d94ab380a245f225cc4b915a52a5e5598a9697670c7c0184bad88f6128a5a1c4a308fa1ab258fc6dd20f5135e36e84d695ef017c89b49eb93d6318a52fca5f15ed2c06248859a95a741e47ac85211a112ace135825f1c212a9637d84c1063e1b5250bca1719852a865958a9f86ee2d0a52eca9f0a32297254fcd190a2634e250bc85f142d2a5e804938f1c452a4e02a813a90bf32e42b28cc28f731ee442f41138abe47b2088c11102261b5252fc1c9034d289e1b1834c9437156c2a64a17995632e49648cb293e3159496449c5813206a24a1c4c50a9d245e1bb8b4092270e14567491181320ae247ec391242d22e60b983709093193c383c55f0e21188e04c8305057117d6949878309861112265d1f70a6d12e628c8525142d0a5e37b85ee83d700442af84cb0db207ac38886530022157c36c932b03e612d429385b70b62138424e849f24420a5c9de862283d707ac26580110abe1b4c2fa84e302660c6c27083230d9a0fe41e883438a1648a428241eb8bea132c38383430bea132c00884b90dfa157c99a84b5026607ac270835d0b6e0fe487d83d11ea638c2085d2f702150d0e0088343099517d62fa84ca8e0f1b64008855f266a12d437d813327a213822fac52700210d0e2af83428973132c008855f109222e436986cd06420c6c27181330e0e08ec1ae8fe7138a17d425c905111b6) (ReplayFast.packedGroup 6 0x201c1468e5d0cc60da4310836506613a8623f80690d36176413382c3252a39747b687990f8e198c31093d69d2744b46d14e8589fe394a727ce5325c6462a701c26b1cb1370e0e8815109e6005c7368411083239ac6d5c0731b4506e66d58e57238e045c08a8e55037606e47378e63217213cc6ab8e671cda104496c4dab835e242c72a4da9803601ca6c9c2d308d2101c27f84f70baa39bc73687150382199c72488051065364600e86990d3639ac72f82d910750f2e2ee83cb08e610026c3c207255d35a6084916d23c92b4e06a8ddb246211ec3574a5394a638fc20a906094a710242078e4e8a4b2b4c28c852514a5148e28e85231a0d33be27a84ed0da92fce27c84fd21e52a5e0ae816302ca3b2a543ca87052a0a3c73c4a879ce60a447a04509829e1bec28449e79e2638aa4f0d2e51e3526e64dc8f2708a239aa4dcc453089a39a24d1c1590291264e5248979825230d2486c9791219260e00d840692f31b5c183836312d504f60cf813c92d71b641fa84271b21258601091b492830ddc59149398dae24e249ec6d706c635a249cc3631b2124be36b83631b2504f6026813c924b1b5c97d490d860e2434490c6d706c6356a486c309233923ee36c83f491ef1bac475c66b1ff9237646e826904c6381246ecfc504de3842468cdbb21c2309a465c373039a0db2464c8c91b56099c6d448c984d209c475048c5a7424e8a44dd1490d29226644d8898917f22bc459cf8b04d237b2457c26f04c637ba455c6d10c7a0dca453c4af21d214d244dc89b03c2076c53f489b967a07645434899941228040ee89e8911316245f980d490e74e6c47b82671b811a564398d870d2a21cc6c38e0290f72c644618b3e90ef1bb4824487384da09bc1318e0e8d2b099c6ff464b913644f230cc4d907e90d7625a8cee8187194499d4027811a022c8ff401d803a18640618027216a009c30c801d0c962224457887306ba248499c838111f50d764f0887b0dfa0ebc0ec8eeb11ca0d72325c619004e00740128015011604d449a864b0bf6309c49c464b925e22bc492893d0866192a30cc37f0c31192e046808701123bc43258f6f031a3a1a30cc619004e021c0448695034a21da34ac027004a005434a487786ee0df445993391155192e046808701123bc476f4619803a18643254695a16a04d2325c02706fe42d44624027803a009c325861f11e1192e30c801c8187250430d88d0804f030c05c802703fe07e42dfd3390116305c5fc8011072a1b4461393148477021c0459218804f009c44c801d0c2a24d41bb8960804f00540138089267207cc11d85bf17f248241dd80c501720054013909704aa2a5c32545bf802a00940f981352672007404383bf0c96185449a8897117e25e42df890c8c9700540128135010e234445388dd10ee232c2dfc1250122398200ec0c30172009434a88eb003a26e432589a3111225ac46481f90ab616fa464c8a31112264c28b8087011227840d2898303b623224f0c889004a005409d4983810e02240d28ef5024e23224b5c08d011213b427885548c9700744b5801d0c96232447589b91d0a42d499c89e117f20ef41ca8dc313ce276c55189829d0b007448d837d128d370e043808b2375192e298801d114623ac4dc80c7018602e40438025002a02240c181db03f2370c4ed864b13ce16242b28e931ee6062409a8ef69b87007445188eb1372076c06180b9030607e46e184331305370e0c1808d010e009400a80891ede04d4778464b803a488c4e489e10bf2274c33e864a97e7031c061808d01122fca00ec6950052009400a802726f61bac382801d11ca0d6247bc26904e23c2a00ec029018a007405c8025002a009c04488cd2696425c12a8843182614a41dd83b9027642d498d8873046623dc6c38abb9b7e09b46e148f791a20dfc45348eb8b3223aa47ac64f242123ae4b5932b1e45192e046808b0c9523a636686d10bd9237e043808b2639235e9098646813b106c04e469591be23d447286949133235c1bb88d08d2b226434a83589133030c06286950116022444c83ad0e0a1b341ba4695803a030c06380b9018a23348a38087004a0054045802701122fe41ca83730d9a1b445e18705262a0ee41dd8695216a04d498d82331b0e23ac47b88e911a221dc453865b024a2aea6c3c26904e209bc7e148f5818e0314061801d0172022c04488f51d0a3c8c4b5932b002223941b99339228e2f0c6c34f2391920dfc4a34e85811627242ff861113a6309c4f0496b928e0ddc4b54d87a69e278269dce851a752f0e3668d868ba339642e88e6491bf454c46f49bf811602241d28bc291bf237c472c08b0112486a46fc8e511be3c8c2ed89bf0c2e23a2791c0c5004e09740148015081a3c8a98ac0c7018a0234045933ca60312d4293850a9537061c0f148df91be239637b80c5004e305c368831b1535237e98085fd018a005401388df11c94c3625e8554a60323a40628015004e237e12b88df1c294bc632891ec90f321e415c51db850609dc888c2bb01e2027a1b5c36b0da933ae2be91da83cf44440f34bef98960fc461d4249840a09841244b979642316c1148b96899313246758beea5bf08a45c952d182f64822529c51f14a51c667168718a57f0fb452152b983e616c2953c283139d4a7e1088be6a5331614918527f946208b45374ae195c2)) (q (ReplayFast.packedGroup 6 0xb0c1648e711cc6397c72e80ad13ba03548cc8e571b462ee41b48e55015e0a2c44f91951cb246dc3478e6f023e04642628e5308960564734917718f2377a08fcd65248a1f52057ce5b059239741678e6306d200b4012801f002e2ee41688e710056359431e80af1cde13048c18501023d02be72d82c91cba0b44738863f1cd20b3c73183691caa0b0c72f8025015a007c4ee8e57228e39ac05a80b1020616442998ddf27721df2056ce5b05a239c42418e69090e399c1e784891cde007c8a38e6b059239741618e5f059e398c05a80af015a040c0168017004a2ee41b48e550a66377c3bb877d0fba10e443386211cca227c72c82050e6600e49278da2a28f0b44738807908fa451a98ac7250d92190a0c5c18b06c118ee31d8444a62311a4239846f1cd6399c734808d10750e2e3898e5703620cac05c8e5f00f201ac0ac81011cc20ce4731931507151d0e0de874300ba03941658e5d0e7e001c3a982cf058a396c72f919f1b464c4c2f49201882a399a8d4c1bd00ba039400080030072051472c87692622105473385e91ce211a41698756920f121c03c82db2332005448351538586039c0d88205048e1e54887880509e239bc23393310b223d040428e5d1cd218fc85985310acd4546173806300f203dc1dc915306260eb433c80d4a25b03fc8ce4ecb85b64542156c2ad003601cc1e88e651cd613c420e8e6c8b27452c72c42ad890a13c473682ad1cb610a42c98e6a8ba301e415f82c72401164e00e806300f203e487d912d1eb246342e88592855b46a41568e6b090a1f2472b8079003a3bdc76582bf058648068cc8e5e9d972ef42ea84ff1ca606c41258e6301ca3d046f28ecaa3531f2472b84ff1ca606c42788bbd0baa02d477b920106563984443c84306bd092e196888704953bde13182671cb246a472f42ad8f92395c24284ff1ca606c45de85d500c601e407c82ad1ce23bdc731801d065a03540a482e10eda39747fed10f05e10ab63e48e571ca606c47fe82ac80f301e49bf9349885a39aa074c4f11cd9039607280e926914dfe9bf8078a72742a441c538f8d4e12a29bfd20717da4dee99a83f4a6c7137c73453618e1e1aca9a7c0e701c64d2672b87c91b453c9e1638f26a68b3d84731533d885e39b2999c26f1cb101e603c8da2a65f11cc23a8e6709e239ba98dc00b1cba10042ea9312a6331f0c93142f79b46398c1d982c501c2245472c82f7051e397483e87d4a62f43a4903c4271cc944be87080831cb90e2e07083b304e244bc1c54f278d360bf2750c32b04a9364e034801d01aa4a5415f82e305b2397472d8e5f0412364c12387990f8e481c3128ea11cd11e3e1668e710582397c793878ea62b0b141698e5f1ce203fc23e918ca5f7438472e51b381f646ca972d1491cd548069008148a5c348e420351d9884e101c1e88e649b2700742ed85d91cce476473840eb9ce21a7423480eb0baa0afc0698d931ca601740de824d1cb60b7472e9309100e198c33386250e2a39a473792e10a1909360de805d065a3c4c3ab91450f2600341264f13800e00249da43898d3a03ac15f82e305be396c72e8f131e4639647b683891f89364e2018d929d27020c1048423270a39641328e92a5c3100c13992af1ce2175404182bf017e13fc2b585491ca6395402e81b725c2397c5d691b11cd6188434e80eb26314b8615f82d705b2396c7318209065a09343b58108a55f39c406980bf08d211cc23a846f1cd6399c7378e6908064f5c2e28c2725c215ac254527da12e368a90dc42b1b45486690881e49e4f020c2f48e6700c2035c06080bd017e02e442a8da301f203d48cc8e6b1cae397c232869f05820a3c136913f036a39bc79384111cd921562f487d48f1f035c07b8da301fe39ac07d8e570f1e396c05f92191cce215412b521981ee368c07f8f83882a39aa42ac02f0182101a3c7c08302b206c416482610f1e21547c1832b08ce11a47308e631cde39c41dc8998a4230564843c1511ca536a616092ae8fab106c73347d389fe39ba156c2d101f20ab473384790faa1f4c2ea8d879b52421a3eac0630f221e5489d90a90292051c196928b1cc6022489681cd252a396406a8e5d05b2361c72f47d3a7020f268968e58855b03e416885dd08e61f4c98183cb080239a473283c908ee012c15647d38fa61f54854910f028e479600682469ffb03e484b80491cb2097c7fe519980c603dc06a518b882a106473585a11cd945b60d982c50ea50b2e04182cb0ead451e16182c91cbe466472e50e987aa49f2793c1b11e4d42d62798e6ca0c310249be8e64a093080496c4b0b8836368a038c20f1cb2086403845939cba396472f82b5051e2c2a10ccd65043608646778217044603d407c80f71cbe0ad42c94b0b84da2c322c9c2171cba0a3c7368e6b1cae164c6b28bf30b6a09b45854ffda33e397a100c4150812368c1008e6493630b84241863f13621114223802f0a8637241454fc5851e097c17c4fc3867a39827b9c9151cb13d8619c8e609e83020c7b04f2789e6394a791c25f04ca39646d187599e261d647354f13882a452c6d14f0b81ce06d4775483584be0a3c41a4ef780c603e477ac01d213d3bc61b48e5d1eda1e643e386630c421894734854921653bae34d85d904ce0cc476fc08301023b2e72e83691ca90cc6161805f047a1d6c89f82030412) (q (ReplayFast.packedGroup 6 0x3c72981791cde13c4736921b05931f24156815b1cad09d673781fd89e206e62158e6c82f3039401684070baa13040078e53015a040c6b281bf08ce45140408f131caa396c08d83ce8233003c7298103005a046416b82d905aa396c7318e5d080e1754176811f8ed60bc208cc02500f220ec8cc8e6b00e710b46d140598106003c72980ad020600940158079037a016472f80731cb60b5c08c918d233203ec6d18e5702b2047c3d693111ce217a412b411f85ae00ac750411980b2397c0398e5b05ae003c72981bd01060174056802b08c2121423f8487016e1d6c7378e691ce21f04403862523021c5419586690baa0972039c00f1ca606f4041805d015a0cb40398461090a121c05b8e6f1ce21f048c04073801e394c196820900b2397c0de808300ba02b4081801f004a01e4039879f0f7e1d5c13d838d0cba39c416d890701aa368c084c0fb1cae05643be879680b3003c72981bd01060174056810300b239540848e690232396c19680730f7e1d5c1c3838d24c6118c23683af0e26395c7358e6f03fa05e4845411980b2395408e811b001e394c0de805d005635941e7811901a61184242848704ba4c247378e7106561f0c8c041199aca016472a811b023a0f3c8e1410980b2395408e811b005a359423f81091cb60f3c2034109801e394c0de80ad0206082419680730f3e1efc13a838705d6441c3ca90a905d901ce3b4814a80b3003c72981bd070609cc081805902e214c40398e5b021239a4859862104ce216a084c103001e394c0de805902e202b4041853100e6396c1968209228a042421a915880eb121423f8e6f0a6639a2039c083015a003c72981bd00ba05ac03a80b721524c24403802b00e639c408c85d50a1a39a434d86250cc504660078e53037a02b4081802b228a0cac12c407385ca17a40394075801e00ac03a89bd063e286a03ace7108de14347344059801e394c0de827301060174056802d0eee1de43b480b708c2016472d8075080e0b94957407588c2003c7298103003e0094015807901aa01cc2f48e7108d239ac96c82c91cae20e46d1407384ba0cac08440598ef61f0c3d087770f26082419689c1048a0bac8eb400f823e003c73882e1022a0b9c02c400f823e003c72f811505b20b5402cc11706e9003e08c8117005635940078e5b00b2399c1e7814d04b10166585811f017e489a007c11f017e005c00782651e46368c03a8e66801f4d3c0dc811f01a6045472a8081005a01cc7378475001e368c02c8e6724164d3c05f8423079101669a785dd08461d6472c400f8372017c08a8e55010202b43ab87d10eb6443c11e8e670bba003c02c423d89ee4cf2039c07308e608f2039c05f269e06e408f81151caa020405680170eb61cdc88783311cc60d246d187c91cae214c34e80731cd50d2627f8e67083242d2198c2df1cba082402c823d89fe399a0dcc11f017e045472a81bb035e39bc72b87c91b4613fc733841523162eb4735411f822a395411e8e67023e06ec3e9411f804a007c03c81b901aa10e472b92d9069239c48d98e5f0d3a11a463c80d70bd6398c08f8e5b022a39540408503066110e61a48e7108721402281c23d1cce06e4016920a8a03045472a81af037208f4733802d2416047c72d805f022a395404080ad004a007c03c81b901aa035c05b8779047a399c2808e6918f2046408b8103005a35947a08e5d02e214c422586410a061b5211ec3491ce231e4012801f00f206e406a80d7023e396c08a8e55010202b42ee84732092395c0d7926f047a003e00784008a030d24738846f004a007c03c81b901aa035c08f8e5b00be045472a8081022e02b408185011cce42e444f8e6e8a030d24738811f1cb617744334349822a046408b8d651b860d2445586d4869318ec0dc8fc30d261a5c03c8115022e17ac7318dc31f0639a463c8025003e035406b8e55015a040c1a483ad075e432472f82fd0f521dd46ef85011cdd3f0e6b28115022e04646e18f831cd2175492288671ccd3e0e31f83729b8718ec0dc85eb1cc6046408b802d1aca2f342ea92451cce219c2228e6890cf31e4012801f00f206e406a80d70bd6398c08f8e5b022a3954056810308d6219c7378dc3035e412472b4dc38102215c1958dc290cf017c040889e8c77009400f80790372035406b85eb1cc6047c72d805f022a39540408119022e02b4081802d1aca1c7c39186d51cde06ec31d8e6908da219a63cc0250372047c63bc77d1cb51f767c18da283731f740dc489f8376219e05b87791bbd1f762f58e6300f2039473584791cce1f746d180e301c2397c72b83bd2256106473647dd81ca39ac3e48e5701ce44b472f41b98bd6398c3ee8e61067606e23eec01710ce11fc23b8e670fba39aa224c53108911f7606087dc90cf045472a8081015a118408f8e5b00be02dc3bc80c10206005c7348ddf1cde121423d8e671cd61f7620a927c8efb01e413382691cbe46646d14733803e009403c80d701ca035423e8e6a8d1f0e0c9c145eb822a0e0c08b836e8873045c08a847508e639bc85c8e66823f3f0c08f43cf8bc617ac36a42c9803e009407c91a4823f00ac12a40ad815a0afc0158255015a047c73882d32689047e01282bf003e02b40168017005635945dc84c104ae02be2f08c76815b02a415f8103005a005c00f8025005601e472d82d1059e) (ReplayFast.packedGroup 6 0x4d3c72f80e51cd601e47298e61077e029c89592e2814f4d3c72f82d71cb60b64731826905b639c42ec80a70495009616b80ca803f03fc765400f8042007403c800f05b6468a007ce571b46397c005846100f203540078e5b003e02ac1c5802524f2215434940258656395c6d1800b0166118403c8589004a14c49458e55026e268a055cda30016056417b40259aca02aa00fce571b46003c72d800b1aca1c8c012801f01571d7c734846b1cce17a45f98256803f4a2c00f8e54804b050423080790b4249e48fd85e90bce399c2358e692392142a007c00b02b202ac05980b5000a01e441b93c70656398c4cc83af001e4a2c72a801f0b1649e490c91fb0f16175470e401f8166263c29881371071003e391846100f203540028d6506ce003c734846b1cce007c4c784f909fa14fc92286d50e2218cc9b9401fa4f2318c8fd89052489003e3af8c6307cd002e17282e71cb64f1c7314005805a001473383491caa002c230847108d6047c737400b869239540078e53015a040c00f802500f2002c7378147023a39c4211848901aa062c73592d9236a03e472b8e5f1b460564105411f82f239a208ec00b1cde051c1a48e55000a399c00b801f023a397c8da8e6b082a426c6d1411d800a399c08f8e5b0bba002c7378147023a003c72980ad003e009479183750362395c3e490ab0fb9051e08f8e5b000a399c0078e53015a051c0a582591ce217741268e6305b20b7c72f8e5d1e460e247b68e6b0f321f5c98183cb1cd24214732414b81a6047c72d800b1cde0014733800f1ca6040c05380e5269e39ac72f82eb05b60b540a58e711cba1db42ee8ffc84b3047c72d800f1ca602b408182e705c2398c72e81bd065a466a0a3c11f1cb6002c73783491caa003c72980ad020615247348085028e096473882e71cc606f48c34259828e0d2472a800b1cde15247348531023e396c0028e67001e394c05685dd049a1f3c731862505be39720a3c0d3001639bc0078e530206029c072934f1cd6397c17582db05aa052c7388e5d0ece1f6c12c411f823e395c3e48da3000a1f5208fc11f05ba397404180ad05ae397c9a7800f1ca601741718e63037a1d5c3b48103002e20e40a34259869239540028e670a6215244278e68823f047c0c5c0050826399a0bcc5490885047e0058e6f023a003c729801f004a01e473590ab08f6395c06a81b101f2368c0ac800b1cde0d2472a80051cce003c72980ad02064494042840f1cd239942a49084823b007c012807901ae039406a847b1cd5002e015811f1cb6002c1718ea1023e396c00582e3001e394c0df83491caa02b4081811d228a020c0bc411d80560472005c11f1cb600ac0c5800b269e397c16b811d8662175412b400b9cc604740028e670206003c729818b1eaa1dbc3eb8769023e396c0df83491caa046c02e80ad00564514165800b1cba100416e85d5252e097208ec0051cce040c0078e5303163d543b787d70ed2047c72d81bf00ba02b408e914505964c6a08ec3491caa04746b2934f1cbe0b5c89385d50661062e08f8e5b0656003c00285630692395408e802b278a096208fc00f1ca6047c196818b1cc5047e21c8e5f000a399c2258e710bba047c0078e53037e02b408183311e2645120c5c4391cbe0014733844b1ce2177408f856300f20cac73083b903160eb208fc00f1ca6040c16a82d91cba398c196811f1ea9112e21c8e5f001e394c0df83491caa02b4081807905b61ccc211914508960cb472b8e63077a03ec0bb81f688470d2472a802d0845112e21c8e5f05b61ccc0078e53037e02b40819125228a0564878832b065a368c8a88e628873005c0a3934f001e394c0df80051cce02b413284358bb60dd2211c083010a397473484830c7e05fc2254375a4de433c2004349804a007c007816b005a005c5dc8a1a86630014733800f1ca6040c00f802500f2035c07280d51cd611ec23b8e6f108a39a208cc2e301973d8412a405988f239aa002c3311b46003c7298005037e39bc278933c800b016472d83311b4609a40168025003e005c0078e5301960cb473180ad0232175400283311b460d2403c83751cbe2ee441d8e6b01ca3d0472e836914350dd608c84230bbe17941ba4423a69e00140078e5301960cb47318eeb1ce10dd60168017003e00940158d6523050d2616c82df1cbe39749a782651e810166065832b0056457c87082551cbe3974171934f00b2398a198c017216d001600b8005028f42dc6d140058232003c0168017003e00940158d65028e0014971932f1ce217942ef9182828f1184065832b004a00ac03c8147017e09c41348e5f231a396a0a3c25504d2396a002c0ab016604642ea800f1ca602b408181472152001472d82f18bd239c4997933c85d7003c729801f004a01e41754119805a046420342eba42a03fc731918d065a396a0bcc3691cb90466065832b001e394c0568103002e00ac06980c108c2121423f847904ba39bc7348e6b1cb606fc04280e5065a398c7309125212e355c6d181591cad032e0078e53015a040c0658461090a11fc23c8e6f1cd239ac0df808501ca4512065c01702f239ac6d581191cbe05e4735802d0982101c0078e5302064cf42788e6f037e052c85482eb02b2395c96c80ca85d74d3c2ea800f1ca602b46b28e1d1cb60f3c2f4811b1ce2395423a8de482f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39a404287550eea09942428e6f25fe1e9c0658e6b090e39c434e82fd075e034c0728e5d00f2040c73181190e260eb41958369048a3954006807502e1046602c811d1cb60b0c9a780491b46016c00581411cce11fc73480850eba1f1c4048265019639ac2438e710d3a44fc14684851cde034c0728e5d1aca39243328e6d0c4213b427a92168207016408e8e5b05864d3c0248da300b6002c0a08e6708fe39a4042875d101209942428e6f25fe1e9c0658e6b090e39c434e82fd075e1c5442985691cae162c9bb40e5819639ac00581411cce016408e8e5b058601246d18265269e016c1048f41261217543d084211cca0f4426f93791cd2046473840cb80160504733806900b2047472d82c30092368c132934f00f211e4081801d01aa0b8472e80e51e82175421380ca81cb040c0a08e6700d211e403c801d01aa0b9c0724103820639a40428e710282399c23c800b00b2047472d82c30092368c132934f00b601e434d85d91b26398c0728e3124da215c1c287a71e4d039673181bd03820392081c1411cce137c2ea811d0282399c02c81031cc6002c72d82c30092368c9a7824d047a394a081c1411cce11e400580690092368c02c811d1cb64d3c03c92951cba137c2ea81371d2639942128e6d09ee13c472981bf1cdd002e0a08e67001639ac10c824b1ce211bc9b1400b83be39bc02c811d1cb60b0c9a780491b4609940c5800b0206398c0a08e6700d211a42318e711cd2023484f424b80f205047338069043239c42378e692252118402c811d1cb60b0c9a780491b4609940c5800b0206398c94a92ae8433077c7378059023a396c161934f0092368c132818b0016040c73181411cce01a477a41df80b2047472d82c3269e01246d182650316002c0818e630282399c034807908ce11d42368e6b1ce239a417391288017062c72984610282399c03480590092368c03c932f1ce2077c737846708da39ac734912909be002c33b91c11cad077e0a084f11ccd062e0a08e67009208f46d141438656001403c8143210d05e629f8180823b04740a5c0731cd5047608e82dd1cba0b947388059269e01246d182710d36052c72c879d0c4218947348ab5240d052e10780491b4604740628067000a109c732805700620f443ea4137894a309c55a411d829601cc735806700f211e400e80d480e70124039405980b2397a08cc62504f5029e2108e6480e3484472b40598092368c00e80711cb604dc3ea80491b4610b402c407180e2007403c85d90bb639c473382db102101c603880491b4601a43ea4071803a01246d180051aca01c4134826f1cb6396473090fd041e0cfc19a931680e301c4738801d009201e408e81791cb617c408c919701aa397405382d901063db473187930092368c2178e6d09e24cbc7258e6e82f3047400e8079231a10140a5c1411ccd051e879825682830124585411d8092368c08c87d5009247646d14119803a01246d1807901a6106c733883b269101c600e80491b4601e400f934880934b940a0804900e239c408c80f91cd6121c0558406809301c473889071cbe046407c8e6b003a018c00285d50bd2396c1618267023a1eac3c982470406081472c8049006202ae1e880aa823b051c72e80711ce2241c72f85e91cb6099c16185d5023203e4735869f269e1f2472b811d05f2394c146814b1cb2454c2148e6c829701248b2414780e239c44838e5f0bd2396c13382c30baa046407c8e6b0d3e4d3c7b687930f563f142c9411980e239c44838e5f090e00743e48e5700c601e406a82bf05ca0b841738e5b1cba398c13382090232175412387930f5626d41e441198f92395c0388e7105ce398c0d982e11cba020c4838e5f05ca396c133805f057e4d3c6c38e6b0d3e214c3d587a70f261d4c8838467065a03967428e6e80e301c42ea85d90bae396c73381191cb24c1c05f80e4823301c42eb8e670bb2396c2ea8119017e086412b411980e217542eb8e670bb2396c072d09720be260a038d2e5028201c406084791cd601ec055c41f1cc901c603880ab1cbe099c1368e5b1cb2083c87340ab80e2007403c80f7231a3bdc72d4071803a01e40558e5b00e2397c07b918c80e302ac72d80710f92395c08c8e6303660ecc8a48e6b08d21a6c17486551cd61ac447788ed1d1902ae00e85d10f92395c0558e6f036a052c73180e51cbe4d3c34d814710a503960558e6f0296398c38a87c91cae06d423a801d0ba2018c03c80f7232e39747b68f410f2a1e6407288050f8e39ac33386970952162c2b4414b88ea00743e48e5700f23c2c72f82d9233102ae00e85d10f92395c03c80ab016606cc0d78e631caa364477840ab803a17443e48e570156397c9a7869b028e214c08e8e631ca63bac99782c91cd9051e02f801d00c600143d587a70f2649b412393811cd2080c72c83d9009200c2055c01d0ba2018c03c80f7232e466472e82d91eda398c3ca87c1028e0cb40558e52828f3db43ca87c1070e0e347b68791227608243e48e5704f619747a081df055904763e48e57000a214c08e8e6282834184733413780f2463408fc0ff269104768848e608207394c0de8e4e8197423c73240ad8042456a053cda30faa368c9a78e5f05ae396c13482db1ce2176416a8e5d1eda1e543e082d91cc6029c055c00500f2054427f832b230239ba053c0e11cae) (ReplayFast.packedGroup 6 0x1342038c847210101be037812702522ada037cadf024a312202ccc0d17ea12545e74049811a1204977403b8d961b4c1a74039860e0f02012ca530842391a007c65109490036870829680170e0c58f40098c9e0a0c32440078da21b241a6400585ce4bca001c1cd189d0006002832b0012396c0c58e530002002c00190fd1cb21e3c97d40038092000c6d140058092368c00280039cbe000c3ea40058012396c000818b1ca6002c0068e63000a39743c78e59041e0092002c00d1cc6002472d80070316394c0248da3000a395c0ac800b01ae085c1b48e55224200cc01c8e59054208ca006c00b01fe39ac0048e5b000e062c72980491b46001472b8159000202d405880d705a646a4738806f0e7e1d0c44040098002002c05d91470295001e00580c1017e02e463b800100e2398c1628006800b00ec005400380020b1473182c11cba0b1c73882c31cb63d8483e400180160004002800300ea4b62002c0791cbe01246d18265000a396a001c001009201e40058101001239a472b800f1cce062c7298da300b2396c001873f0eca447c26f85d523ca20e2004c18b1ca60124237846d0019000e72b80591cb6062c72980491b46056403c800b0202397c0398001001e399c06b806f0012000c732908f0baa4e4c70e405980e6002c05f8f730316394c0248da302b201e472f800b01ae442c39f879b014e016472e40a78e8e1cdc39f87d900f2397c0398001001e399c00580d720e241f42ea8e710d363c9c17c8853075e0a34731886f108e1c4c3108660800b01e472f80010092368c0028e0280f3000400580ff00ea39aa039c0010166062c729800b01ae030405f80b90092368c19580731cb60424000832b00e6396c03c84671cde003c73380b30316394c00580d70092368c72f82650f2e13c497140798316394c00580491b4639ac96c80ff1cae20dc72f4073865602cc0c58e530016035c0248da300e6396403a8e6b25b203fc72b8e5f02b2442c39f8765029101d60078e670092368c233827480e7002c05f800f1cce083c0248da305e2095a007c18b1ca6002c024846508e611c473592d9001b39c40078e6e800b083c00580bf0092368c12b800504e2397a002c00b017e01e407f93111cd639c423285e91ccd000600080051cb60034038cf610092368c87f9332801b001472d80010316394c0248da3001a05647308e5706724772006c0a7001901661038da8801b00040028e5b1dbe062c729800b01ae01246d1805b2206000c01c87ad1cb20cac03940058092368c0028e59040a002c06b8001001a016439f911f048a01d43cd80711cbe36a472e82470316394c76f8369048606dc72a4075800a3964102800d00b21cfc88f82450002002c06b80491b46016c0a18edf0ea501660028e59040a01246d18039001a00040c58e530016035c060806f02b2398472b92d901f6108420a8e5f1cca399c065908d0baa4e149588f12800b062c729800b017601246d1800500ea056472b92d90842399402c910f0156020c0428e5d253e39a2055c0491b46002c0c58e5302b2395c96c92e301ae4cc473784f124010166006800b0316394c0248da300ea056472b92d90842399402b80e501f6397c00080d7048e09142ea814300b2399c77580ab26f239c2072c0491b461084732800b017602e40028203006210541e88e6680eb000476f80a700e9032e005818b1ca606c472b92d9037e39bc02481fd1b45029e005818b1ca606c472b92d9037e39bc0248da3040210ac0748e6680eb01c472f818b1ca6012457b8da280e300340008edf0316394c00580fb1cae06c406b80491b46016c857400d8016030405f80b90ef9000600080079cbe01246d1811f0015000600380491b4600041358265014e39641078e5a8003002c06b80491b46016c0c58e531cc606f400087570f261da40388e5b065a032c00682ec80e3001c0248da300e200e472c8073841e002c05f825480e3001c0c58e531cc606f40248da300b6002c06b8001000a01e488192111cae00ee03992d8801301246d1803b00e100060038e630316394c00580bf0176001404180850002002472e8e6900ea39641088be71cca029c038873f223e032c48a8e5a81970cb412240a7801602fc0248da304ca095472d40718016035c0248da3000a01e4210806f25b201c203ac0070316394c73180491b4609ac03a8e5b065a235203ad12f000f062c7298e63037a002c06b80bb0092368c002832b00ea396c0538083010a001c72e8e69042e032c7328be71cb201cc73592d901fe395c72f8159028a445488540cb801601246d180cb1cbe03fc2108e6a8197029c003832b0316394c0de800b0092368c06592d91cae05640a293190ed9032e02484211b45029e19580730016035c0248da300b639ac96c80ff1cae223c72f4075831608fc6e740598016035c21a400b8016032c73581411cce01246d180591ca606fc13a4059819639ac0a08e670092368c27b81b88017032c73580491b46029c0728e5d0116032c735800b0282399c0348059023a396c16180491b464d3c02d807907a201d43ab80851cd211fc94a80d51cc60b8407581411cce0214734847f211901d60728e5d0116032c73581411cce01a402c807900ea101c94a80d51cc60b8407540758f2601246d1805b00b24d3c005811d1cb60b0c0a08e6708fe)) (q (ReplayFast.packedGroup 6 0xdca330c055250d197632792c725a515062a093ef173104061ca8bf9020118ee31d860b0c2e34f231dcb790bfa2dfa312c6d10d9a1b4c2f9934711d113a62b084e88c0f1aac3568ef9017e034c2519162842f085c6e29250899313245cb45eb8bd606240c38ef28bd700040c28e908bcf02247d245e58bca184c445861f16ed1796452914d170d0a3e1478e968bb701fc0428e868a8b151424083de88b710cc22d45d78daa174626284c30061145628a8b5e831739ec0c58e7d08a63d922e3c7290b6208f42d740738fde01ca2dfc00909063a722c9c04f0471163e74e84f5001115de24f86ae8ad30a0c8dd44a78116129a2b3c39506d911be237909c87fb012c1fe453780de27e40958a2e8a07353c6aa85f91a9114063938dd90e5113f636686d10bdd13ee37185650e35040e376810289eb120c22144d18aea14220adc15b1b71132e09c83890269130630f8613167d11be5de904c88d703649904469896a1162232c46515c2049c0928c4a88cb296c4fd812b14610d3e1c1834e88c736f41388ee88897161496d443986ee095a16ec1af05b908f607e823c8597070416540b3863e02ca1aec6d906b90cde0e4922c864b19344fa402b80560c9210cc33721ed050e07f821880c7018c0a144358546314a03ac6f700e9108e99585be882f021c8c74411860e41e2200c6f7206d0fee23b88c087cf120c79943d7830a3d5a1e5c64d1dc5019e0338f58879319445ee439b8de64a621c6c64d22dd0e2e03f9104871312d48d0437581e649a21a4c3a71bc50cfe2408c088527183c1494325802e0c9219bd3a7124d055e0ab8bd48663160c9f542fd8c26181a17cc479040d0bde39c83e885e303bc9cb42ed89be13b41e7829685d7014c87542dd81b62a6a165c2d322e105e60e7810f033605e2164c15b1d790ab62868c3723e10a463658d72804b009452984190822102c71e4025804a0a44212841d1c890a4682c842b1c710096012905a84f70b8c12d41038a52040c87a42798ca248a213ac6d30d962b2c2a390ba84d7160491842598aca444a12bcb270c2e319a126c2e51229092e0f085170b2d09262af897b2589091e92c836e848b157c869423f8abe4ae211ec47d00090806100845884670fd478e42218a4e16c2012c02520d1086623e938e841f1bdc28542078b5a428a100c5af1f6616c20fec0fb03fd077e36690e104b60b8c1b641d380aa137410041b19f363d2c0ac8e1082930b8c12e4103896a258c270805507f200b41eb83d10a0a142c0e98151066e3772080c395041e2b2a049c57d1595019600385ee808f47348ff401389120b9c0ea82330352022400981ad021e008410c80470db20194864809324f2437c08040938e4608cc0ea8093035101960238233035a075439181a900ca024e0bd914e80cb1b64385872305ce12242b58369047e484a023c02104321c8c11981a9035a043c0b580890caa158c0bd8367131e040c38886f7008e1b541ae84ad09d616dc24f80650c1e166444540658242019404985990292184c68a414980d2134c3f690770ff24efc29b8d2a812733c46868d2707d6132a034c3ef07da338a032cd2d19fa351c68b853707da47da009c233035226640bd8177035a263c37d80930026019403493010275040e391848923f6239c5e640938e4608cc0d4817b091206b41b4809323f62f34473864d24521b0c122409384322664391823303521bec0d681770636022411e870b008e1b5427c8092808f21a48f380470d461a9408040938e4608cc17381a9011226640bd817706d206b44c78219047a0c6c3858af301ae162c0c184eb09f612d42db8f9d01fe127c54991370c420884018803300a6040c19c8de9082e36b40498e0482071754195814903fa081c12381030362092471081df02b63b02081c10302e23e82124c1b102b23c7c3a29004848f38047ec84251fad081e049820722e6077c1488bf7084a3f72103cdff1f9210947e74093852a081c0498a5704f107f60fe80930e9a1d243c9879b048e45cc79e8278848f3cfc6eb82491e91052612381491cea39cc73c88351ced091e08181711d1505260d88247223a0522123c15902b636da110c2512542088211ec233035205ec4cc8489035a0da418d823d0b8a3774122c23f0c91090e0d881e2847f4bac221423d846606a40bd898f091206b41b481770e0e111c36c92a107ea0aec49291c5127a24bc49c903d1b1908ce2ad855f131d086639181d505ce122484f9295011248740d4932b0ab6453a021c1610085085e6e291cf1bb5084637885770d0e1c92107c3c30782376439342099c7a113c71d418b9cf63d6a0b8c17103162d32101c05504034bac1fd41fd811e2a1c79f82991e9d077e04789ab12e506e60478291182906de05f93e683170fac987417187de4c3a0a5c65718710516336839a828703d49ad41418de21ca209bc4770885047e236858f0acd047623692aa823306a402681a68213159498585368207040c0848df104c23e62084c26b04be37ba081cf8d1bda09947c540eb83aa43da074c64f05060aea065c0cb116603942c8939481cb3f441348e0c819722bc13782631c32164470b40bb872a2bd205ac66d0e4d02ce90489cf071e04549898354816319348b78c270a1a4e1a055c66b1dc1029e32883070d6501e6338920e80eb171c55440738d6e) (ReplayFast.packedGroup 6 0x24bc33587990d59019e033884702fa02c218ec01d1d5619dc06a839903da4aa2148cbed063901c60038719014e0a441a2831b071e273c4239081069e15ac279824500e10d3e49d80230683491c1a043458e32001c14880a7068a1c6400380a706360e3c581834d8c2615021a5c0bd018216221a2c31b071e0044038434186360e3c038431d803a3aac33b8839071e4aa2038d209139e496403842918c9a19ac355420f87420e8c06a40758e161aca032cb2d06ee2d1201dc79d0d55002e15b85930571001e00584b50db20e2437c871900ca1954339803b09ae158c00385e90a1e0d1405740078e32002c0328655071219cc01d84d70ac61bf41b18075163e0e0c25a86f9003a10041a6834b000e2f0c27b88b90ac2224a03ac5270521019638c80650d6a00ea032c719001601d44d886fd003a0d8c0328253069e23a418e8345080a0d04278820e868312d426090270682158409984e70cc201440d682f90bce03ec358434f8dfa0d8c38c800b00ea26c41c486f908d2158c107862f09e60d3a234c719001601d44d88065096a1b6437c85070a12143c1a3873703f611a446745e3a6ee1112284c6d90bc633ba283c3cf0a09019625a86f90be213f4303850706a214240a6806489f31b3c27c85ec917307ec7d784698c3e226201dc61f0075002e00586fd0a5e11a228cc90d17d50d061bd837727c100ee3098b7a8017130438c83410caa1cb41c4800b0ac6135c28c400b88d21bf41b184c1068219541c486f90e32269c2f489390a1e00ec00588b8927313041c4834108d21bf41b189a709de0d141fa861f02e224e405749a78caa1be438c88b9163e0e0c1a5834d09ee2f0a45cc72d0a330ddc4d343418e320fd4234872d09821bf400e83630a0e094c30f817112720d042b8857509e2168481f86b12086466420a8e2a8683141c37c8519068e0d0445c88d98d9e178c287451987ea187c0b88c0b06ee2cb2283c6f90be213f427b835088d30e241fa86fd06c6411430f81708713141c1c4851f13550e2628885190db212d49ed8251871211a2107c075096a00741b1860704a2083c20285e311261c3c2ac821918821aaa449c6d909c6216a128c25100ea12d400e814d068e00c487b84e30e1e156484486aa8c0f17c427e889280cb101425a801d052e21a403280d509c61c3c4da83090c0d138e8c884e280cb02fc03291f10d61141e1bb84c0852319dc33a801d11b203540a784d10a0e17a414848d991b2127c9b08edc8a33187c309851916b51b7636e8565218126d638786ac93630e24293846987f211a24d5c61318b5269e3098c6c9347075406a49838862236a38cc6fd0bc90b6e1c783c2848f091c1aa40658df20b6416d80648d13122438c46878d121a1c06a497b86f60dfc611497387320352445c4bf111522e667793dc8d030dfc12b467f9dc219fc34087d9117203521aec5c506b9080625a855d040124f6293846884034cd42938200849307cc9958249047d24c633f868101a924be33f937508fe4982493c31b039e0dba483c31b0ca209e41b6836f1b4e4c4c92c83548e6f09e436c85610e6d23f633686aa91df3dac39348d59032209461c48c18e1e0af22e3c5c70e4907de06080d103ed22ce9cf839517f222ac0d488af82e621122c2c58501a922ae1ca82b105564e7c0ca837088a70ef4280444d9156114c227844d1d69114e82084531d6d08261048931089a114c6d948ab9d72413c2289042913f0d7c89c488f83a2143a3a3d0f924b5085e1ca8bf9145a0e6c10b473b8ade1d1a051c0f10145129e008873a8043008425345e78042179a2ebc0210bad174601085d08203008408045c78042171a175c02105d514060108500847b008411e424980420922023c021008d0126010804890d30084434488b80422f22444c021219501e60108078842f008410b4881804244a2437c02121d1007e010801e800b0084002486780422b4a38cc0210e31216e0108bb290b30084444485780423b3a42ac021235d213e0109264909700847924845804238b241cc0211bf520de0108fb4906b00847f048118042376a404c0211ff520160108c448fbb008442c47d9804223f23ebc02110950c76010831c8fab00845dc47d38042304a3e8c02122ad1f3e01091968f87008497347bf804227723d6c02123291ea6010926a8f43008495d479f8042427a3cec02124291e6e01091a28f33008486447978042428206ac02101a900c601080308f2b008483947578cda0a0c3ab87248f1f157c39788e703d517d62b785f48ef3008437485730a561de23c5c75d1d391d5e912875707951dee3a4877b0d551df6010864d0cda1aac3a49223262a190c90a86c901691dee01086f526e24854392453588660fc425793690a2244f43f987ed10561fe4314931f0a691de62e391228eef1bc44d3476f85063fcc004476d9dae236a3b5c6d311b51d9636a875d804247323acc5570b6119f633e8ee08eaf172c81547498c9a3cba3a3cacb0d821b2c1ca81410e561fa45d285571362153209fc6f3027e242c9ae462d804218b4949827f0ba11d1633e93648e87070c0c981f68e7f0ce4870462784a2189a104c2091b5d1ce699393908e6f239c00847339ad61c4232dc65b188d1c8e2ac92d68d4714c4221448f891e0eda34ec4dd152519c62ae85ae8cd307bc4e246678512))) (q (q (ReplayFast.packedGroup 6 0x2a646304b9799a20ddc6394b9598aa32ca5c7ccd906ee31ea5a7ccff07e2346254ac3ed1529299e10e8a6693370c6c1d292a4845b08b45e3431181fe035424e831090d30c6c434400593ea192424180048d1309fc81242ef871e0bba006c5c50019186e4cd837d0c35087e0bb837282470e5410f812315961a2439348af915e15a24c1c02f20cd212e31187d8859b260c1664805909620123eec7dd06e52d16141862290970a244254a5586be00e24b0c931052d134e1f884d2916729241f58a548eef0e543bb45078172141a1cfc70f11650c0e3be87490cda1934181830b0d5622041cf872723721b344b090ba95c30a0c8bf87e88c3f1bcc30f481b8ab6206a544c64f04ee03a46808087013622bc3ec85bf0da21d740bb92d2925f0a0c4978ae11512005c00d87230b1e1b449e792d2967f48a4152c38f054a273a457c2830ede0dc47528483115d2c9e1af83c68c37184c586861b17f92c7e28f906e960f0df45834b0b86be0f0257fc43f004518be3cc862e8b6316c42db49cd8772273257ec55d0a4e16da57bcb6d092a2d3a579c02326192ba607b82bc81271bcc04945798af20352570c92f00a203a256fc1cf01a92b4e57383b906d90396072826f04c6386217bc1bf05ed2b3604c92b48aef15dc06a4ac38c222bf255bca630866293a55ac4df26f2191a559c47d08f61caa152c2a522a92abe5488b5301222c4a3abccf31a5210cc6a143cb85060f2c3ab4685a14a490a341c6850d060352554cdbb078926f65a9861119f508ee328823a873b0e74711484d9a120fc4676425da75637820a4c25d029226f2364c3f110990f2e36483ca954b343c28b8d32953747bc1ea85ce951324bc02680e8950f32e47748df102aa3cc24dcc1591d99183630689b903c22ba24dcca410c1a2b3222cc55d08b2138c8c4490f9216243c0e8836e82f32fec0bc890e875b19549ac420986da232c1d6418b937208240aa818a83bb07744fd4a7394e638d420d905294e7109c2068e368c6717343ae8633011627d2207cdf3081e3ea2220c17b0ab6130c22085528d27071c86e468b81a64f0a1f1c6cb0d920f8a31ec0bf01821a4a319c68b0eba18f431980c5150d299e88882b69383270468783eb07de33ca4e0c3ed07de33922fdca7714e617e453745038bf6140a306c1db03b2330a0eeca6703ba2902207c40f1f5518064e08df28bf717ec300860d1a7d223e36686d303aa223a543c5cb13ea429c34949e187e2296a2bad2390a150946293893d07a20942201c4030c4915c62ba85710f31061e69d8da5081e3a0c0008a87030e3b6a445cc25111600c24dcc9b913c23c62543ceed081e3bba53dca7b0922125c5a84a7b96de124c5a54a598ac20fd252bcbed10750036335800d184d28a65148e1094a70b64188415da03605747a54a2f88fa17c2514d015082a406250dc4a1013927d63228647011a1d724f7d15f251e0f124f6d093226527064e08fac93bb402c207900c93af02fc06781f8938b0a5470f41e581c207922d8c47b0b61270e6108e2f1fee102471549c188423ea23b9d077176d166e2cd877302d121a693b886910b526f617287268d731ae426949b58ab605ec81849ab8116021c15d49a7a1f2384211dc23b0f5a48d406a42cda51218a493a82cd22cd206e015881a92f70ddc5944941a33a43e403b8b94927327bc56148c386f629f23a8c37f0ea114de1be8a1c8453230c43d8229171d01be29b806f14b116162c38584836f06dc3d44927813203523e8c0d30fa1236619b8f168c770e8c493462d8d92236227cc6f709f10d3673f862c85fb0bf431d4201869a0802313c5c90c4d112e2ad92d4866f1bcc225402d81fa0cda015c02d0055176e04085da906b0da491e480997f220220f3c0e103cd1f4606388348693033c1a441bb83764082211c4230fa106e617481b8823f06d408f40e781ce45b2497c64f23b5212e5fc884a92570dec4f68aae91d70f541fb48e987de4afa1a1c02d08060d0a3e1c3a9074e1f0a39aca2919610c7618e90650e691ee63ec915487ff1ee41ff48cf811e117a2fdcd470bf6353245cc9d72512270a0a0c3950281224e07981668f9f076c2cd477b92f64d04563471988fa1a4217dc3b305f51bf602981a485431eb415088ca8aa3008c2a846258d8e189235ac3a9239d19de257892a87030e0453d837d14f90e061bf838115fd0d0e25f83428cc3443422e4217860e085a0b3c167056d18be3ec83c489af135c5a1461f86be04022c9c35f258908062ba8200841b15743289240813b02741064515848a2acc63144c186fe29fa11ec5930dfa184c2f280070dfa0d7c11e85150981181e0f980108b27187c3098b0d06fa2c8a28ac61f12811426591837f1511141e4228d7489af03cc15c43ab875619ec9b844d1922e2ca2234c51516dd0e8606780bd06210e66594838986fe2a3a1a7c2530d210d3625a852709a10b560ea858885170a2c16a8f92868b2cf41bb8b20868346c4011416782ce0ae211ed057003a3aac053823d007104468638110863b0ddc39a42918c9a19b43bd417da18e2a92058c47b0d5501c600b80a0800f001c17e4067896a143a003c0070df21c64038831b071e48244e780b1093e127418e806711d60d540a784010f9e4fcc8aa8340816301c400387190df20a445f680b100220d32058c01d0c9a) (ReplayFast.packedGroup 6 0x58c80d835385f211ca0fcc423203206c47cd80ed21f238441a981f90b5a406c0ae81630bba3c321a9d0f91c2206c47cd81c51e9605541a98f0c8bbb01348b445d58bba406a211c5d5202603b403d8e11084610ac80d442381da1754809807b0916108c7a585dd89ee28a2211c0ed0baa404c03d8e1102aa108a2ecc0ed0baa404c03d842d1c2117560768421233a38422bbc4f7202906c60d8849b1c2112ae87c8ea2893703b48ce442989ee4d420d8c06b03ae06c2109c213047110562108e10853740549be84151c2103b614d901901da10a480d40ed853640640608d8b095610b420f8e11202603dc07680f507a213c48048ea31f36101c27b84ed203a1a7c2c881b51e96017424d82c5058e0b04808901f200e0d94922449b85364064233807f01ae126c9e0844f0a62143480b44ab853611ae80c8a2908c34054204937d20250a6e07f80f301f240247518e1108c20a6c138846a853703e470880fd1f3603cc75180ff201210bc80d829b1e1a12ac2bb85b5884e404a2bbc4dd07a20fda255c1d326a111ce20d901485371d043a5829b1395118607c8e1101fa3e6c0d8c165203606c40af8f0d09ee043434e93508847074c786433f82f61972092ca83163a0494502413d931e0cfc32340b3972e31cc25580b3072a108c09e865113a6029c755847d0fb22d145e640b3884604f40598a5482cf09f415c40cd8c9e0a0c752876f22fe0334241863d212a059a09ecd3d027a352a21fc5d30fea1ae21c3c64b1a5d04f63088b7e81df1ea41e440b396fe02cc6a586111a7902ce1c7869718e602cc9548386816731cc1c3838f139e352c98982ef077e482437d80b316fe31cc21f8651120e344493d80ef254246b443940ef857a03bc09e87310e6510fe1158d3c884731cc1c3c37d18090c9637386e3193d0b2e11e82ca85a70dfc57842cb8ce216bc2af82cb13820fd492585af0abe19c42da81f5027211948ce8f1b1e3a10ac6e342cb8b5e1c3c2da86b30e061c2437791aa823b1d3c1be89ca812b0f34228811d0f9a0252144c47b13450a1e143841b082637e2143cfbb085a37da009c79f010e004a0dec05f0021007e00f84890b65051667b8cfb0cb233fa02fc23d11160c944e7828724120e3c326805f0c7e0c6c0a283870596190495382350d2e0a2446683af0f6e0b4c0de8ddd0272119478442d39b0a1c442a1925907be143496641bd8c420cac16981bc870f305c5fd875f0f3215da169c2d308ea460438a8be0837b0b4c310832b1b121c442a192591e8e06f41c387c50f8e108c239850d1ff1108e169831b0cc617545e88762864b0b2c02f920901a211fc240843f18c10b2e4e7805f0c7e1904953888b046a193434b828705120c6c60b9209071e233431083af065605cc1688461064a11fc2408477047a24ec3db84230bba0b2c80190010bb23e5a2eecf8f1fda3fac2ecc59114310b2e16985d910661f041c382cb03663e522ecc2d30cca198c38a85d51ff22f442ee8fd088474c140cb8d830e210b4644482cf83de035202fc88b0636305c904838f18ee05cc02f866f00f21e64516405f939e0a2418d888b071a2f441c78c770c9a48249538235119a18841d7832b0c861b0c388823d033a066c21181970f6e11841688fd31ffe3fbc74f8f9700be0b3c0428b7285a3118434b83af16fa1ef47e38e991f1e017c168807f01b631e47f681b50eb6201c2ec86628f7b1a5c1d782d30f7a0e1c16581b31f2a31e672186aa8f7b0b4c23087bd0f8a1d2c3e386650cc61c542ec8fcb1d2a3f447c5853d1c86113c7e64b7d9e023c1477d80011dca0b4c042805f16e706cc06d925c8f6f1edc5be42ef8df60bba445c8cd0bc91ede4458b730f6e2e7a63bd2a7119a2b6e11e840291c71a541c0488b96f22dcc5ff440395b6238a014c0290806222a633c36903510c4e295831282071584081458f8c9a0a0c18384110ad2002c6d88983009e085485f80470b7e4e221ffc9830b1d0cbe37283ff065d318692c90752599315692c938298a70d643778362989f313c13882671c29313e713826920190b961729127015e0cd4312425f8586097c9cc4c47835a06a408790de90f713240f08229845221ec6118227177531168ce90b7017a005c0a8486991ca21a261cc64d0d592f6e622840d084e37da570c395115e2b8254bd2d30da200223acc3f11312088c0538eab08220f24245865504e6023c61c92cb08bd15ae0bd939d0d8e0dca189c56b0eb1056e0e381c91e99033e067831282af2f6c54b815b02ae05846e8415b952e056c6de4313817a0c4a187c2af061d31167db841b1be93106870869490ab1a9c42a4a8b8bfa2a2a61fd3772145308632890f9233a0c2415e4bdd835a2f740d541fd83fa033c6104c25987e0dba221c2f50885308607d8312982743e4574919c981702fc90f402d805a16ac2e34c0984f6414486c4a87950e21cc462827104ce054c6ea4bf79de637e40aa8f3897e7050c42a431f863e433241fc83f078d1ade93f8a22899f1adc2674be78f520af25e8d31317a20db25eac56521ca436a436cbd510d92f760e181fc97ab438c86d49378b2a24dc32c4bc9984607845154ac38c9a01e43554a9195862a425e3cb8b0bfe353a5dcc4af0211284e11592de845b08b44fe822b14252ede292852f138208ca5d9c3f501392e962e5846e9533)) (q (ReplayFast.packedGroup 6 0xd214dc5c3264900e68a58c20806b00e413d803484d72c8430b8c5a848f0cd417642438cda33ac1e5422d874a0c6c56892550c6908869ce876d02f6112c47f8370815302a405941678602059a105c38f02b9081e094873911a507e618384d7014d04fe11e813f03f21cec92541f9a65a155c3bc413f827e08442b787450be904fe2b793e3027d078e11e8464836f06540db413f8ade155c09f41cb92722a9a0e2c22b16d10706341878a837f0dfc4fd41bb86fa288a0d8c37f031106be1bb8188831b1ba49f183a5063613cc1aa418993fe185c5154185956e29d20b7c55d0441057618d8246826f288c1be8a30825f16ac2cf82ca825b0e4c1e2411f971a2dec600822718d904763db8d8280c308b4030411589e64932083c65102f6156c6e486350e421b1c486826b1fea2c0c3e18999159a1aba082c76b06e503b62bd891c81cf319c15c40e192623b82007c1a9023203cc00740dba1f2311a06cc27d07220dc205bc04d021e066409a40a9848200d2050c09b0571027e8a58c12812b341c30b8b5880f7156c19f4061943a28ac1138a0a80bb186c3f5405584b61bc49b7404586fa2caa021c3c714a60f0a01ec6df064900d624d8e11007a00d47cd85d9203210bc17c901a807b11ac8a4803c80832ec40c0403d88e6384201bc5a5175900d60208035007a3a8c01b901300a24622020c03501cd00de01a803d1d4604dc80c4035808200d480980db008a405c02a8f0d006e3a8c228853d0e9a1d2c3b480610142405201bc035006e43e49a84037808200dc022901701b611b40da808509ee02847a590a900ba010c05b400f801e45f2030c037008a405c06d846d036a021403080d90ea9010e07089a68083011480b80352026036c02a8f0d01da406c2128e1100823dd404481150396102c80a847901aa302c80d80352026011480b80551e1a036c0208f75084a384408a80430a6249640eb87468087406c022901701b600d4809846d084a38441e680ed1b16047c401840b0fb610dc80a845108f247c425280951d45010608381850a66010c76983d6806f00d401b8f4b00f610a40208e1080f700dc7a5807b01da0b1416082c72022401c80f808b23a500de01b8e11013e12aa01bc5b5006b036c02a8f0d006a04740968f4b020a12343b387690ec21e240ae80a90592090c80d858b21f6384401b812f098e4ec4297415d81b604b47a580551e1a0414022901708da06d40428035224a082c0709009249e3842096d0fb1c2210bc20d85772035047602a8f0d030606341ba8ea2822b0154786901b099a011480b80351e96041408e40db81b6406c2178e11022a036c80d842f1c2207e406d901b085e384480e840b202a43e475184ff013e3d2a08ec4ab08a221d208ac03d0955036e80e84f101b6039e01e84ab1451037e42980e70f4d036e80e80ed1e7500f602a8f0d031a00f206cc0db01c2269c751409590fa1cbc6704045893601140d8901280f7467c8044045808a406c24d8e1100f610ac80c407b9c22015402090850ada0fd2020d01b084a404a01ed019007a406c020841d2025010601e901b203203b42158094807b406403d846100aa3c3401e803509e213dc80e8f4b014204143b3874b0ec201040979013098e012c8bd407ba0323844210901301be28a403d84f1202e4074956874d0ed2028602a8f0d006a13dc7d38f4a808b01ec14d901908ee01141038f9a80f703b403d80a1012901ee076901d022a01ec06c411587a611fc02a80ed0a1a14c42a1811520324dec251411580aa3c3401a80ed0916119c08e8f4b05ee12642c88491022a3e6c751819524d1047602a84f705de258c1fe411580fe0154786803501da04140df912507d20afc3b385e70e9614f47cd40d99c220284286886b07e9028607684f1203610ac80c90850a9230dc5d6409f80aa3c34082818d007a00d4246876721521d8408e812c808b405423b80ed1b16027c2398e111ea61294251901d01b23a8c02280a10e5e21f204fd01503ae01547868f75020e06140d7809f02ba1e1c3ba816f022a4d420aec1d7202a027c70880e100aa3c347ba81af030a11dc01a80ed03c6162c251409f9eea11dc02a80ed1ea6128c80e85a703123a8c02281a7013d0456298908481b311dc2c5808d01da06ec7cd85ad0bce0afc06c81c1037e40447a58115041e471a06cd01b00fe01540ae80d91c22102c80983d3210a15b41fe415d88e201840ae93c0837701fc238806100aa3c3401a80ed036a036c0c691e903c60afc3c488810ed2072c1f48f4a83130154786858b006a06240dd901b0b5a3e6c88d82dc83770154786810708e206ec0aec531210a102c809405582ba38440e2901300aa0d4c0e9901a86a7462420c901485df4064708842b0ba905760e2901301da05720fcd0fb2025071607691170363109c7084163891203520aec055212d04de87c8414821b08f4059409580f6384201ac0ed03623e6c2119019093638441a9901b02ba058c0e28f0d23a21bec01a81ff21de149425a87d1214500d60d88f9b084640641a9849b1c22057480d81631e1a474437d80ed021a132c22c818305de30dc2d2901d1eea07e4751803501b24bac5499013012a04dc80b44598b4a12d422c850485df0bbc3a1435383623e6c211901909360d4c70841f983623e6c0fc819f1e1a108c80c90f91c22) (q (ReplayFast.packedGroup 6 0x157438780af0262094c8a590a50472005405280671d56286a052c09d04321282033c55d0ac20bdc1b184e50ab2012c8a5831b0df60294033834718a90296279834b13860a2494b404d8db21bec02584b5214a20bc11c404b85ee0c6c25a86d9009a0294025811522ea1c8c37d81330415045602580a505ee0c6c25a86d9022a04ce0578eab0bc90456052804b05ee10041fc805107921792025c2f7009619442f2404b85ee013425a8135014a0c6c026933505ee12d436c92410ac2136493b81fb047a0fe40ee804b06c63ebc2178df2814b0c6c026933505ee005c37d84b50db204cc328814d22ea1c8c11e8ddd02fa0f2c08a801b07ba2fb44f680a5030248240ee8bda829b0c6c00b86fb0db22a6c6ee4135a2ea0f4a099c04d266a128408ac04d0636005c37d84b50db2377454d917509ce045438792390795045618d8ddd009a005c37d84b50db245d4273809d0e1e029400d83ca809b04cc0268651096a0c6c36c92771362128475f811500ee0272099c04d05ee194430441158db212d437d8017063601346ee8131022a0aac05b8372826348e487983cf0b9d045625a86fb002e0c6c17b804d1bba094438786d924723afc27084f7022a3b441aa81310b92087420382b501a603044e6873c82630e3c1cf813107a5045636c9239003204cc2e7823d079e0d541c7924a809b0bdc18d80170df612d436c804d022a006400d90350b9e04d41e78ed106aa0e3c1b14115822a05344d580310262043c17b83d4829b013418d8ddd022a1b642e4906b08dd04d602686fb096a1b64835850a822b0c6c02686fb0db241ac16e404d86361bec36c83cd245224f40a7814d13560bdc08a90b1026a013415e919305b608f40ee817e822b0c6c6ee814d002e1bec25a86d9067a44240ae836d0ab226b408a821d09ee0bd455e88650be10f5690483d3847a492a1e6c3d51d7d0f2e2e786850032299a17bc5290df61c0a0bfc601081e302c52b413d8c8a13d432440a5a1f22ba484b40178636193c37d84b51bba0d742e685cb02fe4cd40528c1725a6266c1418eb311962ad400b8031027a42f200bc01700ae31d48ba8180814b02940bf84b505ee45d449742f78db2136481940a582fe12d4052856d05ee496496942f785ee37721cfc03117e204d2175c26b031224ac0ed8aa682ff1bec6ee85cb0c9e12d436c8c1725a60a0c08780b705d60aea09ec64f096a1b6460b92d3050604f40bd817f0e461d9402b892e83bb18340ee426184c23fc21ccc68900210e260f483c486871bdc1a141638392058a1bac26320fd0d4e6e082631b7d0cfe34d8020844f08ac1138bca866f06241158a48864b122c5ea431384560fc419487b10f66207c21f431184561632166c37d143d027e4a0870f013d09ee13d8aa880e3242c88c815100e20692162cdb1254108be7ef8263201d089619b92e084430884131826d1f3108867c682671f15085e79a8df502aa3bb2100c9dd1c1d04160bd810483ef4e9463541b7836e06540fb412f8b5204ba0abc58f206504960928127025229f205dc18906ee0dfc1be8a0113d227f410080bb1412280c0ab87370ca2085c8168a05142227c4503415782ae282a100c18906fe27a42af837d13fa282c05d92f102af183c01040bb847a283a010cb29071213441178221165223c41ca802101764bac1be88051622014c54440bb8402008459486d70ac240cc1124021840208bc1ca90d911e202ec3748acb0442055c00881230642499c1629229073e22ac0f781e90a02008415a42c5844208bc10088f102ae0044374812316ee1b4c5c08acb16a22d7c97585352362236c5b3422f96ee08bc3098b86845f2ca41178325166508be117810316bd08be5948b89044204840ab837716820df458886e506322ddc5a88b6f11da0fc4506851709aa1fcc3fb87f510561ed49c88223045e2a245c085bd0d7e0b1425684b109660b345b3422189a20c4c5998221073215846078963170e14441884325919a245a189c221073215846078007170d0886594891704422e1c189800716650c4e0ab8221170e11a4594837f151e0c461888b8902ae1b8437f885110262dbc5a88a7b163e1b742b1891d16cd0c460ab86e10dfe21444098b6f0de62d440b68b1e84432d7c0ab8b6f0a262ca450681290442075c0ed8a8f06222e249d68b6714f62f52110c22107320c465af8b2902ae2dbc1bb8b41127e420c2b18b5125922d9a110c311141a2d7c594812902ae2dbc28986d711e22e244368b6712f62d041cc81ef044224742bd87d886230c445c4815716de2d7c2898b29141a04a44368b67275a0e62188cb2911e20ddc5a0837d16220e5405d82f9a73e473c42241b7838606da17bc5c517490bbe2408afe806f03f401b42ed8c9a23f216ec4bf0ae90b2e2918aa48593171431940bd817a141a0abc15709a10a160f9838f139e482402f8b3f22aa2b9c142817306222bf20abc15704032e1c3098b7682af14ac8778a0d16660e6419581f30abe080463181a721f2242c619915d02ad0806195812104022d7c1658b87059214743fa90db0b822d9a165c1210abe07cc29585b7062608fc23d8b670ac647b4257800f0a3605ac1f942018a4e0804124911906be1bb41289300859321445c3851d09750b16257933f18bd0b068cf8a2d23390afe6d88180848306742b440358482) (ReplayFast.packedGroup 6 0x228c1be837f144627ec14186230bf601fe141867e806b06240dd80bb035e2904055805f016628dc1af803480fb4db4994404f98762ae40488b9e809b0eec0fd4003847a000a009c6350a7e4f8a001c00300260134458837f123d013600183770265000e00189450026000c1bb89688007004c0a68002800b04a404a4003800600141bc878111f100160018781123d000e08180050dae013c00186e91722348c221828301020d9c1c54003809e013408180050dae01fc041807d010a000c068838b1d5a0d9c0ae8447088615a4377882682bb001403f8001010611dc9bb8ea9035a3a242c88561012a2244094826a81a30da414181a526ee111a042c0050206013c03e93ff010303a4752922b07fd01f6040807f01064bdc3af82831d01013e002807f009a0004081808501063a9c2ed836905063aec0ae804f26ee3a3c0ce807d1d8e03441d8887e80fb021403f87151d9211f4761859107622572027c00500fe02142ed80831d4e0da475d81730506040c03e8589009e3b1c97887ad033a065c7588e8f0766256c2b2895c82bb176c36b8081010a01fc0418f4d21b2158c32a81750e22065c74780d1111a220c29d889c81a3021403f815302c239f42798ec4809f01fc04280831d4e3cdc2c48ec91d8e1c540ee89e2809b013400285db0336013a026c103000a05740688481177e03a421e80530099057622380e90096499a081c0050ab605ec03d81a926ee040c03e844b02f6176c0ba92eb2362156c0bd81a90896250c2a792a10da60af43df836e800b01f436b815d000a07040c8817c8383026404d855b06624e741a682ab0b020dc41d380d4832301f404d809903821b5c04080850106348c7bb82ab245244c40c841c1a5a60a0c1918371075207020c8c081010a020c6918f771ede0a8c7be83b512ae256c4ac853512c900160ae8081010a00143288279205a06740c8897712ea255c4b892c30aca1ffc400882b10c64a244d4897d12960c6c969419182fa0204042807f0322265c04a927307e2359a0c8c19112b60ddc49641918102021403f92c30aca1ffc40087e51056218c22e928907e225644c689a925a60c6c4a6417d92be0ddc499400582ba05f40c8800503bb020404289bb134a261494881030fbe41544ca400582ba05f40c88099013600144ae837704d5001603e808101060774969864f152e0a0c368832307f627d47bc8371000a1e7c7b485911ef5077604281dd12e227444be4191810202144d9896713c6267c96185650ffe200441588631352254c18d92d3117105f60ae820b02fa259c4bf89e3092206441c183852706254a0c8c55b0322026404d8081010a020c7c48f791f020b7c1a6848103aa21620bec09b02f906461fd91bc82fb156c03e807b069a00ac8188563002e130c5ce819112ae25940be896c832306440428083042a25f44a586e5070a3ef210ad29102fa1f7c84c89508417156c0ae809b010a020c4ae89b31376082c03d834d206226bc2a28657259e2e74415894f10c24bd2105c07d0aa61314261801683bb0204042807f250205f43ef8be9133906c61648008833b25b40c8c377129105760ce804f8dae05d43884013809e004c0a6804f0026210c288815d03220a7c0c488ad23da049c2ab92c11259064642185110dae05d4512819110e24f2c446419182524b041bf88ba82bb013c00988430a5a4f34494414d82ea044a009c01302ba231a009c04f00fa05340ee801313b22124361817f8b7e039e32782831095004e0ee814d0706013c2af81f3010a020c1ca8393071e0e444f289550dca3ef44ef8dc90ca20c1c36380e70fae02649af80130d5d05364a2804f03e605fc95489df11e618444e3404f809e05340c888a1009e05340c889a1128a082c0d88990841704a428b92c0836305340278191128a0dfc46380af02fd06460c881b1010a020410585392586158c42185290dda2b2c4ca420b9086021403f87ff0fca14a4951896e836306c449188430a22021404083eb218506c6042808124e61ff43f888430a22430c8d383eb110506464218511125a22342948987025225c4042807f0429053602789b7132e210c288852904d6025444881292581013e027814d0dae06c40ba939d10e1053642185110dae020403f820b02ea4e740a6821d03b6049c0c8877f0fe240ec1bf83eb12450876042807f115a22d4094821589220fac26a910d08ad05360a6826a84171b5c10581751b4d082e494817506fe4e7445b4125824a02ea027c04f13b20574463855b136e024c0408085002205ec06c86690416277c6e485510d8e35e45fd848110b1082e4f2817d1301013e4a2815d118e01f4220817b06fa24641418a8925a60e2c02787d483bb25140bfc37d123105f6042807f010643b4940415d86fe25120a6c37f117904f61c482d0826b0e5c4b9413386f622b2062c08b011a031406388d68263012c11c40af820602ba08ac25d17ed005643b823d002a02be13c85e4802b00541af924b014b1bcc0804067a2d60af2025c02f0c9e1734025404d8c9e08e410a804b850204f200bc0310faa47f200ac6d9096a1bec00b831b009600544c18684802b012c17b86fb096a0054026805700a631d48ba820b000e492a026c4b50db21bec8f9804a802b12d418d86d924ee012c76c84b50df6005c025831b0db2377402685610f76))))) (q (q (q (ReplayFast.packedGroup 6 0x307c00380af15ad038e0678b3b1476307c0cc851b062232d2067c37718a20ddc51940c982c603a204bc0030e0d01ae11e806a80eb000c0ab406b98ae34a40e28d2900d6183c695406b800634a43f08c57000e1cbc13c8d211a0a06fc2c6800a80c30e3c00892c522aa181c18d89cf24122b4c21a8177050a20f202dc1e92579001e003837f18a2001c1bf8a32800f2ab40038ae5108614445718a85045627cc43b858d15b1001e57186151509000e003823d0006018438686d70db21c2c8a590f901b60af4232820b0429001e3e48003800610bc003400380ea358c00186d90dae01ac6af88fb1aba102402d8d6080eb1b6404b842700d60fd46ce406b89e2000a02dc5a10a5d000e003800311f610bc06740038db20fd403a81e502ca001c10e84270dae1b64297806b000611d42368da11b36137c33593d6800703246bf806b09ee35c40ac849d093e01846c7805b0d2e1c3436b86c501c6368400e82710006365c17380d5039a153c6bb82ad1b3614cc005861314c1038e27b8d7102b2162c0da80611b1e038c02d86d7058e06443c285a3029d059600386d9084e0592105c6d9027107964b5800682cb0fd46cf40078dae1b641fa8d5d1ab62704003835e812f1b641fa809680eb08740308074829f06d40f2411d94f204a468b406b80d6025a067c4271b39025e06780971abd033e206841b1ab9018603080cf023a1b040b2814f04161b0c2f98405003a1e6410e4165823a033c030820b0d821b1c1a883b921010476067811d067a01841df86d7000e002c10e890d046a1edc6bd8d6d02b2054c6ac8add1ad5047606786d7000e047448685e4823b1b5c11a811c819f087448682350dae033c36b835e80c301840b2890d0439059636b835b046a033e1088d8280c3018428c80ce80c31b0436386d700c20b6416b8a2680c3087448689f71df243541869199046a1c3436b8363124224946be822902ca018210ec6d70bc908563db8d6a842308f43db416582b205940f08d6f1b2a132427985b284171b5c17e407d80fa42420eec56503b907d641481e7895e20720eec4af205d044e089801082c7026404d8eb30636083c96985bf02ee1d72073c0e70b8a16fa0adc3210ccd03363d686511222219a05ac55f2685010600a939e806f00442014015872a2fe400a813f03e607d43798acb0e4e0d240b14015816a00dc00a8040806f00dc11e80cd027211945db40cd816a0e545fc86f308a6010406680378dd22b2c42180370f9214a442186e9159613c45d940b58eee02d2099cc1502660a3c75740b5816a0c0c30440b58dd2056c466839517f2302439380b508a61a0c04080f503de08d4471414d814e0c1c7558651026e0e54404939f029a02b205ec211073a0e540a08bf9017a15e20e0c6b311260ae2068c0d1039e1e5a01dc6ad0e4e00ec39241bf8a3e144c68241bb86be20fa0dccbed226506be1bb8198833b17141c68c270cd61b5c8ea934b11ee3d8c12390e083332ce430b8cae832b02c406a88110d5a0b6439340b18cf202c491840df892e09aa049c0a710723aaa020c6f3127e2b541ca809300220d242c381810d420102001c00301bd0646001875281f70f041e183a101f646320c2c6f918ba0d3c2f6417d87e208ac18986bb0d7a174c94284d282eb1ba436b822482df1b5c9b390f70ce613e48f140eb81d64d9a0b0c841161105761cd87ac829b48fc9cf41378cf60c043564123857e4822066cb0b0dea0c6c0914081872a020433e80cc826730540dc82951fb5040e1ec83e10bed034623d8ade810b0e4c0b9812d034e06a497c8370806b0fdc2264033938200cc0f58d0f19e61d5c5ff8d29227a1fcc3f687e50ff21154917848b0ac624ec1bc8ccc806700cc28880350107157c303932b048a08fc2d88571093e1ee201ac51b2095002e0c4800b06fa0dfc51180af13f5002e0c481bf001610c401a8185097a236a005c00b04e6296c01a8a75031202ec5379275045620a440a8f9e801704dc53781af1482062405d837f13f6273c1af800b0c2229da005c65108220c1c82b800b0572065485f4033949e29bc1f6803302f630dc019c033006a29d453785bd035e29040f9855f149e061404181a9011e31bc05786b6810700d40c28a630066021453781af148207cc527808314ea05ac0cc80d10ffa1ffc40a87e510564ba460e86290d6e1a641e48a7681a300d40c28a630a72158c0b74033810a048453781af148207cc2af8a4f006a29d452d83f10066023c0d4816b01a2298c62f90d721a103460d78a4103e6157c019808f02f606a2019c08525d60fdc5378a4f14b60fc409081af148207cc0c180830b1600d40c480d100564d5c86f813b1d1636bc74d80330456079a068ca4f006a298c0c2866118bd02165378085035e29042af81f3034e05ac631808f149e00d453a93ad14c6061404880af14b502461f88d6721a102160d78a4103e6318c047803514ea29bc2de8a4f0d6e4eb40f581850a2231bc28a84e913c1020e0c481bf010620643fc8a4f010a048411a81af148200d453a855f03e6318c0d393ad056605ac531922921a2296a042c235044606bc52081890106208c3da837f13f607cc6859391146d020e537803514ea088c97483ed149d02061ca8ae105061fa4752809906e2073c3414035831200d432781ba806b00d40d78a410312) (ReplayFast.packedGroup 6 0x3be07781bb80720f4a077c1bb01de07b439b820c846708f41a3420d87420fd4821842d1c5507fe159837705b507b607781c7007243720ddc0ef038e00e407e81fe825f237c32883a70de6219a077c12f037d00e6328803901db00cc99c8307014e3aac0e0849d093e0b8406a81ed025900e6077801f001614bc292803901da078c09c8dcd00da2d841f7823281db194407785250a5e00e40a7800b003e0c1c16c8a59000e0e8471f806d01da0c345b0829f0a964504111827700b503be13c81bb041a03ba0ddc3070ca21acc18381bb01fa2c9a0ddc307037606fa056c14f0712068c0569336824716f4139932881df06fc4e79209071e09f49548123215a070c077431f8e6e0ebc1e9423d86ee0d2202dc05b08720c7a050c23d01410fb611e89bc803f08f400f4045847a01121f4c23d153d0f9e11e8aa0806f08f401b404f847a013a005c23d0015051611e814487bf08f455743d7847a2f1a1eac23d169d0f3e11e8a90879b08f45c743cb847a2e521dac23d15310ece11e8bee876308f442643a1847a270202cc23d00b10e7e11e8bd2873b08f442f4397847a285a1c9c23d0fd50e3611e8aec871708f44a3436b847a330a1a8c23d19b10d3e11e8ce4869b08f4644434b847a2f3a1a4c23d18750d1e11e8caa866308f467d432f847a33b2194c23d18310c8611e8c4a863f08f466a4311847a3202186c23d16e10c1611e8b8a860708f45ef42ff847a303217cc23d17e90bde11e8bc085eb08f460842e5847a246a16ec23d1a6d0b6e11e8cdc85a708f46aa42cb847a33fa15fc23d1a710ae611e8d18856708f463f42af847a2eba152c23d19390a7e11e8b52851308f45cf4103847a2c4a076c23d165502ce11e8d1480b708f467c805b000e0a7c15280331a6a0a246a98257001602cc6a88495027e02bc68940b3847a002c67c829f054a00cc12b87371a26007c094817d1705016e12b823d240608f414f89db0ab605ec06c86690166026c02d80ed01a902ce11e829f13b602cc08288db04fe1742059c23d053e05ec16c8289069a156c3348d5100664b4400f89db09021f642fc810301650a9611e868115f10a7e11e93de851308f412b82892405004e37a83a5249218ec87b831b06de06fc482801305660602144c23d0512095c0198c06851308f414f82890182276c0698584853f08f4008825713b60ddc66a8015072a0be2144c23d04ae0ddc49f8cd484eb250c00341678636058209ec651029e4ce43ec83c5027a24240b3420b8cda488c01d400982c216fc00483df00120a0c10541f78f06001a024c4ad095e0124003410382f60364581876d07320dc436986cd07ce095494981032361048e90485591a16070c091416f8512001a0a6c54d000d05060e387bf17cd04c648e8006817b103420d8e1304ce3892054c6e923aa05bc9a540a1993a32645518c8880970ae41b481a4806716642af81bf0bc9007e00f8c6b05a631ac9aa8ccd006628840508d3318d6002c0039355199a35240578d0f059604a48f5804b0ead028663593a5144202844e48d45002a4e7c18282ff16f218140598585028102860a68a2080530e541b8401f98d60b4c0fb8a21003e34cc16c800b014212dc16582750051028605780498ab605ec94988db00f6036433480491035012e63582d316f231ac4e4805f192e4f4c544864f00f60a0c098804b0c46026c050915f00fe22bc1dc80a880674f4c00fc55f03e60a7c0a78085037e35146a180bd1a92195c1d780330b26325c635831907060cbc44f89c9108a0ee4157801f16f2098c7f44033999a0a942af814f199a0afc0198d44857f1a5c02f8652854b157c152814e806707dc2af8251037e17040418527006506c60bb82830362002432380a10b8a41ea014cd4519e612546a4855b02f601ec01589b5097a24748de8563236224dc017801b01660afc01440bd872a02f40598015255235143028b7885b3194414442d7952a0fac67a42d1a08e41042998f7e8593379c2998e3a827f145c0948bd4822304fc003400380060442116c003045901560018054858f000c17242bf800621a2014c00300510ace001831e828f000c0a342ad800640ca14fc00310910a5600188ea8527000c17a428f80062c52144c00327390a1600187ae8503000c3c7425d80060daa129c0030bad094600188e6848f000c1e74229800621ba112c003248908760018cee842b000c42d420b800646120f2c00323e907360019126838b000c41a41bf800637220dac00321e50646001936e82cb000c91c4163800648820b0c0030da9055e19a8bc2829f000c38840e386fa2e8a067c07b000d01ae001872e800f033c0038293000e349c30e8b62800f053c0ab849100d6210c29481630a22038c0038d03192231441f5820711a60df411187f317ca0f243f288ce800f001c30b8160800f01ac4218529029e0fb400383070ca24ce40ab84910a2201d40b2819110421f9c409845f1602023c0eb83c910f20b140d24191829e1d6430b8b5682cb185c5b2415782ae01ac421852902c6053c28880e3000e323c1358095063204a41f584d50fe61fdc1be881f0f6a2f8c1948223151234740b28d1f0eb2346a0b2c1570c1e346a0b1c0bb0c2e29820abc59900d5053e0a78cdf00d633a461888430a2229141888b48829f21dc03540e380d62334067c0e3019e)) (q (ReplayFast.packedGroup 6 0x16cc24e849f26561ee2077c3c7029e03c4158804281d70cc432b82ca81cf1f9460e40e181c217f43058b2e81c32cc430b8c9281af180c305802081a311dc35140cd8df6059a063c0790122001a05ec5310b1102e62988446800f153c00340b18aa6001a054c555000d028e21d80068127160c003408f8b02001a045c57b000d02162bf8006810305ec003407d8986001a03dc55b000d01e625e800680c3017c0304067a672024a02ac8f501cd013e00188ee8097000c040404583d2021201dc8f501c100b69788038801f1c3c00740238b5a00b200ac8a51316005401140378f9e438c81d402f808a040a011c03907a600e47af800305661944015809704d60c7c19080230eda001c017837106da05ac18d8913065100be01580230eda001c00180391ebe194404b831f064209ac02d801f0b7a0acc139802f06521b941c281dd1a4a2b3a017c02b00461db4003800300723d7c3288097063e0c84135805b003e16f4159938302d601f41a440238056194404b839900b6007c2de8003056610c41a0802307c20f642b1875f15f60dbc1b89383021a1b347ea8329198a1b941d6401587160a0c452898b007200ac1e9876f1d4a0dc4241922b02e61eb400a8099263900a62d8849f0c5d009e2b18565026100560138078802722fc009815f02a6374c1318dd480270d4c13789b88007004c06180030ca21aac33c86b30d6a1eb2009c0130096000c37482ed006d004e0478013005e1b4c05e804b00060bb40088235009e005402a86310076028c01440158e1e00541424055a26a08d41ac8705021a007c10885ff07be3a5a027c04b00060bb425380030d66063c176839515aa2b2c1858bf901a100ee11a821106b63a5c46e83e9009d00be017800305da0a2c2b3803a805f000c176804b005e2b2c253403b80060bb4063402f8096000c176807b0096000c17680110e4e00bc00c836d038a1f4a009c04b00060bb400886f5074a4f8c9b8863b0459000e047804b0006004c01d86f5075626fc1d2831b05224f8c1b780110c76022c2a381468077000c047803b031e096a01dc003011e077a009c0030ca204dc00986cb0dea0152009c0670ca204dc0618003011e082c01d80130d4e41c434682b680cf194409b8003011e1bcc05886b5260e08ea001c00300962fb2014c69507cd000e0258c0b011e012c01480ef020a031c1468651037e041c5a180d701fa03cc07c88c100ce0bf404786e90e063d3427880a90c3202e4001853f011502a637487031e9a13c4389869714b22f6c53980a909e6042c10080cd1b0203aa085c1b305f5019e0df865100962d0c07988c1263a019c35680f901fa023c38f802b06d20d9438181750006042c02980b88217366411440b981721dea001c18302160fd40c3800322f1042e26d84d9030d041e047879b24ae2154015872a820b1d243be80ff110103be1ca8015273e2acc3cc40c78096129a045c18120ea046c06340298096022404592230052030c25340eb88363d42066ce25081a389a064cdbf04d23bea063d0c702c102f60da814881732a2c054c0bd189d02462be8006811f43dc1ca8673011e02a432886ac811f023c07580910ca20e6c3cc80a981520e4a048c219011f19cc02580b9018e128c3559223009643dc328807b872a129a025c599003e1cb42fe810c805700ac023c1ed00721cdc1e9402b811e090c01c808f07a601ec015808f019a194415b8301057626ac01c804b0192026c0238209104e1434447408f8072194401580cd056e0aec0478301061226ac0f6805b003e03bc0828007021606ec04d8107074648740b583cb046610cc0484107800e0824345882706b60d9c16a888f0faa0f440ca4105820a0824413836703aa2bca082c20f07a60bbc08240ef8ca200ac06682b713560ea40ae40cd805603bc1d483a701861bcc01c839b019a0f4a077c02b03da0e0c077803903fe309c086801f0b76088c01c86e3020e0ddc1a3819907e2174c1e9881900f641dc1ce871a820f16ec1d9826b0ba60f4c40c807b20ee13ec00340ef80720f4c01586510ad600e4111805b003e001c077816b079608cc25786c881df00e41e9802b01de0dcc109809b0df9012e191821e805700ac141801f0612016c045827307061944025812f021a0f5c3718106825f03bc01582a306d206ec0d28283035215841b2838304e6016c00f855b021619440458309009604bc14a800705be05e41d1820f0cea1aac3ce883b074217c439f82d082f303bc01582a306d206ec0d28283035215841b28039070609cc02d801f0ab6042c328808b0612012c0978295000e0d6c0bc819587420b42097c6db0dee041e086865b07ad012e1d486f3032900ae01c83d30096001c1b480ef0ab600ac0d4404b850607b401c804b04fe03bc328853107a61cdc1cb801f00b609cc02982bd011e04bc11e404b80960da40778039041a0f4c015c28306ca09fc1b482df011607b401c89b5020e156c015809901361cdc2a8801704a60fd40ea8859090212141f1420d80724d341e9404b8072012c1e9412f8b7a10cc3d293288097001c141805b003e16f416f827303da03bc328820d075209e409783a10182026411d804b044604849748819104220943fa932918be0d3a106c737073d014e153823900a6012a097c3a9025d07b63288097037503be077803906c5) (ReplayFast.packedGroup 6 0x11437b80a5001600a400481bd0022007c1e3804301de2eac07b81a9035a02041b3890b017a0d7414a8e3313ce15941d840298012157c0148251006a03c40f9805f046a0844005835f049244e496280431dfe149c07b916107ea0e844f340358abe00a4128800900b900a6004801f03d6144401a838d005100d604b80830ca500a600783791ebd003e0048035003e002400782ff0c22040a007c00f0abe01140f9800905ca094400f81eb0a2200a4122400f80120be400784910695003e004834b0012003c17a803d00760c0c17c84b90aca0fac94d403d801200440b7801f00760c0c1a583f1002e01ec12880590102017c1578079018e001c05882f50ac610c431c845506e21dcc3ef403b8012040c39b803b05fd00d617b8377051100ae0f482ce801f00241c986f30202003c1af401780120e4a007c009000623940308392801300240078635010205ac37a83a5003e00ac2de800327c61c9c2b1865512060fb2007c0af001200f41ca8017001e0ea41d3802b0c420054001804f010201ec0478023035206ac929836125d608cc8d880348047021c4934017801215cc007c0af0012005400b80970222157c01e83a9074e0e5400f802b0c42000c05a86f30b8e1c94288865502620d8400781f10f42008c3438487021a041c14d88290fe201541f285f9227a02ca02ac44d01360bc415587dc801f002401e839506c2002c00b86f30e4a157c04b85b308fa0e841fa80db001e242c4f34017801200f41ca802b0c42005400180af009e020403d800703ee09d403e808d002e11149bb8118809f007c119843306ee0d441b58199095e0fc441887e3102a1fc44c4832709a500f6004861f0056002400a801f007a000c057912324e2158c0488377068e06641f8811a807b00f4139801f005616f400a86550c5620b4400804f02d602041bb8055068d013e00f802b007a195413e8bf90c42002400a836f0da61b34394804f0ac6016c03d80b10126053c6a093d70d0e0aac9918acd01ea027202dc5bd04e618ac416880106ee0d1c33b812280ab4344091403d86da1b341b8808102d6007c01585bd0012005439487270ac619540a3402b8012000c02d867d0c110026019800900f60204042802b001201ec040814f007a0dc41b782ab0da60c8c0d580b1000e46c400d80af027500f6015800900f6020404c8383007a0aac1b281a9184a071c02a81f726ee46fa02ac05b0862300c08686f90526178a01ec38300b601ec04083730da61b34368831b0162001c21893d70116266460182e30bee0432015c0cf0013002402a803d05062a5c9698371011a1b44015817f079900f60048099003e016c01e80390056005413c80a10866041a050c01506e209cc9c185bd029249d418881f5033100f602d80550012026416e803d054a48241e6403d866210cc2b2801f0b7a1b9401e86bd062e4d4c1b788010706218c69740558132002400f805500b6195c050832f086618a441480af102a1fc41d880951312317c19380148143016c32b801f0b7a159455180af069e12bc050827312022bac347834c8143159434b837106e60e0c18b831b205e1b9405040558d2e00243278283152e4b4c06283710da20c6c2df8e9d02fe1a8c173899907b21aa49c5400980120c34055800905ba00ee308801e801302ac0b58099003e002400a803b00b616f402d856501421b9418c803d1546481442e87fb015e4bb41a7403d866210cc91984af015e02ca01dc015001202642b2817302d6193c14180550ede3a942188655258620041bb88630e2e00f4372810d0622188c01d405581560054004809902e60ddc02a834701d6209c120405580aa1822004c01f001203a43ff882b020a0264055801501d60f341bb8561092a04dc0cc4105939e017c08240eb879a0ab4551805a81d30024055816b01324b0c074843100b6193c02f81b0801302bc055816b0132007c18d8565069e4bb43ff88011056218c0a286f901d6016c2e2800881d70cc4075814b13aa1c72055c16b0072042c01c802b0132007c0a4836b0156016c2de80e90ffa1ffc415932904e60db400a827906360f2c0f383108157159401580ab0ede3a94759810d0862195401e92b3258503a621992c321a202bc04a409982be0574074807b0132021606c866900f2021400340e9859604bc00f80e900b6005405782b907aa12bc60e87e3102a1fc47f1898881d302640b0828306e201540ff409982c205cc040816705061714327803b0b7e192404c86a3130603a20b3c08102d60b2c00f805b015e0ae452e845a82c3140c0afc03902bb0b6c0a4c3770029051e481810681170dcc1b881d506290216042808b10b104de09f800a826b0fac917929d183904c624180b8825f0b4c24a82be824702bc0cc411b88660f341e5922f0ffe0ed43f2883082170054083c377068d0416091805a81fb23a445940f98ca203b2078c59d01e216640f140f1824203c407c803318c608fc995852b00c207cc2af835f01dd03e609081f301e203e463180fd09e643e40058c3300664cac030835e81fb14ac07cc1f301f20f14631824503e6157c0d381cf0b6203cc124884310ad03e6631824501e6157c0f985b1265604d4443824881e34cac07880f922aa03f424f849d0fb103f61228511050214ac00f40f9a65615c2078c55f03e616cc0b181f30abe))) (q (q (ReplayFast.packedGroup 6 0x54010864d001e02ec00f81290006210c1ab851102de436c3fb87b500b201f4033811f27222cd203ecba7001d019e00488430a22003c05d801f025212445ea4059802a0084022c0c300e90106004801f001e02ec09480150042000c4218511170a2dd41bf8a8d06fa2c3c14081bf014e2db401bc32500f5007e017800f160e00bc00a8021003e2d745ad800f014e3aac328848b0caa0dfc541816f02e2016200fc02f001e2c1c01780150042238403a40158c3a0054017860f16b5005600f800f002a04a405d802f006718449b5401f806e0054078800f02522994524849500660484005801f095e0104535401f8012225c42185110c9e0a0c00f862314e201fc2b2893714d1002e005816e8083002424a884301561c04288843315464bf40b68a7080171c3c05580810016069c0d586d305561e8a01bc00f002a04a430880ba8067003c00a812901760df43088a1c802b00240208045001e00dc4218511002a4ff430e87ef101a183c0048033108602ac380851116d62d3424a88950ac62b2c5bd8bd500f2006200ac015008b18743078508802b12bc256800b80f6002c0b7864f0102011406c86690162005405180d4809f03f426a40478b320022020c00f06fa18743078b0c806f187405d401b86fe003a00cc5630aca01ec023401781c6003e00488430a5609ac0078491173630d2007c0091086003c27b852b04d60624288802f119a3114485801900da185c305861d18d231940068625051e005c05a936b03b6006c3e740178012000c636802f1886210c27984ef0a5609ac1fa8c35002e0fac05485651c8100660208009005e2c7400788cd1216210c27984f709de14ac13581890a22000c5968b2307de17f401b8b25016a0034312828f04ae005c58d80a90aca013a007c0090dda006400e88cd0e0a003c0f781e91aae0efc04180a5011a034c23d847d15ea143c045807d013a019c11a889b164a17f459140838012003c00c81e903de0074421852b0106029c56180108107010430b861d18d101060508020803700244078771101a1fbc0c4802f108614440b4806d084e135458e400f8012233400c81890036003c08a804113de210c295826b005e074c1628085010613c406580b2801f0024421852b001e03fc07984a100120f141c180bf0036233400e88430a5609ac288802f0006031c029864d11ee01d40b780e1046a1a5458e80b3070e2cb2029c009078a210c29580110ca20f240fc827f00a5031e00488cd108614ac870827b122a41e4049c00d0021003e00488cd108614ac046800f13de09ec10d8f6308fa128a007c009011a210c295800f0126027451784a881270024421852b168619343288010811b0024421852b23e1003e00488430a5647c400488430a56050c00e808d003609ac0c4802f0be202741838163046a0fd45d6807b001e047c2b280e50125010601792dc8037002487c80770582467c8a58941229242dc8ce81a50e1e01ec460801b017e030435186b306d2010446b8112816700bc61540a5801202944214093a0522c9200cc0090312210c29580ab00321f241df81d7005e04e4059806d0122024c55d40b38012210c29580ab00321f2402689d706ae00bc09c86ed024a2c5c0dc8f15007a3b5419684ed03223c3a00cc0090312210c295826b015600bc09c8019015e02d40ed80b3018b024409240b594fa185c55840b39b7a109c10b40af805e0fd200cc00906ae210c01781390a5609ac0c4919f2296452485b919d003202fc12a80af03b629f4117826701223c3a057c02f027208840928ef281574ec400440a58a56428a050c60f0c3a2c8a04ec0d718e218745924005800a09aa04cc3750191024e0048357012636f4231826921fa3b9a049c00906ae0efc4eb891510e5024630b936a811f187430b8a6c811b2fcc004408b8012096c0c886cf1ec5022670584271fe1003e0078427081a3822042c0850106021e213840d1c890216216841f082638e2041ce3d1eba3ee40ac80bb04d209bc13890231fe243f481c407d80121b3c3ca85f31ec6093c42789310e3100d603e8083010a109c01a8dea810b41742998f84810710b420f82c880fb01f4216841f1c8101f6728842720c501ce040836e80c301cc4064029832607ea005c08900510026004800a80bf1654267911280bb075405e405b87e201662198c1d259618a2025c0e70fe500e61f585132279007e327933b0095005605891b1000d002602c80150072002400f837f079d016600483d280ab243c08b8150809f10cc09a40478102001a017c877003e185c0178877008e1792021cdcb085e3ca201ed3a91b9500ee0e480bc806b39342998e508017002c56d4017889246c403d80068017002c00b4029811a02c2007cf911c0e05647a2400b805200240de835f00520024008800b0e6e094411a821114b20e847f2400b8c12002401481bd014a00d40058343001e158425a84e31151003e0048029001e029401a800b046a08447f3837d1f0d00d600f83050c220b4a005c6090052002c2b0852e8017053c004802900221714022800b17f20f041e18bab03de03ec4b0400b808a1bdc00480290022171400581bd072200d40f783bd00762ed40158931046a08442028eff03ca467470284ef02aa3d0a01dc009005200442e2800f032644040ad8255046e0a5c31b8132806b) (ReplayFast.packedGroup 6 0x452c6e540018012002c13680011e36109c6e587c901763bcc2cc8899013e21ea000c26d009e47848c485e900a23c3c00082c3040a00fc026404f85d21ac419f8f2c809b002c05591df04bd00fe01f82990f221e4c3c687ab0462183c06e402d801606ba011c02d03121484005802d009a007c0118045031206640f0800d0b161c4c7df937706360dbc0b980810aca02f4836404580160664006851106f22e4c18d836f1d6630bc0b5808104ae159465b40238016008c016801f0312145c02680450b160784941880d0ff6013c18d836f02d60162027c00b03f6014a026c00b01560134389833b03a20152026c04f009a0204005802d0b1601140c4804901824ddc8ce811480b34244040404d80160114016858b015600340c4804d00b22a9c4958053818a3bca027c04f008a00b42c580ab009a014c00f405983b6049c77940538016062408a858b06560bac87c8f711e7217ac6b4404f80160114016858b0312013c024807b00a6297c0034053801601ec2c586d3193501262c587130aca0174024404f80164ddc91d81148093002c7958f6702a605547e086931ca101160c4800b005a1484090804f005a01241c18521027204845ea807b008a01e400385630b2a01848894049805a0624290800b03120484016804917aa013e0cc8b1d03c201b42cd4049803e4e0c022c081027100a60058028806f098c137826d1c2e2b74117402d84d602840c48037163a0034624806d188600b40358a13046a382a01bc0370083008430b8c68806f002c004818900560104022855f128201ac11a8e0b009227dc5f580370c2e182c1318b9918ca385c0ce8417108e27146da40499c5209b41fa81711c7901160c48139016a049c0ec8dcb0f923bca020c06d118600de005806b0e6900b62af89408057002c011cb190c2e308a00fc00b06b202aa006c00d1555006e00587348027002c00a85110026187468b8a7919b60b5c03681e11f46047463e401780162a7200ac00b00c9004e00589ea801f002c1ac400d80160dec0cc400b805e002c00d800d001e007c18380a7229204e401680131d55003e006802f001604e400d800f014e3aac8a48307005a004e01b809110e5003e007837f0012002c00a80ab0036210c1ab800f0a2227e455f8aef04560fbc103400d8016006c007800d04561502006c00d046a00bc00581390036024420f84271b7e4524783400d846a00bc006801726fa43140048013015600bc005813900360d5c048809904e2457c77e4017805e002c09c801b01223c0a009c02f001604e400d80911b7d00360058751001d002e00485990012002c0558017004600ac11a801b06ae00bc024800d0c9a09440b786ab2292004c61c925f01320ee4975819b01a2386c3214013801202ac00b800b009219343559149004600ac11a801b06ae048402283bf11a2004c0048017061602ac1df802300560d5c0204049802e008c0158010808b005c011802b001630e4008404197da01c2005c0090156005c011802b0006002c1ab865500821a940b78011001a0114024801b001e00bc1be8bd90bfe2f5a024c009003602ac1ab800f0252469c0be87ed06fa2e8483b8ba90aca47e2022c01b001e00bc04a800502fa48da020c041002e008c01591cb0021010600480ab002e008c015823500360d5c8a486a70d2a024c828402b803602ac01780a71d564524183802d058a36c401b802b07764424543402b860e194475580a7015a4aa2011c009002e006c42180ab06ae003c28880230a6e07ac00685ff0599008e00b80c3014e3aac183847d00ea0104015812d0046014a020cc0b014d00de00480ab06ae0932016c009060e02ac053914900360d5c6208410802f0054016801714d900b6004800b005e006c00a80ab06ae003c0168c8d025205f464a402d8016006c00a800f005e0c640168095000a0c4c698402d8036003c1be831900160054017801f02520c4c5fe809f094201b41f5849107ea38f200fc015005e343400bc6170035002e004802f002a210c00785110016338c526801711a601a467840178012003c00a80ab06ae321c526802f19c604a400d87f70f6a4e441158cf08017002401780170156291c00f812106ae28d40018a510dca003c18c8a4314922214421851106fa285403a800b0092029c5258565091616f49c6401f8012006c0558337005e290c1ab8a35001e210c28893910f661fd40274017803e005c03d82510021005e0048017001e006c11388430a2200b4094873921b500b60178bc5001d005e00480ab06ae005a00fc003014e3aac0168651060e122c23e865500f600dc00f82230792340404d813c806f002401780ab06ae210c28880951906339c3728565275d007e00480ab06ae003c42185110252436c3fb87b5272232145ea8c8a8037002400a8843001e144401780bb0042000c00f801b168e2d54094805916960df458280a7006e00b200dc01f00362a0200fc0150042007c022804100b60e047558651060e070432a827300ce23543ac40678a12016e0048059008a010400780bb003e04a400a80210006210c2888067014e3aac016848b0caa01ec219805b114e2dac2b28b7a80cf0164022801080b3002400780150042210c28880f907020df41408b0c808b0054010864d008a025c0768380808b00540108059008a0e0202cc0090156)) (q (ReplayFast.packedGroup 6 0x16000860b0c2e00ac63280050312005c005826b001e02dc0ec8ab10abe06fc068400f8c2e182c632800b04d6001487c807724b60362005c017031201b4305861718ca001406b80110016003c14386a71189003e8cf914b0441002e305861718ca062403680170022035c00f8013000631b400585e1001e0dbc066816b095a042403c4011805e185c06b860b18ca007c0098189000631b4621800b00564f742f88011001e18b42b1824b101e1dc40b4936b01c20dba00bc18900da007c305861718ca02d40028935008e13b4202826b01ae008c00b80190caa13f446288bf054208d2011c0052292467c8a586b10bd2088200bc60b0c2e31940028dfd06360892005c02f0c2e002c621400d8aca4a6a005c51b0311001e34b8001811e00bc0038001025200b2003c01f005e011c1358021000e0784030802300b5001e017800b00423134624804704d602b40038383092e0114058400b808e09ac28b800b000e0e0c010831b06da0dbc070805b001a0a0c32f400d8016001c1c1831b00e60084023826b0a2e0dbc070816b04ae31b422d8c3c801700bc000806f00660492003c041005e0004023826b000e003409281270a2e002c17984970049001e0178021008e09ac00380170047125c2508022800f00bc010804704d6001c626805b002a145c17980870049001e0178001008e09ac0908031004e00a412c9113004601ec03c8563000e05341fd81ad01d220da014c04701bd009e3718031004e00a2018c01f015e00c2013c047004e09aa014c02f008e09ac01481e10136034c04683eb00bd00a613585971016205c83b87cb0e3a195432b825700560edc1798ee11649000600080a1005100c628880b080530104000c047005e0ddc01484a1000100a6042809909260132012c1e1091e4a0a010c0bd003d006606080aa8027055c0554011867a02aa007c3390155001605a80050b5a03aa002c0ab001e02ac0598005002203a49828069046a065c063831b06de0dcc19c806301b500460a780110156001411a80b301d24c1403480db21f2450c06481c303550046055801f066a0ce400280b5016601a4054801106da0dbc2e2825d0c6e13b49ee4005815602d40598069018e03a428880a903ae003c05e831b000a04840d080292286009415681bf029e4e0c1b980dd0d220ce413982a90bde1a5436785b9002a008457b86570c5620b406588130032165a002c0ab016601a4007831b017a030c06380e9000a1c3c2b0807b032e00ec9c192d306e6050405c80631306483401a4005815602d40598069001e0c6c05d80bd0186031c07480a9055a06fc0a780c501ce1a440b581c302ee020431380c9007602e401780bf02ca00c427680cd018216e401b869500ae0aa41b680ab001e0cec34a822310e602f4288808f00260174002818b251a012201bc0ab001e0c6c0628081017a13dc53d803706a902fe055800f017a06142f8833d0c5902ee0cf80e50346031202ec873119202fc02e913d21861fcc227881f0ba6264a059c0b30169023e04780ba81c305ac5dc808081b71a5400d40d381a6023205ec0bd01560384071833901b613ac95b40e1815613c446c821d06664ada06dc0ab06720b1c928403b818e00ea069c49500c102fe07e83ef07d625e205bc02f07ea2f6a042c49709220212044c07b037d021e24a8c3c806f009400a80bb00920012012c02f0003000405f81d3000201dc012808701b50096055800f017e02dc000807709da13dc06082c5011200dc01240c1866a091a012c0bb02e2000409c81830156003c195802500ee38f47ae81591f7200a46b48f84817f02ac07080b0816f02ac07080b10156000407680f301de02ac00080ed00ee13c407984ed080e034c0e6802f018213dc26f80e1001e04e407886d106aa07dc01a810f016e066c1b492a1029e022405f8037056a006a078c0f1015503ce1ee83db01e3033400740ed80ee03b2077c4dd07ed0096059802481db021c0e980db9c7a106c82c4025800202d401780770406009409c92eb0abe2ef42d7405d9c7a408c076826501b640e200ec01d11860172076ce3d04c2408a005c00b039500260ce800881d7002c61f40e980163162073c00b17b9039600581b681c7063400440e18016314a06ec00b03f9036e005830e81b3002c3bd40d780162f2206ac00b094d03460058fb0819f002c18e40cb80160d12064c00b21b9031e0059376818b002c64d40c380162fc205fc00b0e7902f69b48008816b475400440b38a560022058c703001102be3778008815b1bb400440a98dd60022053c00b195902960058ac48147002c65e409f8016332204ec00b1591026e00581988133002c65040958016329a049c00b158102460058b36811b002c60d408b80163292042c00b1951020e0058ca280ff002c53f407d80162b1a03ac00b199501c60058cba80d3002c0fd4067801628e2032c00b147901860058c2880bb002c58c405b801630b202cc00b197d01560058a3e80a7002c663405180162cf2027c00b177501360058cc08087002c667403f8016335a01ec00b19a5007600583770981000600e80011e2202bc78d8427233e372a00ecf21007a10349be8f1a80030004783803f1e360074027827126fa372a00ec00b00023c1c01f8f1b00ae0f4400e80ab23c2177c8a5804309da08541ac403f884e) (q (ReplayFast.packedGroup 3 0x26c00180a706fe024c033813f01120352006c0d500060dfc017809b07de002c004800d0112185c03f400d805e026c28980390fe61f9460e800d007d002e017809b000a000c01e837f013a015409f8089019d001e00380210085001e032800101060344017800500a6002404f809b0a36000c094800706fe01f2003c02f0ca2026c044843323d6025c0384005805e000c2fe80050016026c007801f017a01940218083000e01d4044806b00e2124409f400f8bfa0362005c3770005001600183770bfa000c1be804e8007011c002801b000a000400e802f000a2c7413585130006005459183ef0112159494d84911635) (ReplayFast.packedGroup 2 0xc1bb8047005e001c04d83ef000a000c000800b001a144c248808b001202541bf809301aa00bc04d8089012208ac14e400d8c2e0142005c02f000e026c1f780050006002c0518099016a0024288805901aa00340528089009644f2006c02f013604ac0be80508017001c010800b00120034017800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31427 : (runProg 6 (evenMask 217) (s31427,get4 s31427 0) p31427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h90 h93 h100 h102 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31427 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7560,(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R (R Z4755 u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1791 u43 43),(R Z5302 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2671 52),Z6794,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4006 u76 76) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R (R Z4910 u84 84) u102 102),Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z5441,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2864,Z6920,Z2864,Z2864⟩⟩,⟨⟨Z386,(R Z4211 u102 102),Z386,Z386⟩,⟨Z1212,(R Z5058 u84 84),Z1212,Z1212⟩,⟨(R u107 Z2234 107),Z5761,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3107,Z7086,Z3107,Z3107⟩⟩,⟨⟨Z647,(R Z4547 u102 102),Z647,Z647⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5187 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2441,Z6322,Z2441,Z2441⟩,⟨Z3455,Z7365,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,Z7605,(R u65 Z26 65)⟩,⟨Z859,(R Z4780 u76 76),Z859,Z859⟩,⟨(R u36 Z1831 36),(R Z5345 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2719,Z6825,Z2719,Z2719⟩⟩,⟨⟨(R Z296 u102 102),(R Z4043 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1103,Z4933,Z1103,Z1103⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5601 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6960,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z440,(R Z4264 u90 90),Z440,Z440⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5081 u84 84) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u36 Z2260 36),Z5821,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3256,Z7153,Z3256,Z3256⟩⟩,⟨⟨Z691,Z4643,Z691,Z691⟩,⟨(R u93 Z1590 93),(R Z5207 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2485,Z6626,Z2485,Z2485⟩,⟨Z3524,Z7426,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R Z7742 u28 28),(R u1 Z42 1)⟩,⟨Z926,(R Z4836 u76 76),Z926,Z926⟩,⟨Z1914,(R Z5375 u90 90),Z1914,Z1914⟩,⟨Z2764,Z6860,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z322 71),Z4103,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z4980 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5635,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2949 121),Z7017,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,(R Z4304 u90 90),Z493,Z493⟩,⟨Z1378,(R Z5124 u84 84),Z1378,Z1378⟩,⟨Z2326,(R Z5857 u114 114),Z2326,Z2326⟩,⟨Z3352,Z7204,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),(R Z4679 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5245,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2516 57),Z6735,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,Z7480,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,Z7808,(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z4877 u76 76) u114 114),Z973,Z973⟩,⟨Z1977,(R Z5401 u90 90),Z1977,Z1977⟩,⟨Z2847,(R Z6891 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z339 7),(R Z4152 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5019,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,(R (R Z5711 u102 102) u114 114),Z2183,Z2183⟩,⟨(R u57 Z3022 57),Z7065,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z559,(R Z4448 u114 114),Z559,Z559⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5155 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),Z6010,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,Z7274,Z3413,Z3413⟩⟩,⟨⟨Z777,Z4724,Z777,Z777⟩,⟨(R u65 Z1704 65),Z5276,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6759,Z2652,Z2652⟩,⟨Z3672,Z7518,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R Z7578 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R Z4761 u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1819 36),Z5308,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2675 52),Z6799,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4012 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1067 93),(R (R Z4915 u84 84) u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2023 71),(R Z5462 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2869,Z6934,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z398 1),Z4227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R Z5065 u84 84),Z1224,Z1224⟩,⟨(R u107 Z2238 107),Z5772,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7094,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z657,Z4562,Z657,Z657⟩,⟨(R Z1577 u29 29),(R Z5191 u84 84),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2451,Z6390,Z2451,Z2451⟩,⟨Z3471,Z7383,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,Z7615,(R u65 Z30 65)⟩,⟨Z877,(R (R Z4792 u76 76) u90 90),Z877,Z877⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5349 u90 90),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6834,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4055,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1109,(R (R Z4941 u90 90) u102 102),Z1109,Z1109⟩,⟨(R Z2081 u100 100),(R Z5605 u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2920,Z6977,Z2920,Z2920⟩⟩,⟨⟨Z456,(R Z4275 u90 90),Z456,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5085 u84 84) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2271 107),(R Z5826 u114 114),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7163,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4651 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u93 Z1595 93),(R Z5216 u114 114),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2493,Z6718,Z2493,Z2493⟩,⟨Z3546,(R Z7445 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R Z7747 u28 28),(R u65 Z64 65)⟩,⟨Z941,(R (R (R Z4853 u76 76) u102 102) u114 114),Z941,Z941⟩,⟨(R Z1922 u102 102),(R Z5379 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2770 u125 125),Z6866,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z4986,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,(R Z5639 u114 114),Z2140,Z2140⟩,⟨(R u121 Z2955 121),Z7026,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4311 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1386,(R (R Z5140 u84 84) u102 102),Z1386,Z1386⟩,⟨Z2336,(R Z5862 u114 114),Z2336,Z2336⟩,⟨Z3372,Z7215,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),(R Z4688 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5261 u102 102),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6741,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,Z7493,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3931 u102 102),Z7823,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z980 52),(R (R Z4889 u76 76) u114 114),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1987 7),(R (R Z5405 u90 90) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,Z6895,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z343 7),(R Z4172 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5040,Z1182,Z1182⟩,⟨Z2188,(R (R Z5726 u102 102) u114 114),Z2188,Z2188⟩,⟨(R u121 Z3045 121),Z7071,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4463,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u93 Z1487 93),(R Z5170 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2426 u43 43),(R Z6062 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3425,Z7295,Z3425,Z3425⟩⟩,⟨⟨Z787,(R (R Z4733 u76 76) u84 84),Z787,Z787⟩,⟨(R u36 Z1714 36),Z5288,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2658,Z6772,Z2658,Z2658⟩,⟨Z3679,(R Z7530 u28 28),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R Z7588 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z4767 u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1823 36),Z5312,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 Z2679 52),(R Z6808 u28 28),(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z267,(R Z4023 u76 76),Z267,Z267⟩,⟨Z1079,(R Z4919 u84 84),Z1079,Z1079⟩,⟨(R u36 Z2041 36),(R Z5482 u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2875,Z6941,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z421 65),Z4237,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u84 84),(R Z5070 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2242,Z5781,Z2242,Z2242⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7123,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z674 u46 46),Z4583,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1581 93),(R (R Z5197 u90 90) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2463,(R Z6538 u28 28),Z2463,Z2463⟩,⟨Z3500,Z7403,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,Z7639,(R u65 Z34 65)⟩,⟨Z887,(R (R Z4797 u76 76) u90 90),Z887,Z887⟩,⟨Z1871,(R (R Z5365 u90 90) u102 102),Z1871,Z1871⟩,⟨(R Z2745 u61 61),(R Z6844 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4071,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R (R Z4946 u90 90) u114 114),Z1118,Z1118⟩,⟨(R u57 Z2091 57),Z5613,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6986,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R Z4286 u90 90),Z473,Z473⟩,⟨(R Z1365 u28 28),(R Z5097 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z5840 u114 114),Z2295,Z2295⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),Z4662,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1609 30),Z5221,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2503 u128 128),Z6724,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3568,(R Z7450 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7755 u28 28),(R u65 Z68 65)⟩,⟨Z958,(R (R Z4858 u76 76) u102 102),Z958,Z958⟩,⟨Z1931,(R (R Z5391 u90 90) u114 114),Z1931,Z1931⟩,⟨(R u126 Z2813 126),Z6875,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4128 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5007 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5645,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),(R Z7043 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4355,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1391,(R (R Z5145 u84 84) u102 102),Z1391,Z1391⟩,⟨(R Z2345 u125 125),Z5869,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,Z7241,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),Z4703,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5267 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2576 52),Z6749,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3645,Z7498,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3975 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u52 Z989 52),(R (R Z4893 u76 76) u114 114),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1995 7),(R Z5409 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2855,Z6900,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z363 71),(R Z4180 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,(R Z5045 u114 114),Z1198,Z1198⟩,⟨(R u107 Z2220 107),(R (R Z5740 u102 102) u114 114),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3055 121),Z7076,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4523 u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5176 u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u107 Z2432 107),Z6202,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3434,Z7302,Z3434,Z3434⟩⟩,⟨⟨Z799,(R (R Z4740 u76 76) u102 102),Z799,Z799⟩,⟨Z1729,Z5293,Z1729,Z1729⟩,⟨(R Z2662 u116 116),Z6782,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3710,Z7541,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R Z7592 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4776 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1827 36),(R Z5325 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6815,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨Z287,(R Z4030 u76 76),Z287,Z287⟩,⟨Z1088,(R Z4926 u102 102),Z1088,Z1088⟩,⟨(R u36 Z2048 36),Z5504,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u52 Z2884 52),Z6950,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4247,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R Z5075 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2256 36),Z5788,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7146,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z683,(R Z4627 u114 114),Z683,Z683⟩,⟨Z1585,(R (R Z5202 u90 90) u114 114),Z1585,Z1585⟩,⟨(R (R Z2478 u46 46) u64 64),Z6602,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3506,Z7412,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,Z7707,(R u1 Z38 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4827 u76 76) u102 102),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1897,(R (R Z5369 u90 90) u102 102),Z1897,Z1897⟩,⟨Z2755,Z6856,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z318 71),Z4084,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),(R Z4950 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z5630,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z6996 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4296 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1372,(R Z5117 u84 84),Z1372,Z1372⟩,⟨(R (R Z2319 u46 46) u61 61),Z5852,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3328,Z7197,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),Z4668,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,Z5240,Z1637,Z1637⟩,⟨Z2507,Z6731,Z2507,Z2507⟩,⟨Z3575,Z7463,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z7798,Z88⟩,⟨(R Z967 u84 84),(R Z4865 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1947 u54 54),(R Z5396 u90 90),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2830,Z6887,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4146 u84 84) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5013,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,Z5650,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7050,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z551,Z4431,Z551,Z551⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5150 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z5974,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z7265,Z3386,Z3386⟩⟩,⟨⟨Z770,Z4715,Z770,Z770⟩,⟨(R u65 Z1698 65),Z5272,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2620 52),Z6753,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3661,Z7508,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z3983 u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1048 u29 29),(R Z4902 u76 76),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u71 Z2010 71),(R Z5414 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z367 71),(R Z4191 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1205,Z5052,Z1205,Z1205⟩,⟨(R u107 Z2226 107),(R Z5748 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z3059 121),Z7081,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z632,(R (R Z4532 u102 102) u114 114),Z632,Z632⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5181 u84 84) u114 114),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2437,Z6270,Z2437,Z2437⟩,⟨Z3446,Z7338,Z3446,Z3446⟩⟩,⟨⟨(R Z806 u76 76),(R Z4748 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5298 u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u52 Z2667 52),Z6788,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3733,Z7549,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,Z7565,(R u1 Z5 1)⟩,⟨Z811,(R (R (R Z4757 u76 76) u84 84) u102 102),Z811,Z811⟩,⟨(R u107 Z1805 107),Z5303,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6795,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4007 u76 76) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1058 93),(R Z4911 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2019 71),(R Z5454 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2865,Z6924,Z2865,Z2865⟩⟩,⟨⟨Z387,Z4214,Z387,Z387⟩,⟨Z1217,(R Z5060 u84 84),Z1217,Z1217⟩,⟨(R u107 Z2235 107),(R Z5762 u114 114),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7087,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z652,(R Z4548 u102 102),Z652,Z652⟩,⟨Z1553,(R Z5188 u84 84),Z1553,Z1553⟩,⟨Z2443,(R Z6362 u28 28),Z2443,Z2443⟩,⟨Z3458,Z7370,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z7607,(R u65 Z27 65)⟩,⟨Z864,(R Z4782 u76 76),Z864,Z864⟩,⟨(R u52 (R u36 Z1832 36) 52),(R (R Z5346 u90 90) u114 114),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2731,(R Z6829 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R Z297 u102 102),(R Z4044 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5602 u102 102) u114 114),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2907,(R Z6961 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z450,(R (R Z4271 u90 90) u102 102),Z450,Z450⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2261,(R Z5823 u114 114),Z2261,Z2261⟩,⟨Z3257,Z7154,Z3257,Z3257⟩⟩,⟨⟨Z693,Z4644,Z693,Z693⟩,⟨(R u93 Z1591 93),(R Z5211 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2487,Z6713,Z2487,Z2487⟩,⟨Z3525,Z7427,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R Z7743 u28 28),(R u1 Z44 1)⟩,⟨Z935,(R (R Z4849 u76 76) u102 102),Z935,Z935⟩,⟨(R Z1919 u102 102),(R (R Z5376 u90 90) u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2766 u125 125),Z6863,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4107,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z4981,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z5636,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),Z7022,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z499,(R Z4306 u90 90),Z499,Z499⟩,⟨Z1379,(R Z5125 u84 84),Z1379,Z1379⟩,⟨Z2330,(R Z5858 u114 114),Z2330,Z2330⟩,⟨Z3353,(R Z7205 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z733 71),(R Z4683 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5246,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6737,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z7490,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,Z7809,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z974 52),(R Z4881 u76 76),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1981 7),(R Z5402 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,Z6892,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z340 7),(R Z4162 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z5030 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,(R Z5714 u102 102),Z2185,Z2185⟩,⟨(R u57 Z3029 57),Z7067,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z561,Z4451,Z561,Z561⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5166 u84 84) u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z6014,Z2401,Z2401⟩,⟨Z3415,Z7275,Z3415,Z3415⟩⟩,⟨⟨Z780,Z4727,Z780,Z780⟩,⟨Z1706,Z5285,Z1706,Z1706⟩,⟨Z2655,Z6760,Z2655,Z2655⟩,⟨Z3674,Z7519,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,Z7580,(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4762 u76 76) u84 84) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1820 36),Z5309,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6801,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R Z4916 u84 84),Z1072,Z1072⟩,⟨Z2030,(R Z5463 u102 102),Z2030,Z2030⟩,⟨Z2872,Z6938,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z402 1),(R Z4231 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1228,(R Z5066 u84 84),Z1228,Z1228⟩,⟨(R u107 Z2239 107),Z5773,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3204 126),Z7096,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u30 Z660 30),Z4571,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1578,(R Z5192 u84 84),Z1578,Z1578⟩,⟨Z2454,(R Z6410 u28 28),Z2454,Z2454⟩,⟨Z3472,Z7398,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7631,(R u65 Z31 65)⟩,⟨Z879,(R (R (R Z4793 u76 76) u90 90) u114 114),Z879,Z879⟩,⟨(R u36 Z1836 36),(R Z5350 u90 90),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6840 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4056,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,(R Z4942 u90 90),Z1112,Z1112⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5606 u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6978,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z459,(R Z4276 u90 90),Z459,Z459⟩,⟨Z1341,(R (R Z5086 u84 84) u90 90),Z1341,Z1341⟩,⟨(R u107 Z2274 107),Z5835,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7164,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4654,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1597,Z5217,Z1597,Z1597⟩,⟨Z2495,Z6720,Z2495,Z2495⟩,⟨Z3547,(R Z7446 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R Z7749 u28 28),(R u65 Z65 65)⟩,⟨Z942,(R (R Z4855 u76 76) u102 102),Z942,Z942⟩,⟨Z1923,(R Z5380 u90 90),Z1923,Z1923⟩,⟨(R Z2771 u125 125),Z6868,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4124 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z4987,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,(R Z5640 u114 114),Z2145,Z2145⟩,⟨(R u121 Z2956 121),Z7038,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4327 u102 102),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1388,(R (R Z5141 u84 84) u102 102),Z1388,Z1388⟩,⟨Z2339,Z5866,Z2339,Z2339⟩,⟨Z3373,(R Z7217 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R Z4691 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5262 u102 102) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6743,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3619,Z7495,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3947,Z7831,Z141⟩,⟨Z982,(R (R Z4890 u76 76) u114 114),Z982,Z982⟩,⟨(R u7 Z1990 7),(R (R Z5406 u90 90) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2852,Z6896,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z344 7),(R Z4176 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,(R Z5042 u114 114),Z1193,Z1193⟩,⟨(R u107 Z2216 107),(R (R Z5732 u102 102) u114 114),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3046 121),(R Z7072 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,Z4464,Z599,Z599⟩,⟨(R u93 Z1490 93),(R (R Z5172 u84 84) u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2428 107),Z6114,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3427,Z7299,Z3427,Z3427⟩⟩,⟨⟨Z788,(R Z4734 u76 76),Z788,Z788⟩,⟨(R u36 Z1723 36),Z5290,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2659,Z6774,Z2659,Z2659⟩,⟨Z3696,Z7534,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7589 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z4768 u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5317 u90 90),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6810,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨Z268,(R (R Z4026 u76 76) u114 114),Z268,Z268⟩,⟨(R u30 Z1081 30),(R Z4921 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u36 Z2042 36),(R Z5494 u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2876,Z6943,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z422 65),Z4239,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1233 u84 84),(R Z5071 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u36 Z2253 36),Z5784,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3211,(R Z7130 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z679,Z4584,Z679,Z679⟩,⟨(R u93 Z1582 93),(R Z5198 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2472,(R Z6546 u28 28),Z2472,Z2472⟩,⟨Z3501,Z7404,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3822,Z7663,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4798 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5366 u90 90) u102 102),Z1879,Z1879⟩,⟨Z2746,(R Z6845 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z315 7),Z4072,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R Z4947 u90 90),Z1121,Z1121⟩,⟨(R u57 Z2093 57),Z5615,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6988,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4291 u90 90) u114 114),Z484,Z484⟩,⟨Z1368,(R Z5099 u84 84),Z1368,Z1368⟩,⟨Z2310,(R Z5841 u114 114),Z2310,Z2310⟩,⟨Z3321,(R Z7192 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),Z4663,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5236 u102 102),Z1614,Z1614⟩,⟨(R Z2504 u128 128),Z6725,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3569,(R Z7452 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,Z7769,(R u65 Z69 65)⟩,⟨Z961,(R Z4861 u76 76),Z961,Z961⟩,⟨Z1937,(R Z5392 u90 90),Z1937,Z1937⟩,⟨(R (R Z2821 u102 102) u114 114),Z6884,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4130 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5008 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5646,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7046,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,Z4359,Z547,Z547⟩,⟨Z1392,(R (R Z5146 u84 84) u102 102),Z1392,Z1392⟩,⟨(R Z2346 u125 125),Z5871,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,(R Z7249 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),Z4704,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5269,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6750,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,Z7500,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z3976 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1023,(R Z4896 u76 76),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5410 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2856,Z6903,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z364 71),(R Z4183 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1200,(R Z5046 u114 114),Z1200,Z1200⟩,⟨(R u107 Z2222 107),(R (R Z5741 u102 102) u114 114),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7077,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4526 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5178 u84 84) u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u107 Z2433 107),Z6206,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3439,Z7304,Z3439,Z3439⟩⟩,⟨⟨Z800,(R Z4743 u76 76),Z800,Z800⟩,⟨Z1732,Z5294,Z1732,Z1732⟩,⟨(R Z2663 u116 116),(R Z6783 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3712,Z7543,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R Z7593 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4777 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R (R Z5341 u90 90) u102 102),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 Z2684 52),Z6818,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z290,(R Z4031 u76 76),Z290,Z290⟩,⟨(R u30 Z1090 30),Z4927,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2054,Z5505,Z2054,Z2054⟩,⟨(R u52 Z2885 52),Z6951,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4248,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u36 Z2257 36),(R Z5817 u114 114),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7147,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z685,Z4631,Z685,Z685⟩,⟨Z1586,(R Z5203 u90 90),Z1586,Z1586⟩,⟨(R (R Z2480 u46 46) u64 64),Z6606,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3517,(R Z7413 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7713,(R u1 Z39 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4830 u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1908,(R (R Z5371 u90 90) u102 102),Z1908,Z1908⟩,⟨Z2757,Z6857,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z319 71),Z4091,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),(R Z4955 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5632 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),Z7003,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4299 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1373,(R Z5119 u84 84),Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5854 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3337,Z7198,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),Z4671,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,(R Z5241 u114 114),Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z6732,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3606,Z7469,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,Z7799,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R Z4866 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5397 u90 90) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2836,Z6888,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4147 u84 84) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5015 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2175,Z5651,Z2175,Z2175⟩,⟨Z3018,Z7060,Z3018,Z3018⟩⟩,⟨⟨Z553,Z4439,Z553,Z553⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5151 u84 84) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2384 126),(R Z5990 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z7266,Z3388,Z3388⟩⟩,⟨⟨Z771,Z4716,Z771,Z771⟩,⟨(R u65 Z1700 65),Z5273,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2623 52),(R Z6754 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3663,(R Z7512 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z3988 u76 76) u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1049 u29 29),(R Z4904 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2012 71),(R Z5415 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2860,Z6909,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z368 71),(R Z4192 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1206,Z5053,Z1206,Z1206⟩,⟨(R u107 Z2228 107),(R Z5750 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7082,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4535 u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5182 u84 84) u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u107 Z2438 107),Z6294,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3447,Z7340,Z3447,Z3447⟩⟩,⟨⟨(R Z807 u76 76),(R Z4749 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5299 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 Z2668 52),Z6789,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3735,Z7553,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z7567,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z4758 u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),Z5305,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u52 Z2673 52),(R Z6796 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4008 u76 76) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1060 93),(R Z4913 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),(R Z5457 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2866,Z6925,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z389 1),Z4215,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R (R Z5062 u84 84) u102 102),Z1222,Z1222⟩,⟨(R u107 Z2236 107),Z5766,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7089,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z653,(R Z4551 u102 102),Z653,Z653⟩,⟨Z1560,(R Z5189 u84 84),Z1560,Z1560⟩,⟨(R u107 Z2444 107),Z6366,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3469,Z7372,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,Z7613,(R u65 Z28 65)⟩,⟨Z873,(R (R Z4786 u76 76) u90 90),Z873,Z873⟩,⟨(R u36 Z1833 36),(R Z5347 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2735,Z6831,Z2735,Z2735⟩⟩,⟨⟨(R Z298 u102 102),(R Z4046 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1106,Z4936,Z1106,Z1106⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5603 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2908,(R Z6972 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z452,(R (R Z4272 u90 90) u102 102),Z452,Z452⟩,⟨(R u30 Z1293 30),(R (R Z5083 u84 84) u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u36 Z2262 36),(R Z5824 u114 114),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7155,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4647,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1592 93),Z5214,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2489,Z6715,Z2489,Z2489⟩,⟨Z3534,Z7437,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R Z7744 u28 28),(R u65 Z62 65)⟩,⟨Z938,(R (R Z4851 u76 76) u102 102),Z938,Z938⟩,⟨(R Z1920 u102 102),(R Z5377 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2767 u125 125),Z6864,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4112,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z4984,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z5637,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z7023,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z514,(R Z4307 u90 90),Z514,Z514⟩,⟨Z1381,(R Z5126 u84 84),Z1381,Z1381⟩,⟨Z2332,(R Z5860 u114 114),Z2332,Z2332⟩,⟨Z3355,Z7207,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z736 71),(R Z4686 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5258 u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),(R Z6738 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3612,(R Z7491 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3895 u76 76),Z7811,(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z4883 u76 76) u114 114),Z976,Z976⟩,⟨(R u7 Z1984 7),(R (R Z5403 u90 90) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2849,Z6893,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4168 u84 84) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5034,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,(R Z5715 u102 102),Z2186,Z2186⟩,⟨(R u57 Z3031 57),Z7068,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z564,Z4455,Z564,Z564⟩,⟨(R u93 Z1484 93),(R Z5168 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2404,Z6030,Z2404,Z2404⟩,⟨Z3422,Z7278,Z3422,Z3422⟩⟩,⟨⟨Z783,Z4731,Z783,Z783⟩,⟨Z1712,(R Z5286 u114 114),Z1712,Z1712⟩,⟨Z2656,Z6764,Z2656,Z2656⟩,⟨Z3675,(R Z7523 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,Z7581,(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R (R Z4765 u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5310,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 Z2677 52),Z6803,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4019 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z4917 u84 84),Z1076,Z1076⟩,⟨(R u36 Z2035 36),Z5470,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2873,Z6939,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z415 65),(R Z4232 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R (R Z5067 u84 84) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2240 107),(R Z5776 u114 114),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3205 126),(R Z7097 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z663,Z4575,Z663,Z663⟩,⟨(R Z1579 u29 29),(R Z5193 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2459,(R Z6454 u28 28),Z2459,Z2459⟩,⟨Z3489,Z7400,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R Z7633 u28 28),(R u65 Z32 65)⟩,⟨Z882,(R (R Z4794 u76 76) u90 90),Z882,Z882⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5351 u90 90),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6841 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4059 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R Z4944 u90 90),Z1114,Z1114⟩,⟨Z2083,(R Z5607 u102 102),Z2083,Z2083⟩,⟨(R (R Z2926 u116 116) u128 128),Z6979,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z461,(R Z4283 u90 90),Z461,Z461⟩,⟨Z1358,(R (R Z5087 u84 84) u90 90),Z1358,Z1358⟩,⟨Z2280,Z5836,Z2280,Z2280⟩,⟨(R Z3263 u125 125),Z7166,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z704 u94 94),Z4655,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1604,Z5218,Z1604,Z1604⟩,⟨Z2498,(R Z6721 u28 28),Z2498,Z2498⟩,⟨Z3550,(R Z7448 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R Z7750 u28 28),(R u65 Z66 65)⟩,⟨Z943,(R (R Z4856 u76 76) u102 102),Z943,Z943⟩,⟨Z1925,(R Z5381 u90 90),Z1925,Z1925⟩,⟨(R u126 Z2800 126),Z6869,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4126 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z4989,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,(R Z5641 u114 114),Z2151,Z2151⟩,⟨(R u121 Z2957 121),Z7039,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4331,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1389,(R (R (R Z5142 u84 84) u102 102) u114 114),Z1389,Z1389⟩,⟨(R Z2342 u125 125),Z5867,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),Z4695,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5264 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6744,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,Z7496,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3955,Z7843,(R u36 Z161 36)⟩,⟨(R u52 Z983 52),(R (R Z4891 u76 76) u114 114),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1992 7),(R (R Z5407 u90 90) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2853,Z6897,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z361 71),(R Z4177 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1194,(R Z5043 u114 114),Z1194,Z1194⟩,⟨(R u107 Z2217 107),(R Z5736 u102 102),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7074,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4467,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5174 u84 84),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2429,Z6178,Z2429,Z2429⟩,⟨Z3428,Z7300,Z3428,Z3428⟩⟩,⟨⟨Z794,(R (R Z4735 u76 76) u90 90),Z794,Z794⟩,⟨(R u36 Z1724 36),Z5291,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2660 u116 116),Z6779,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3707,Z7536,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7590 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R (R Z4773 u76 76) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1825 36),(R Z5320 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2681 52),Z6811,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z269,(R (R Z4027 u76 76) u114 114),Z269,Z269⟩,⟨Z1082,Z4922,Z1082,Z1082⟩,⟨Z2044,(R Z5496 u114 114),Z2044,Z2044⟩,⟨Z2877,Z6946,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z424 65),Z4243,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1234 u84 84),(R Z5072 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2254,Z5786,Z2254,Z2254⟩,⟨Z3231,Z7140,Z3231,Z3231⟩⟩,⟨⟨Z680,Z4587,Z680,Z680⟩,⟨(R u93 Z1583 93),(R Z5200 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6554 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3503,Z7408,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7668,(R u1 Z36 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4802 u76 76) u102 102),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1885,(R (R (R Z5367 u90 90) u102 102) u114 114),Z1885,Z1885⟩,⟨Z2748,Z6848,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z316 7),(R Z4079 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),(R Z4948 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5626 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2939 57),(R Z6993 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4292 u90 90) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1369,(R Z5101 u84 84),Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),Z5848,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3323,Z7194,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4666,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1620 30),Z5237,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2505 u128 128),Z6726,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3570,Z7454,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z7777,(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R (R Z4862 u76 76) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5393 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2825,Z6885,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R Z4131 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5010 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5648,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7048,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z548,Z4363,Z548,Z548⟩,⟨Z1393,(R (R Z5147 u84 84) u102 102),Z1393,Z1393⟩,⟨(R Z2347 u125 125),Z5872,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,(R Z7250 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),Z4707,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5270,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6751,Z2613,Z2613⟩,⟨Z3649,(R Z7502 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z3978 u76 76) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1044 u29 29),(R Z4899 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1997 7),(R Z5411 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2857,Z6904,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z365 71),(R Z4184 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1201,Z5047,Z1201,Z1201⟩,⟨(R u107 Z2223 107),(R (R Z5742 u102 102) u114 114),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3057 121),Z7078,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z629,(R Z4527 u102 102),Z629,Z629⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5179 u84 84) u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2434 107),Z6258,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z804,(R (R Z4745 u76 76) u114 114),Z804,Z804⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5296,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R Z2664 u116 116),Z6785,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3713,Z7547,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R Z7594 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R (R Z4778 u76 76) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1829 36),(R Z5342 u90 90),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6822,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨Z294,(R Z4035 u76 76),Z294,Z294⟩,⟨(R u30 Z1093 30),(R Z4931 u114 114),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2064,Z5506,Z2064,Z2064⟩,⟨Z2888,Z6955,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z431 65),Z4251,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5078 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,Z5819,Z2258,Z2258⟩,⟨(R (R Z3235 u61 61) u64 64),Z7148,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z687,Z4635,Z687,Z687⟩,⟨Z1588,(R Z5204 u90 90),Z1588,Z1588⟩,⟨Z2482,Z6614,Z2482,Z2482⟩,⟨Z3519,Z7416,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R Z7733 u28 28),(R u1 Z40 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4832 u76 76) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1909,(R (R Z5372 u90 90) u102 102),Z1909,Z1909⟩,⟨Z2758,Z6858,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z320 71),Z4095,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),(R Z4960 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5633,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2947 57),Z7009,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4300 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1375,(R Z5120 u84 84),Z1375,Z1375⟩,⟨Z2323,(R Z5855 u114 114),Z2323,Z2323⟩,⟨Z3341,Z7202,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R Z4675 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,Z5242,Z1640,Z1640⟩,⟨(R u57 Z2512 57),Z6733,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,Z7470,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,Z7803,(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z4867 u76 76),Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5398 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2839,Z6889,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4148 u84 84) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5017,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z5652,Z2177,Z2177⟩,⟨(R u57 Z3019 57),Z7061,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z555,Z4443,Z555,Z555⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5153 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2386 126),Z5998,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z7267,Z3390,Z3390⟩⟩,⟨⟨Z774,Z4719,Z774,Z774⟩,⟨(R u65 Z1701 65),Z5274,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6756,Z2632,Z2632⟩,⟨Z3670,Z7514,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,(R Z3990 u76 76),Z194,Z194⟩,⟨(R u93 Z1051 93),(R (R Z4905 u84 84) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2013 71),(R Z5416 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2862,Z6911,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z369 71),Z4195,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1207,Z5054,Z1207,Z1207⟩,⟨(R u107 Z2232 107),(R Z5751 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3071,Z7084,Z3071,Z3071⟩⟩,⟨⟨(R u93 Z641 93),(R Z4539 u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5184 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u107 Z2439 107),(R Z6310 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3449,Z7347,Z3449,Z3449⟩⟩,⟨⟨Z808,(R (R Z4751 u76 76) u84 84),Z808,Z808⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5300 u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6792,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,⟨Z3737,Z7554,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7568 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R Z4760 u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),Z5306,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6798,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1064 93),(R Z4914 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2022 71),(R Z5461 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2868,Z6926,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,(R Z5063 u84 84),Z1223,Z1223⟩,⟨(R u107 Z2237 107),(R Z5768 u114 114),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3120 u128 128),Z7090,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z654,Z4559,Z654,Z654⟩,⟨(R Z1574 u29 29),(R Z5190 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2446 107),Z6374,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3470,Z7378,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,Z7614,(R u65 Z29 65)⟩,⟨Z875,(R (R Z4789 u76 76) u90 90),Z875,Z875⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5348 u90 90),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2738,Z6832,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z304 7),(R Z4052 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R Z4939 u90 90),Z1108,Z1108⟩,⟨(R Z2080 u102 102),(R Z5604 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2914,Z6976,Z2914,Z2914⟩⟩,⟨⟨Z453,(R Z4274 u90 90),Z453,Z453⟩,⟨(R u30 Z1305 30),(R (R Z5084 u84 84) u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2269 107),(R Z5825 u114 114),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7158,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4650 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u93 Z1594 93),Z5215,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2491,Z6716,Z2491,Z2491⟩,⟨Z3545,(R Z7444 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R Z7745 u28 28),(R u65 Z63 65)⟩,⟨Z940,(R (R Z4852 u76 76) u102 102),Z940,Z940⟩,⟨(R Z1921 u102 102),(R Z5378 u90 90),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2769 u125 125),Z6865,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4115,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z4985 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5638 u114 114),Z2136,Z2136⟩,⟨(R u121 Z2953 121),Z7024,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4308 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,(R (R Z5138 u84 84) u102 102),Z1384,Z1384⟩,⟨Z2334,(R Z5861 u114 114),Z2334,Z2334⟩,⟨Z3357,Z7212,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z739 71),(R Z4687 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5260 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6740,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7492,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3915,Z7812,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z977 52),(R Z4887 u76 76),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1986 7),(R (R Z5404 u90 90) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,Z6894,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z342 7),(R Z4171 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5036 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,(R Z5716 u102 102),Z2187,Z2187⟩,⟨(R u57 Z3033 57),Z7069,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4459,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u93 Z1485 93),(R Z5169 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2423 u43 43),Z6038,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3424,Z7284,Z3424,Z3424⟩⟩,⟨⟨Z784,Z4732,Z784,Z784⟩,⟨(R u36 Z1713 36),Z5287,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2657,Z6771,Z2657,Z2657⟩,⟨Z3677,(R Z7527 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,Z7583,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z4766 u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1822 36),Z5311,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6807,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨Z247,(R Z4022 u76 76),Z247,Z247⟩,⟨Z1077,(R Z4918 u84 84),Z1077,Z1077⟩,⟨(R u36 Z2036 36),Z5481,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2874,Z6940,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z418 65),Z4235,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1230 u84 84),(R Z5069 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u107 Z2241 107),(R Z5777 u114 114),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3207 126),Z7102,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u30 Z669 30),Z4582,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u93 Z1580 93),(R Z5195 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2461,Z6502,Z2461,Z2461⟩,⟨Z3498,Z7402,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,Z7636,(R u65 Z33 65)⟩,⟨Z884,(R (R Z4796 u76 76) u90 90),Z884,Z884⟩,⟨(R u52 (R u36 Z1838 36) 52),(R (R Z5363 u90 90) u102 102),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6843 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4060 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1115,(R Z4945 u90 90),Z1115,Z1115⟩,⟨(R u57 Z2089 57),(R Z5611 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2928 u128 128),(R Z6982 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z462,(R Z4284 u90 90),Z462,Z462⟩,⟨(R Z1363 u28 28),(R (R Z5096 u84 84) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5837,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3317,Z7167,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),Z4659,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5220,Z1606,Z1606⟩,⟨(R Z2501 u128 128),Z6723,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3564,(R Z7449 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7754 u28 28),(R u65 Z67 65)⟩,⟨Z956,(R (R Z4857 u76 76) u102 102),Z956,Z956⟩,⟨Z1928,(R Z5390 u90 90),Z1928,Z1928⟩,⟨(R u126 Z2807 126),Z6874,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4127 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z5006 u102 102) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5642 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7042,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4343,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1390,(R (R Z5144 u84 84) u102 102),Z1390,Z1390⟩,⟨(R Z2344 u125 125),Z5868,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,Z7227,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),Z4699,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5266 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u114 114),Z6745,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3644,Z7497,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z162,(R Z3974 u76 76),Z7847,Z162⟩,⟨(R u52 Z986 52),(R (R Z4892 u76 76) u114 114),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1993 7),(R Z5408 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2854,Z6898,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z362 71),(R Z4179 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,(R Z5044 u114 114),Z1195,Z1195⟩,⟨(R u107 Z2219 107),(R (R Z5738 u102 102) u114 114),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3048 121),Z7075,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z621,(R Z4515 u102 102),Z621,Z621⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5175 u84 84),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2430,(R Z6194 u28 28),Z2430,Z2430⟩,⟨Z3430,Z7301,Z3430,Z3430⟩⟩,⟨⟨Z798,(R Z4738 u76 76),Z798,Z798⟩,⟨(R u36 Z1726 36),(R Z5292 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2661 u116 116),Z6780,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3708,Z7538,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R Z7591 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4774 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R (R Z5321 u90 90) u114 114),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6813,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨Z270,(R (R Z4028 u76 76) u114 114),Z270,Z270⟩,⟨(R u30 Z1084 30),Z4924,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u36 Z2047 36),(R Z5497 u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2878,(R Z6949 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5073 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2255,Z5787,Z2255,Z2255⟩,⟨(R (R Z3232 u61 61) u64 64),Z7145,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z682,Z4623,Z682,Z682⟩,⟨Z1584,(R Z5201 u90 90),Z1584,Z1584⟩,⟨(R (R Z2477 u46 46) u64 64),Z6570,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3505,Z7410,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,Z7698,(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4811 u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1893,(R (R Z5368 u90 90) u102 102),Z1893,Z1893⟩,⟨Z2749,Z6849,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z317 7),Z4083,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),(R Z4949 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2115 121),Z5628,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),(R Z6995 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4295 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1370,(R (R Z5116 u84 84) u102 102),Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),Z5850,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3326,Z7195,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),Z4667,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5239,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2506 u128 128),Z6727,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3572,Z7461,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7778,(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z4864 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1946 u46 46),(R Z5395 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2827,Z6886,Z2827,Z2827⟩⟩,⟨⟨Z334,(R Z4140 u84 84),Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5011 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z5649,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7049,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z550,(R Z4427 u102 102),Z550,Z550⟩,⟨Z1427,(R Z5149 u84 84),Z1427,Z1427⟩,⟨(R u126 Z2377 126),Z5958,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z7254 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z758,Z4711,Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5271 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2619 52),Z6752,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3651,Z7504,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z3980 u76 76) u84 84),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1046,(R Z4901 u76 76),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R Z5413 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2858,Z6905,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),(R Z4188 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1203,Z5049,Z1203,Z1203⟩,⟨(R u107 Z2224 107),(R Z5745 u102 102),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7079,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4531 u102 102) u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5180 u84 84) u114 114),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2435,Z6262,Z2435,Z2435⟩,⟨Z3445,Z7337,Z3445,Z3445⟩⟩,⟨⟨(R Z805 u76 76),(R Z4747 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5297,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2665,Z6786,Z2665,Z2665⟩,⟨Z3715,Z7548,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R Z7596 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4779 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5344 u90 90),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6824,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4042 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1099 u54 54),Z4932,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2076,Z5508,Z2076,Z2076⟩,⟨(R u52 Z2897 52),Z6958,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z436,(R Z4263 u90 90),Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5080 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2259 36),Z5820,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3255,Z7149,Z3255,Z3255⟩⟩,⟨⟨Z689,Z4639,Z689,Z689⟩,⟨Z1589,(R Z5206 u90 90),Z1589,Z1589⟩,⟨Z2484,Z6618,Z2484,Z2484⟩,⟨Z3521,Z7419,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R Z7741 u28 28),(R u1 Z41 1)⟩,⟨Z917,(R Z4833 u76 76),Z917,Z917⟩,⟨Z1911,(R Z5374 u90 90),Z1911,Z1911⟩,⟨Z2761,Z6859,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),(R Z4100 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z4963,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5634,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7012,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4303 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5121 u84 84) u114 114),Z1376,Z1376⟩,⟨Z2325,(R Z5856 u114 114),Z2325,Z2325⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),(R Z4676 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,Z5243,Z1649,Z1649⟩,⟨(R u57 Z2515 57),Z6734,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,Z7479,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,Z7804,(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z4876 u76 76),Z971,Z971⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5399 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2840,Z6890,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z338 7),(R Z4150 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5018,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,(R Z5709 u102 102),Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z7062,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,(R Z4447 u114 114),Z557,Z557⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5154 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6002,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z7273,Z3412,Z3412⟩⟩,⟨⟨Z775,Z4723,Z775,Z775⟩,⟨(R u65 Z1703 65),Z5275,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6757,Z2651,Z2651⟩,⟨Z3671,Z7517,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3999 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1054 93),(R Z4908 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2016 71),(R Z5417 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2863,Z6912,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z370 71),Z4203,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,(R (R Z5057 u84 84) u90 90),Z1210,Z1210⟩,⟨(R u107 Z2233 107),(R Z5752 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7085 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4543 u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5185 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u107 Z2440 107),Z6318,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3454,(R Z7354 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5301 u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R u52 Z2670 52),Z6793,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3738,Z7556,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31427 ok31427)
