import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35630 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309873) (lf 7453376403172240179226) (lf 155653)) (node (lf 86441664369572614550798358) (lf 15301959780) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855787295844155546) (lf 125358553464916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14295802005) (lf 134706147213416) (lf 14295802005) (lf 14295802005))) (node (node (lf 1646729) (lf 3457383) (lf 999890383721447462) (lf 1646729)) (node (lf 15369281669) (lf 98967589650476) (lf 15369281669) (lf 15369281669)) (node (lf 14161584323) (lf 1144050660229972070) (lf 14161584323) (lf 14161584323)) (node (lf 195720049893444) (lf 747672311913824264) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 5436088337) (lf 1116987274648551468) (lf 8781650087062056714310) (lf 5436088337)) (node (lf 97318390243469) (lf 1144046258827952180) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 134699570495500) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856716849) (lf 720652913172807692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237129) (lf 109960223178824) (lf 1237129) (lf 1237129)) (node (lf 20669964324) (lf 8486511185782886891584) (lf 20669964324) (lf 20669964324)) (node (lf 7449862223) (lf 1103503965503078436) (lf 7449862223) (lf 7449862223)) (node (lf 3449251) (lf 855765300040679444) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 3547567) (lf 882806692772347936) (lf 1204359)) (node (lf 10625756950164884652048) (lf 1117024657037197319) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356211743) (lf 15033172054) (lf 35738356211743) (lf 35738356211743)) (node (lf 136354475966664) (lf 5534689829625983565832) (lf 136354475966664) (lf 136354475966664))) (node (node (lf 112709673787525) (lf 3424633) (lf 891813893100847152) (lf 112709673787525)) (node (lf 15503581351) (lf 123156845821996) (lf 15503581351) (lf 15503581351)) (node (lf 55531042086981) (lf 1103458883646619656) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 936849886690279432) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10134659219) (lf 1080962875676033076) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 1144039661892304950) (lf 4228243495) (lf 4228243495)) (node (lf 14027399305) (lf 122055723565076) (lf 14027399305) (lf 14027399305)) (node (lf 2007251) (lf 855785093665898508) (lf 2007251) (lf 2007251))) (node (node (lf 1270031589404983306) (lf 1080976069815566412) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105015777091763) (lf 954873077937373256) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750395977) (lf 108863060230186) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244303) (lf 7453205264187376533526) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 1071944679627227168) (lf 4630618117)) (node (lf 12953329809) (lf 8855301932278463594524) (lf 12953329809) (lf 12953329809)) (node (lf 140200551833775) (lf 16107913328) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195727) (lf 7453160220494521352200) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 647185) (lf 14630838283) (lf 107764488405060) (lf 647185)) (node (lf 101166211170440) (lf 12483723316) (lf 101166211170440) (lf 101166211170440)) (node (lf 125908377182341) (lf 1103486371437723656) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227529) (lf 8191246156226359771144) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46732801122309) (lf 139650191646774) (lf 46732801122309) (lf 46732801122309)) (node (lf 62126769446957) (lf 1523798) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921869) (lf 10067181590) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114783975) (lf 936825695286984716) (lf 17114783975) (lf 17114783975))) (node (node (lf 1286173) (lf 139652204945492) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 9150620998433449492552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178595529) (lf 134703463465030) (lf 132505178595529) (lf 132505178595529)) (node (lf 3195163) (lf 101165136936982) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3162463) (lf 936849888703545382) (lf 319495)) (node (lf 8338730055520019054755) (lf 1144037461124186140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389089) (lf 1144046261780742240) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457250336) (lf 7674566185375712411656) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1302663) (lf 1026906486007955484) (lf 7674737351848366751806) (lf 1302663)) (node (lf 26941055131661) (lf 139652607934516) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217821735768159698950) (lf 1103469879031496716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203907735783) (lf 828744804203675660) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283269) (lf 17047175303) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460881) (lf 16107651184) (lf 12953460881) (lf 12953460881)) (node (lf 130305886822541) (lf 1103486373048336416) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204310388927) (lf 7305631310497920057364) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914654638221) (lf 136354072559627) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 8486529206778466173004) (lf 16711622837) (lf 16711622837)) (node (lf 8855446076609906933904) (lf 1103492972534120516) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211559) (lf 720660609754202138) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3506485) (lf 936833391868379162) (lf 286731)) (node (lf 10671579287) (lf 1080990363466727526) (lf 10671579287) (lf 10671579287)) (node (lf 12685107381) (lf 126458065109076) (lf 12685107381) (lf 12685107381)) (node (lf 188022797295638) (lf 5903588682303826657288) (lf 188022797295638) (lf 188022797295638))) (node (node (lf 352267) (lf 3211631) (lf 792726999885283370) (lf 352267)) (node (lf 125906229436549) (lf 12483657772) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235342531) (lf 1144050660901060720) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681093) (lf 7453250292487068925960) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 11879456909) (lf 900818890580885556) (lf 1071978764487688286) (lf 11879456909)) (node (lf 8707709976289488486564) (lf 7822320307239519846454) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 1103469879568367636) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792661942320) (lf 828753600296828940) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1319061) (lf 13422878792) (lf 1319061) (lf 1319061)) (node (lf 99517816152213) (lf 8855464081656258527296) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040730831) (lf 1103486373450989606) (lf 16040730831) (lf 16040730831)) (node (lf 3178761) (lf 7453376399873705295892) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3227975) (lf 999900283084193824) (lf 1335435)) (node (lf 10805829789) (lf 94568469331996) (lf 10805829789) (lf 10805829789)) (node (lf 106115691405471) (lf 139653412601942) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410684874907) (lf 828743704423596040) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 95118293049477) (lf 3539321) (lf 7305766433879904206896) (lf 95118293049477)) (node (lf 11879637157) (lf 125355869110316) (lf 11879637157) (lf 11879637157)) (node (lf 125907571876035) (lf 1103464381204840456) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846534) (lf 7231979435594699227144) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10403111059) (lf 139650056749067) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 17047142454) (lf 12819243183) (lf 12819243183)) (node (lf 1486229663507824650) (lf 1103473178237517846) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 2023603) (lf 999900281742016524) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 119860995194891) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107859607) (lf 1117002666804428872) (lf 101717107859607) (lf 101717107859607)) (node (lf 62128917192777) (lf 134702523875376) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178773) (lf 6493992586751244533782) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 765702103586127908) (lf 9463472261)) (node (lf 8265006124671624773776) (lf 8855337961075482624028) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588751548574) (lf 139654621511800) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202833862815) (lf 6272586614173472079880) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 385055) (lf 131950455947275) (lf 108864000032838) (lf 385055)) (node (lf 10994466657705893576714) (lf 7822320306140008218676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8412670170696942895236) (lf 1103492968507588616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177957) (lf 909801898499457032) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147925139) (lf 116560715898964) (lf 12147925139) (lf 12147925139)) (node (lf 11879702701) (lf 136354073100408) (lf 11879702701) (lf 11879702701)) (node (lf 1495239061920104460) (lf 12349292570) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2039929) (lf 5903633724897170210836) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 1106006) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297269) (lf 17047289928) (lf 136901614297269) (lf 136901614297269)) (node (lf 114912724066449) (lf 134705074077790) (lf 114912724066449) (lf 114912724066449)) (node (lf 3440925) (lf 882787997316579350) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1368199) (lf 3342687) (lf 8191210143922015158310) (lf 1368199)) (node (lf 55528894341157) (lf 9150611967044938924060) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118384) (lf 1144040764490956900) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321377) (lf 6272631650169745866760) (lf 15101321377) (lf 15101321377))) (node (node (lf 1695903) (lf 10470121500) (lf 7674737355146901635140) (lf 1695903)) (node (lf 1351106279510458380) (lf 125356405981236) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 127007486173379) (lf 1103475376589717516) (lf 127007486173379) (lf 127007486173379)) (node (lf 140203907735727) (lf 5903651734897633214476) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256632915856606773254) (lf 954868683179196480) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8855301943827497320592) (lf 139654621249656) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1062962225558880396) (lf 1103496268653133856) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140204243271870) (lf 6493992585651732906004) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 846763051944411276) (lf 1026943869403299936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2039993) (lf 1144040762880344140) (lf 2039993) (lf 2039993)) (node (lf 14295916691) (lf 1103512763743715396) (lf 14295916691) (lf 14295916691)) (node (lf 3326247) (lf 6494019610548032061466) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548899) (lf 3309887) (lf 7305658338692754096160) (lf 548899)) (node (lf 14966579351) (lf 16107044875) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 131955623329876) (lf 12953559213) (lf 12953559213)) (node (lf 1843413) (lf 6493884492663606050824) (lf 1843413) (lf 1843413))) (node (node (lf 1400971) (lf 3408241) (lf 999900283755282474) (lf 1400971)) (node (lf 56628540137507) (lf 9150485875051465343020) (lf 56628540137507) (lf 56628540137507)) (node (lf 1613893) (lf 16443015204) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 7231916385199915925512) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 11879587985) (lf 119858848129076) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 116560447045686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101532530700077006856) (lf 134702523645972) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132507057660081) (lf 747674510937079820) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1319049) (lf 139651399606344) (lf 1319049) (lf 1319049)) (node (lf 9002857884217955877012) (lf 8855473088855513284672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966972615) (lf 1103503965637296166) (lf 14966972615) (lf 14966972615)) (node (lf 3293449) (lf 909808495569223700) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3408201) (lf 882793494874718240) (lf 1597603)) (node (lf 15100813471) (lf 98966515908636) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117047) (lf 139654083772502) (lf 140200686117047) (lf 140200686117047)) (node (lf 120410617757850) (lf 7674512142180183867400) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 8191246178216592326704) (lf 6346382602072256233604)) (node (lf 11879637129) (lf 131952938975276) (lf 11879637129) (lf 11879637129)) (node (lf 117111747322053) (lf 87970057289736) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 855758702970912776) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161240211) (lf 954863185621057590) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 918844287629230152) (lf 16040452267) (lf 16040452267)) (node (lf 120410282221763) (lf 134702523662358) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108019663920054450) (lf 855760901994168332) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407194820755) (lf 1035944471588290644) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 8855446071655795523656) (lf 105015642742935) (lf 105015642742935)) (node (lf 101553310987325458780586000) (lf 108863462883376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293461) (lf 7305676347593705472022) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 7674737337554715590692) (lf 11074117765)) (node (lf 2886000675) (lf 1144026466007744540) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 9150612004428334268512) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 6125039683181291503624) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1187979) (lf 102265050595339) (lf 114361558171728) (lf 1187979)) (node (lf 102816082649251) (lf 8855337974269622157364) (lf 102816082649251) (lf 102816082649251)) (node (lf 47833655337027) (lf 122054918258696) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676909) (lf 1071931485487693832) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312389) (lf 123157785665632) (lf 10537312389) (lf 10537312389)) (node (lf 16174686383) (lf 1080987068354396256) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323595) (lf 114359544709146) (lf 130306155323595) (lf 130306155323595)) (node (lf 25233924200) (lf 675621314945531924) (lf 25233924200) (lf 25233924200))) (node (node (lf 1279039888305586188) (lf 17046757462) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1515703) (lf 116561923440716) (lf 1515703) (lf 1515703)) (node (lf 132506252353737) (lf 134706147819630) (lf 132506252353737) (lf 132506252353737)) (node (lf 3490079) (lf 936831192845123606) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205138888510980100) (lf 3490145) (lf 7453376409769309945894) (lf 9740205138888510980100)) (node (lf 15369281699) (lf 9150620974244193681436) (lf 15369281699) (lf 15369281699)) (node (lf 869298094524989600) (lf 9150666049822886068324) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504023779) (lf 7674584199774221926408) (lf 15504023779) (lf 15504023779))) (node (node (lf 1140957193) (lf 139648446816284) (lf 909834883848290372) (lf 1140957193)) (node (lf 103915728511147) (lf 126455917625396) (lf 103915728511147) (lf 103915728511147)) (node (lf 1035941177416278150) (lf 1103489670241091596) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1144046262788341934) (lf 7305604284502109274124) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12282159251) (lf 12885426183) (lf 12282159251) (lf 12282159251)) (node (lf 12148170899) (lf 1144024269400375360) (lf 12148170899) (lf 12148170899)) (node (lf 5436465223) (lf 10738270240) (lf 5436465223) (lf 5436465223)) (node (lf 3162371) (lf 7305703368091958116372) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 15033171979) (lf 2214846487) (lf 2214846487)) (node (lf 103916399648939) (lf 9150666036628746534988) (lf 103916399648939) (lf 103916399648939)) (node (lf 1744981) (lf 134703462809670) (lf 1744981) (lf 1744981)) (node (lf 3391789) (lf 7453250302382673575962) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 828759099197227040) (lf 1204357)) (node (lf 53330676293663) (lf 2080775) (lf 53330676293663) (lf 53330676293663)) (node (lf 12684992669) (lf 1144046260975435860) (lf 12684992669) (lf 12684992669)) (node (lf 16711950537) (lf 7674476113383164837896) (lf 16711950537) (lf 16711950537))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 891806191687614506) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 8855392013067104190508) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734412161093) (lf 16443293766) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 855785093397463048) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 12080021511) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 14631223350) (lf 4228259887) (lf 4228259887)) (node (lf 114912455614601) (lf 108861583835156) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507124760752) (lf 765688909446594572) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1269787) (lf 1026932874287022156) (lf 1269787) (lf 1269787)) (node (lf 170428463505446) (lf 17047224384) (lf 170428463505446) (lf 170428463505446)) (node (lf 1712209) (lf 134702523826218) (lf 1712209) (lf 1712209)) (node (lf 3244301) (lf 6272586621870053474326) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 7674755349754201849888) (lf 2483101701)) (node (lf 15100813469) (lf 9150404801462079504412) (lf 15100813469) (lf 15100813469)) (node (lf 105015911309471) (lf 1080989269525135460) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690001951) (lf 5903633718300100444168) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 7527046286980775231620) (lf 109960223064075) (lf 909831590682116158) (lf 7527046286980775231620)) (node (lf 12416589961) (lf 1144046258291081260) (lf 12416589961) (lf 12416589961)) (node (lf 125907571875973) (lf 93467615510536) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642343) (lf 8191237149027105013768) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801122323) (lf 12214919222) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 139651400024136) (lf 1450033) (lf 1450033)) (node (lf 981896882577490058) (lf 1103490770423824406) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 7674737324360576057356) (lf 2007221) (lf 2007221))) (node (node (lf 8043492070650799079562) (lf 1080980467862077524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925158) (lf 9150611991234194735176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912858317001) (lf 134701986414640) (lf 114912858317001) (lf 114912858317001)) (node (lf 3277079) (lf 891813891356016662) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 7305676356389798494246) (lf 13221798021)) (node (lf 15235063971) (lf 139648446414876) (lf 15235063971) (lf 15235063971)) (node (lf 1441187619047604256) (lf 1144040764222521440) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 7010483398720960593928) (lf 1843297) (lf 1843297))) (node (node (lf 1695889) (lf 954848891969896476) (lf 130854232637544) (lf 1695889)) (node (lf 837764100167843978) (lf 116560312827956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 56630687883331) (lf 1103463281961631756) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856897103) (lf 5903633720499123699724) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295408773) (lf 1523723) (lf 14295408773) (lf 14295408773)) (node (lf 16174686381) (lf 1117018064396681316) (lf 16174686381) (lf 16174686381)) (node (lf 130305886871693) (lf 91270202834976) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007229) (lf 7674539170375017906196) (lf 2007229) (lf 2007229))) (node (node (lf 86322065875085) (lf 1785863) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 14631403596) (lf 12953526453) (lf 12953526453)) (node (lf 8855446076609906966728) (lf 1103503967247908926) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3277089) (lf 7231844337501482516506) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122437) (lf 3424613) (lf 8781541983078813581350) (lf 1122437)) (node (lf 11611185285) (lf 17046929436) (lf 11611185285) (lf 11611185285)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 7231871349203642138632) (lf 15504007331) (lf 15504007331))) (node (node (lf 2214731785) (lf 1008900883591462956) (lf 1071964470836527172) (lf 2214731785)) (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 1103496267310956556) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144045712428351662) (lf 7231844329804901122060) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1237141) (lf 139650862735424) (lf 1237141) (lf 1237141)) (node (lf 12550824099) (lf 9150539929242110165056) (lf 12550824099) (lf 12550824099)) (node (lf 6375989323) (lf 12349374500) (lf 6375989323) (lf 6375989323)) (node (lf 3293443) (lf 936849887495585812) (lf 3293443) (lf 3293443))) (node (node (lf 4228112411) (lf 1117015861950873696) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 139652608196692) (lf 105015911276699) (lf 105015911276699)) (node (lf 186922681532436) (lf 134703731245130) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522861) (lf 891813891624452122) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 7674737332057157451802) (lf 286725)) (node (lf 10805829787) (lf 1080989263955099748) (lf 10805829787) (lf 10805829787)) (node (lf 846779546229620890) (lf 8855464092651374805076) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1098995421161226388) (lf 5460866824533992112136) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 1138699) (lf 3178857) (lf 8781650069469870669862) (lf 1138699)) (node (lf 99517413499013) (lf 8855247897879028072492) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 136355548954736) (lf 15235326147) (lf 15235326147)) (node (lf 195720049893412) (lf 8781397851398063046664) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 5436219409) (lf 819754097288069172) (lf 1071965570348154950) (lf 5436219409)) (node (lf 103915728511117) (lf 1144050656874528820) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 9396092940) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454063665) (lf 8781370831999322030092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1515671) (lf 119860190306376) (lf 1515671) (lf 1515671)) (node (lf 20669964308) (lf 123158187999296) (lf 20669964308) (lf 20669964308)) (node (lf 14027448523) (lf 134701181108260) (lf 14027448523) (lf 14027448523)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3457347) (lf 891813892027105312) (lf 1335431)) (node (lf 10625756967207516225564) (lf 139654620831864) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11732417495893667069982) (lf 1080987063388209238) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066955) (lf 5682263782215928414216) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 95118293082253) (lf 3449251) (lf 936849889374634032) (lf 95118293082253)) (node (lf 15503646887) (lf 8855446056262632734764) (lf 15503646887) (lf 15503646887)) (node (lf 55531042021381) (lf 76974940848136) (lf 55531042021381) (lf 55531042021381)) (node (lf 1612349146718330950) (lf 999900281473581064) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 10403094675) (lf 1116991672695062580) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (node (lf 936859236700815496) (lf 134700107366420) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007219) (lf 882806691430170636) (lf 2007219) (lf 2007219))) (node (node (lf 87421711769747) (lf 1117004866834595916) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091751) (lf 116561655005256) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843418185) (lf 1103496269324222506) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260687) (lf 7674566193072293806102) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 7305658340891777351716) (lf 2483200005)) (node (lf 15100813457) (lf 9150449837458353291292) (lf 15100813457) (lf 15100813457)) (node (lf 140200551833759) (lf 16644784248) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862875) (lf 7674521149379438624776) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 253963) (lf 123154362793995) (lf 909835988728627270) (lf 253963)) (node (lf 101166882275464) (lf 105565196386356) (lf 101166882275464) (lf 101166882275464)) (node (lf 8412670172896167502018) (lf 1103489669972656136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738633) (lf 891787499989942280) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182836931262867980292) (lf 105565599621184) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11215908654132681342992) (lf 17047175254) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 42336231399437) (lf 130851950936086) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783927) (lf 8781587004781436207116) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888236565) (lf 14630838358) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288719541) (lf 1144040762611908680) (lf 106115288719541) (lf 106115288719541)) (node (lf 132506252353743) (lf 13289062470) (lf 132506252353743) (lf 132506252353743)) (node (lf 3244315) (lf 1071957876451164182) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3211615) (lf 999900283486847014) (lf 581639)) (node (lf 1351717) (lf 8486529180390187106332) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 126459138850916) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 8191075019440519381000) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433735) (lf 1035913685262712860) (lf 891817186803892286) (lf 1433735)) (node (lf 24741897609229) (lf 123157382692916) (lf 24741897609229) (lf 24741897609229)) (node (lf 113812943986883) (lf 1103472078054785036) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192058063) (lf 7305586270103599759372) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7822230220957683957892) (lf 17047175179) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174817457) (lf 16644522104) (lf 16174817457) (lf 16174817457)) (node (lf 1062963875027697860) (lf 1103489671583268896) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140204310257855) (lf 7674566191972782178324) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 720662262378037388) (lf 17047437447) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581241) (lf 125358016593996) (lf 1581241) (lf 1581241)) (node (lf 8855446076609772716176) (lf 1103496271069052996) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227943) (lf 7305649328194964455450) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 7674584212968361459744) (lf 548875)) (node (lf 12819095707) (lf 1117019160485757030) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 8855473099850629562452) (lf 12685107373) (lf 12685107373)) (node (lf 188022327394326) (lf 6051162634893771505672) (lf 188022327394326) (lf 188022327394326))) (node (node (lf 614411) (lf 3285391) (lf 882806693443436586) (lf 614411)) (node (lf 8412526040113556504708) (lf 105564659515436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 16442785800) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 7674611221371986198536) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14026940557) (lf 918833289090400308) (lf 14026940557) (lf 14026940557)) (node (lf 8707655931444491223180) (lf 109963377180726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101532530700077023300) (lf 90169885884436) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1657386792259289136) (lf 7231871351402665394188) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1220745) (lf 13422362635) (lf 1220745) (lf 1220745)) (node (lf 9002857885867424759972) (lf 9150611986836148224064) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13893198023) (lf 1103489671985922086) (lf 13893198023) (lf 13893198023)) (node (lf 3211529) (lf 7674737328758622568468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3260743) (lf 101165808025632) (lf 1597579)) (node (lf 106113677910173) (lf 8855211860285916020764) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117051) (lf 16107044950) (lf 140200686117051) (lf 140200686117051)) (node (lf 122060489244874) (lf 7231790284410349322248) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 112710479093893) (lf 3187075) (lf 7305793455477668479024) (lf 112710479093893)) (node (lf 12416508069) (lf 9150611975841031946284) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289283) (lf 82472499068936) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 7305766411889671651336) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12013723795) (lf 102266796302390) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 9150666024534118629430) (lf 16040468655) (lf 16040468655)) (node (lf 1486230763019452426) (lf 91269531746326) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1859795) (lf 101164465848332) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 119860995645524) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841255) (lf 14631370824) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750363153) (lf 12349472816) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195157) (lf 7305649325995941199894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 792723701350400036) (lf 11074084997)) (node (lf 1335331) (lf 9150485866255372320796) (lf 1335331) (lf 1335331)) (node (lf 9371810785588751483038) (lf 8486529217773582450784) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612367) (lf 828747002958528520) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 647199) (lf 136348502523915) (lf 1071965575314260038) (lf 647199)) (node (lf 1342096881098178570) (lf 900818887292551220) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8412670172895966150788) (lf 111059801817096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177933) (lf 8191291192222633558024) (lf 16175177933) (lf 16175177933))) (node (node (lf 14295408787) (lf 12483354710) (lf 14295408787) (lf 14295408787)) (node (lf 106114751783085) (lf 17047437498) (lf 106114751783085) (lf 106114751783085)) (node (lf 1495237412451287052) (lf 1103489671180615706) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 25233924200) (lf 828744804740546580) (lf 25233924200) (lf 25233924200))) (node (node (lf 1279039888305635348) (lf 131950455947350) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953526455) (lf 9150666034429723279432) (lf 12953526455) (lf 12953526455)) (node (lf 132506252353741) (lf 14899675230) (lf 132506252353741) (lf 132506252353741)) (node (lf 3473693) (lf 7674737329858134196246) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1630343) (lf 3408225) (lf 7674728331454972461094) (lf 1630343)) (node (lf 10773348923200854310916) (lf 1144039660147474460) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 869299194305118368) (lf 131956697071716) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025113761) (lf 6493992579054663139336) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695919) (lf 1080949681536499740) (lf 8191246189211708604484) (lf 1695919)) (node (lf 1351104630041640972) (lf 8855464075059188760628) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 927851487757353094) (lf 1103478675124649996) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 140203773452495) (lf 6272586616372495335436) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256777031044682629126) (lf 954868679756480523) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282405043) (lf 8486403099391829803072) (lf 12282405043) (lf 12282405043)) (node (lf 1062963875027648652) (lf 114359947362336) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140204243140798) (lf 7305658332095684329492) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 846764701413179532) (lf 1026943867054456843) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105016045559987) (lf 131955086458956) (lf 105016045559987) (lf 105016045559987)) (node (lf 14698569923) (lf 111063962566726) (lf 14698569923) (lf 14698569923)) (node (lf 3162411) (lf 828755800259641370) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 747685506053357600) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (node (lf 12953559197) (lf 136353669906516) (lf 12953559197) (lf 12953559197)) (node (lf 16711852233) (lf 828739306377019400) (lf 16711852233) (lf 16711852233))) (node (node (lf 1663115) (lf 3441009) (lf 101166479114282) (lf 1663115)) (node (lf 56628540203047) (lf 112161729380396) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412128323) (lf 16443113520) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099004218327990436) (lf 7453277314084833198088) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14027071633) (lf 119858847449099) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 9150539923744552026166) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 1103486372243030036) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507124990160) (lf 828755799320117260) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1515681) (lf 954875280248963148) (lf 1515681) (lf 1515681)) (node (lf 9002857885867424645268) (lf 1144040762075037760) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040714439) (lf 134701315325990) (lf 16040714439) (lf 16040714439)) (node (lf 3326217) (lf 936830093333495828) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7674737335355692335136) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 1144013271868014620) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117039) (lf 15034171488) (lf 140200686117039) (lf 140200686117039)) (node (lf 999919527894007962) (lf 8191020976244990836744) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 7526974222789667537028) (lf 85770966892555) (lf 891809490222497840) (lf 7526974222789667537028)) (node (lf 12416589989) (lf 136350985551916) (lf 12416589989) (lf 12416589989)) (node (lf 125907840344261) (lf 1103472077786349576) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 7305793433487435923464) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 100064618528822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 1035937877941076040) (lf 12819226791) (lf 12819226791)) (node (lf 120410416439491) (lf 12349259798) (lf 120410416439491) (lf 120410416439491)) (node (lf 2040053) (lf 7305793435686459179020) (lf 2040053) (lf 2040053))) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322663) (lf 8486529204579442917448) (lf 135802505322663) (lf 135802505322663)) (node (lf 101553901283135817486237712) (lf 1103496269726875696) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162391) (lf 7305703369191469744150) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 8191246171619522560036) (lf 13221601413)) (node (lf 11208532131) (lf 116558702215196) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 1144039664710877280) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621479582) (lf 6272613635771236352008) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 1187975) (lf 864776899422322716) (lf 1071971072872398928) (lf 1187975)) (node (lf 6862972516324592599178) (lf 9150485879449511854132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 56629748359235) (lf 134699302060040) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906480301) (lf 828743704692031500) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147990677) (lf 125356808921188) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607919) (lf 1035953271103864932) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912724082829) (lf 1103503964831989786) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130745) (lf 828747003763834900) (lf 16712130745) (lf 16712130745))) (node (node (lf 88521223397525) (lf 123159933149280) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622839) (lf 9150539935839179931724) (lf 16711622839) (lf 16711622839)) (node (lf 123709085524113) (lf 15973417070) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178785) (lf 999881587628425238) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 7674737338654227218470) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 1144040759659118620) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 1144046262049177700) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 738665112659066888) (lf 15369789635) (lf 15369789635))) (node (node (lf 2214731789) (lf 139648446849052) (lf 936856481612562500) (lf 2214731789)) (node (lf 97318390292621) (lf 8855473082258443518004) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035941177349128326) (lf 1103490769752735756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317645164718) (lf 7674539165976971395084) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12282224791) (lf 12886007872) (lf 12282224791) (lf 12282224791)) (node (lf 12550856883) (lf 112163071557696) (lf 12550856883) (lf 12550856883)) (node (lf 6376005711) (lf 1103475378200330276) (lf 6376005711) (lf 6376005711)) (node (lf 3187075) (lf 792714905257377812) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 15033524320) (lf 4228128799) (lf 4228128799)) (node (lf 103916399648923) (lf 1144046260438564940) (lf 103916399648923) (lf 103916399648923)) (node (lf 22817710148) (lf 1103512763877933126) (lf 22817710148) (lf 22817710148)) (node (lf 3440941) (lf 7674611231267590848538) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 7231916398394055458848) (lf 1335429)) (node (lf 53330676293661) (lf 2080903) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084401006900703232156) (lf 1144050659022012500) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843401) (lf 8190984947447971807240) (lf 1843401) (lf 1843401))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 8781541985277836836906) (lf 81000833945388945089052676)) (node (lf 12282290339) (lf 9150539918246993887276) (lf 12282290339) (lf 12282290339)) (node (lf 55530505183301) (lf 16443375696) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 882806691161735176) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 123157516910646) (lf 7449485359) (lf 7449485359)) (node (lf 14027399365) (lf 1103496267847827476) (lf 14027399365) (lf 14027399365)) (node (lf 132506990543024) (lf 828759097855049740) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10404098780955983101962) (lf 1035940073541779532) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 170428463505430) (lf 8486421118188385828936) (lf 170428463505430) (lf 170428463505430)) (node (lf 62127843434573) (lf 12349423658) (lf 62127843434573) (lf 62127843434573)) (node (lf 3293453) (lf 828747003898052630) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 8781559994178788212768) (lf 4630585349)) (node (lf 106113677893777) (lf 12483526684) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551866551) (lf 139653279334500) (lf 140200551866551) (lf 140200551866551)) (node (lf 1576312652513853470) (lf 828744803935240200) (lf 1576312652513853470) (lf 1576312652513853470))) (node (node (lf 139275) (lf 112159246352395) (lf 104465953521726) (lf 139275)) (node (lf 828759099600830600) (lf 7379517383576880857140) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125908377247941) (lf 1103478674856214536) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243913) (lf 882780300735184904) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 29139004465157) (lf 12214255627) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416622125) (lf 13691732044) (lf 35737416622125) (lf 35737416622125)) (node (lf 981897982089117834) (lf 1103496267982045206) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114800375) (lf 8191246158425383026700) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043618172539944263818) (lf 1117009264881107028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651925142) (lf 1144039663100264520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085573325) (lf 134702926594110) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293463) (lf 909828289865531414) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3359063) (lf 855785095410728998) (lf 1105927)) (node (lf 11476983971) (lf 14631010332) (lf 11476983971) (lf 11476983971)) (node (lf 175926222913568) (lf 131956428636256) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 7231844327605877866504) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302667) (lf 85770967367708) (lf 7305793463174249873470) (lf 1302667)) (node (lf 837765199679471754) (lf 1144030865664933940) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 56630687948871) (lf 81373255860236) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897071) (lf 6051207673089068548108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295670933) (lf 1523851) (lf 14295670933) (lf 14295670933)) (node (lf 106114751766673) (lf 139653279072356) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323589) (lf 1103478676466827296) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941693) (lf 693635713455046676) (lf 1941693) (lf 1941693))) (node (node (lf 103914386186389) (lf 1785867) (lf 103914386186389) (lf 103914386186389)) (node (lf 136902151184565) (lf 8486511192379956658252) (lf 136902151184565) (lf 136902151184565)) (node (lf 8265082710607389065360) (lf 134702925938750) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326241) (lf 7305631313796454940698) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13490004101) (lf 3457381) (lf 7674755353052736733222) (lf 13490004101)) (node (lf 15369347237) (lf 9150666010240467468316) (lf 15369347237) (lf 15369347237)) (node (lf 1450199766641705027) (lf 17047535718) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 1035953273856082082) (lf 7305658325498614562824) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 3288473609) (lf 1008900880973791243) (lf 909835983359918150) (lf 3288473609)) (node (lf 130303739125925) (lf 136351522422836) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 114358605185036) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 7305631306099873546252) (lf 1974385) (lf 1974385))) (node (node (lf 10805764233) (lf 139650862153739) (lf 10805764233) (lf 10805764233)) (node (lf 12550824083) (lf 1144030866470240320) (lf 12550824083) (lf 12550824083)) (node (lf 7449731147) (lf 1103489671851704356) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 999900282278887444) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 139653010219104) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 123159530176596) (lf 105015911211163) (lf 105015911211163)) (node (lf 186922681532436) (lf 134704133898320) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178801) (lf 909828290133966874) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 8191246166121964421146) (lf 548869)) (node (lf 12819112095) (lf 1117018060974129252) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 9150611997831264501844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232641372183) (lf 5534653800828964536328) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 106507) (lf 3309929) (lf 828759099868315690) (lf 106507)) (node (lf 125906229502117) (lf 9150395803058917769260) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 17047617648) (lf 13624729795) (lf 13624729795)) (node (lf 195719848296484) (lf 6494019600652427411464) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 9731940489) (lf 102266662084660) (lf 936859780147445834) (lf 9731940489)) (node (lf 103915460010125) (lf 12483739702) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 1103512759985618956) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657386792662138960) (lf 7674584201973245181964) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10805747849) (lf 1026930675263766600) (lf 10805747849) (lf 10805747849)) (node (lf 169328347742228) (lf 8486529200181396406336) (lf 169328347742228) (lf 169328347742228)) (node (lf 14027448519) (lf 1103478676869480486) (lf 14027448519) (lf 14027448519)) (node (lf 3514795) (lf 8191237155624174780436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3162439) (lf 909828290536620064) (lf 1597575)) (node (lf 10625756967207516225552) (lf 139654620708875) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691405495) (lf 139653009899606) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245066907) (lf 5903624711100845686792) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112710479126669) (lf 3473785) (lf 999900284157935664) (lf 112710479126669)) (node (lf 127005875298467) (lf 9150593961442522431532) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713432342723) (lf 1103463281693196296) (lf 112713432342723) (lf 112713432342723)) (node (lf 1612349146718330918) (lf 101164197412872) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 12013707411) (lf 1116991671687872523) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 131953610063926) (lf 11879702699) (lf 11879702699)) (node (lf 1663051) (lf 1103512760522489876) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 891813890684928012) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 116557292945492) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091735) (lf 9150539933640156676168) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192781) (lf 114360618450986) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293455) (lf 720658410730946582) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 828755800930730020) (lf 4630683653)) (node (lf 15101075617) (lf 900805693153017884) (lf 15101075617) (lf 15101075617)) (node (lf 7084410014100092207262) (lf 2080986) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195679) (lf 675614717875765256) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 385035) (lf 126452897726475) (lf 936857586492899398) (lf 385035)) (node (lf 101166882259080) (lf 8855301945472603127860) (lf 101166882259080) (lf 101166882259080)) (node (lf 7822338331541218279556) (lf 1103490769484300296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 8781541966586139164680) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981046450943836164) (lf 105565599039499) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11216124826914795126800) (lf 125358956822628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535388872717) (lf 93468823470106) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 999876090070286348) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 123154362794070) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 131954818023496) (lf 12416639157) (lf 12416639157)) (node (lf 123709085556937) (lf 134704134553680) (lf 123709085556937) (lf 123709085556937)) (node (lf 3277083) (lf 8191210135125922136086) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122439) (lf 3244383) (lf 101166210678822) (lf 1122439)) (node (lf 29140078338083) (lf 125354795368476) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557171377) (lf 8855473108646722584676) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556703776) (lf 720650714149552136) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1695879) (lf 10470088732) (lf 936853183077679166) (lf 1695879)) (node (lf 26941055082509) (lf 8855446060660679245876) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007083520195) (lf 90169349013516) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192058031) (lf 675616916899020812) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 17047175307) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 2080954) (lf 16174686353) (lf 16174686353)) (node (lf 936861435992506508) (lf 1103490771094913056) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773386943) (lf 720657311219318804) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 846764701413228692) (lf 17047437323) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16711688377) (lf 9150611993433217990732) (lf 16711688377) (lf 16711688377)) (node (lf 14698586323) (lf 1103503967650562116) (lf 14698586323) (lf 14698586323)) (node (lf 3260711) (lf 6272640667264605274138) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3359031) (lf 738678306798600224) (lf 286739)) (node (lf 14966579355) (lf 139653412872294) (lf 14966579355) (lf 14966579355)) (node (lf 12685107357) (lf 9150621005030519259220) (lf 12685107357) (lf 12685107357)) (node (lf 15101239497) (lf 6124949611188743929864) (lf 15101239497) (lf 15101239497))) (node (node (lf 1155211) (lf 3309935) (lf 891813892698193962) (lf 1155211)) (node (lf 1368103) (lf 9150449846254446313516) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 16442884116) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 765686710423339016) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879456905) (lf 954862086109429812) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488486540) (lf 112162400469046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101424440460528091144) (lf 1103473178103300116) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507192107217) (lf 7305658327697637818380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1515669) (lf 1080973870792310856) (lf 1515669) (lf 1515669)) (node (lf 9002857885867424759956) (lf 1144039662563393600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966972619) (lf 1103490771497566246) (lf 14966972619) (lf 14966972619)) (node (lf 3227913) (lf 8191246162823429537812) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1071957877122252832) (lf 1335443)) (node (lf 123705863954589) (lf 9150359765465805717532) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691372719) (lf 16643981398) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060489244826) (lf 7305577260705321746440) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 112711552835717) (lf 3219847) (lf 882802290967740464) (lf 112711552835717)) (node (lf 11208532105) (lf 126455380754476) (lf 11208532105) (lf 11208532105)) (node (lf 125907840311491) (lf 84671522357256) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 7674701293364533772296) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161207443) (lf 900819985864507399) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 12886425664) (lf 11745452199) (lf 11745452199)) (node (lf 113813212455107) (lf 1103475377260806166) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 7305766414088694906892) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 1008922874092453972) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841239) (lf 139652608098376) (lf 105015642841239) (lf 105015642841239)) (node (lf 62127843385361) (lf 1103489672657010736) (lf 62127843385361) (lf 62127843385361)) (node (lf 3227925) (lf 7305658333195195957270) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 936849888569327652) (lf 13221568645)) (node (lf 2617548835) (lf 1144024266984456220) (lf 2617548835) (lf 2617548835)) (node (lf 9371810785588483047582) (lf 125359358771296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202699612319) (lf 7453178234893030866952) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 647215) (lf 810733703893778460) (lf 111063023288394) (lf 647215)) (node (lf 102816082665643) (lf 8486403092794760036404) (lf 102816082665643) (lf 102816082665643)) (node (lf 8412670172896167501956) (lf 1103496267042521096) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177901) (lf 936823496263729160) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670547) (lf 14631256075) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849709) (lf 1035951072080609376) (lf 132503030849709) (lf 132503030849709)) (node (lf 1495239061920055308) (lf 1103490770692259866) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 25233924200) (lf 7231799298206673846292) (lf 25233924200) (lf 25233924200))) (node (node (lf 1279039888305635340) (lf 136348502523990) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953526455) (lf 1144046260170129480) (lf 12953526455) (lf 12953526455)) (node (lf 123709085556881) (lf 16443179112) (lf 123709085556881) (lf 123709085556881)) (node (lf 3490077) (lf 8191246163922941165590) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3440993) (lf 8191237165519779430438) (lf 1122313)) (node (lf 11611185315) (lf 126454307012636) (lf 11611185315) (lf 11611185315)) (node (lf 869299194305052832) (lf 136354743648356) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101206689) (lf 7231862342004387381256) (lf 15101206689) (lf 15101206689))) (node (node (lf 7600842271574581133446) (lf 1116978478555529244) (lf 891820485338775620) (lf 7600842271574581133446)) (node (lf 1351106279510409228) (lf 9150611980239078457396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8486430125394151096454) (lf 12349177868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452463) (lf 828747003226963980) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777044239291965446) (lf 105562176667712) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550840499) (lf 109964048269376) (lf 12550840499) (lf 12550840499)) (node (lf 1695823) (lf 1103503965234642976) (lf 1695823) (lf 1695823)) (node (lf 140203706269886) (lf 747678908983590932) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1302559) (lf 1035951068658057312) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 136353133035596) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698569875) (lf 1103496271203270726) (lf 14698569875) (lf 14698569875)) (node (lf 3195179) (lf 7010528444612839030810) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 828755800662294560) (lf 1106053)) (node (lf 8191210140627843104918) (lf 16643981323) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 17047388244) (lf 12685058221) (lf 12685058221)) (node (lf 1745097) (lf 7231754255613330292744) (lf 1745097) (lf 1745097))) (node (node (lf 1155085) (lf 3457393) (lf 7453376411968333201450) (lf 1155085)) (node (lf 10846928735012479320070) (lf 9150503889449974857772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505150531) (lf 2007224) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 7674638242969750470664) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027202705) (lf 1026919680147488820) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 1144030865799151670) (lf 3288719403) (lf 3288719403)) (node (lf 13490512069) (lf 1103489670777962516) (lf 13490512069) (lf 13490512069)) (node (lf 132507124990128) (lf 7305676342096147333132) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1515657) (lf 112159246434380) (lf 1515657) (lf 1515657)) (node (lf 1499191) (lf 131954281152576) (lf 1499191) (lf 1499191)) (node (lf 16040845519) (lf 1103512761730449446) (lf 16040845519) (lf 16040845519)) (node (lf 3178765) (lf 999880488116797460) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3490121) (lf 8191246169420499304480) (lf 872488965)) (node (lf 10805813393) (lf 7379517370382741323804) (lf 10805813393) (lf 10805813393)) (node (lf 140200686117023) (lf 1035953273251348580) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 666607518621007880) (lf 1826911) (lf 1826911))) (node (node (lf 7527046280383705464964) (lf 98965106622475) (lf 936845486496284720) (lf 7527046280383705464964)) (node (lf 11879620745) (lf 17047060524) (lf 11879620745) (lf 11879620745)) (node (lf 112713432342661) (lf 1103473177297993736) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500755045) (lf 7453367386077380771848) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220629) (lf 119858982346806) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 13423296584) (lf 16040452263) (lf 16040452263)) (node (lf 927853687049044106) (lf 1103486372377247766) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 882782499758440460) (lf 2007269) (lf 2007269))) (node (node (lf 120409073868947) (lf 14227767307) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 125357748158536) (lf 135802505322647) (lf 135802505322647)) (node (lf 101553901350691461298487312) (lf 114361021104176) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211543) (lf 792716004769005590) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 891802893152731172) (lf 11074183301)) (node (lf 11476967587) (lf 10469687324) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028272) (lf 126458870415456) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621381278) (lf 6493974564656153624584) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 1302673) (lf 900805696441352220) (lf 122058139566174) (lf 1302673)) (node (lf 783720904639398026) (lf 1144024268595068980) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 47834058006599) (lf 9127657480) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080994217999302828) (lf 7305577262904345001996) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14295474325) (lf 126456320548966) (lf 14295474325) (lf 14295474325)) (node (lf 12953460909) (lf 15302344804) (lf 12953460909) (lf 12953460909)) (node (lf 130305886871749) (lf 134700510019610) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905708437688) (lf 7231817312605183361044) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223397517) (lf 125358956404836) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622839) (lf 13690912844) (lf 16711622839) (lf 16711622839)) (node (lf 132505178546321) (lf 1103489673596534846) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211553) (lf 6272613645666841002010) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188989884648439812) (lf 3539297) (lf 8191246172719034187814) (lf 1188989884648439812)) (node (lf 125906229436579) (lf 131951865233436) (lf 125906229436579) (lf 125906229436579)) (node (lf 4765294659) (lf 1144050660095754340) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 6494001586253917896712) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288473613) (lf 810742494416699403) (lf 999906876395864132) (lf 3288473613)) (node (lf 130304007577771) (lf 9150620987438333214772) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 108861046964236) (lf 1646665) (lf 1646665)) (node (lf 1144046262788145326) (lf 6493974566855176880140) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 819742003734659206) (lf 12885426187) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388643) (lf 116561118134336) (lf 12282388643) (lf 12282388643)) (node (lf 7449747535) (lf 1103478676735262756) (lf 7449747535) (lf 7449747535)) (node (lf 3195139) (lf 882806691967041556) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 1080987064931844192) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 14227783764) (lf 103916399583387) (lf 103916399583387)) (node (lf 22817710100) (lf 1103496271471706186) (lf 22817710100) (lf 22817710100)) (node (lf 3457325) (lf 8191120065332397817882) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 7305703374689027883040) (lf 1597573)) (node (lf 53330676293649) (lf 2080779) (lf 53330676293649) (lf 53330676293649)) (node (lf 1564735) (lf 1785942) (lf 1564735) (lf 1564735)) (node (lf 2040033) (lf 630578721601978376) (lf 2040033) (lf 2040033))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 936842187961401386) (lf 81000834017446539126980612)) (node (lf 15503515811) (lf 1116987273641639980) (lf 15503515811) (lf 15503515811)) (node (lf 55531042054213) (lf 16443490398) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 891813890416492552) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 12080021515) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (node (lf 114912455598217) (lf 114359142055956) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 7010555458514021908492) (lf 2023669) (lf 2023669))) (node (node (lf 10404098780955983101962) (lf 13690830859) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 170427993604118) (lf 112163608428616) (lf 170427993604118) (lf 170427993604118)) (node (lf 53331750412361) (lf 1103489672254357546) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162383) (lf 7305604289999667413014) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 936836690403262496) (lf 1409392645)) (node (lf 123705863938193) (lf 1116994972639232028) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866543) (lf 15436824678) (lf 140200551866543) (lf 140200551866543)) (node (lf 1576312652513787934) (lf 7231799291609604079624) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 253969) (lf 116557292929035) (lf 891820490707484740) (lf 253969)) (node (lf 101166882275492) (lf 100067638165556) (lf 101166882275492) (lf 101166882275492)) (node (lf 117111747289221) (lf 134702523547656) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 8781532959386884407304) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46731190509573) (lf 12214951990) (lf 46731190509573) (lf 46731190509573)) (node (lf 62126769446959) (lf 1080976073238118476) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679437) (lf 1103503964563554326) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 891789699013197836) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 1117009263874179083) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076626847213796245654) (lf 126457259802696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178595533) (lf 134703329247300) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326231) (lf 936849887629803542) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 3424599) (lf 891813892429758502) (lf 73735)) (node (lf 12013887651) (lf 139652607737884) (lf 12013887651) (lf 12013887651)) (node (lf 106115691421881) (lf 136354475212896) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556818512) (lf 7305631303900850290696) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1433739) (lf 119857236639755) (lf 882809987549134910) (lf 1433739)) (node (lf 1417261) (lf 12080300084) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 1103464381473275916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503521126143398363182) (lf 6272568601973985820684) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117108525670533) (lf 136351925198968) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607917) (lf 15436562534) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724033677) (lf 134702523744288) (lf 114912724033677) (lf 114912724033677)) (node (lf 16376496316) (lf 828750302298767380) (lf 16376496316) (lf 16376496316))) (node (node (lf 103914386186381) (lf 1785995) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515701) (lf 123158993305676) (lf 1515701) (lf 1515701)) (node (lf 8855378520966094717072) (lf 1103490773510832196) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3309861) (lf 7453205266386399789082) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187977) (lf 3506533) (lf 909818391173873702) (lf 1187977)) (node (lf 12148056197) (lf 1144046257217339420) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 9150666050922397696102) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7453232278088559411208) (lf 1876069) (lf 1876069))) (node (node (lf 5435957257) (lf 11543085063) (lf 936857581124190278) (lf 5435957257)) (node (lf 103915460059277) (lf 17047126068) (lf 103915460059277) (lf 103915460059277)) (node (lf 57729796874311) (lf 1103503963892465676) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856913489) (lf 7674566187574735667212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1319063) (lf 918844284206678088) (lf 1319063) (lf 1319063)) (node (lf 6863008549520194945170) (lf 12885606464) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6375989319) (lf 1103490771363348516) (lf 6375989319) (lf 6375989319)) (node (lf 3326211) (lf 101165002719252) (lf 3326211) (lf 3326211))) (node (node (lf 6375596055) (lf 1035953267681312868) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221098) (lf 8855446078252865290324) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14295916741) (lf 1103512764549021776) (lf 14295916741) (lf 14295916741)) (node (lf 3211569) (lf 999900282681540634) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155659) (lf 3473717) (lf 891797395594592282) (lf 155659)) (node (lf 14966595743) (lf 15435874315) (lf 14966595743) (lf 14966595743)) (node (lf 12953559227) (lf 1144039663905570900) (lf 12953559227) (lf 12953559227)) (node (lf 188022797295686) (lf 5682227753418909384712) (lf 188022797295686) (lf 188022797295686))) (node (node (lf 221195) (lf 3342697) (lf 7305703380186586021930) (lf 221195)) (node (lf 125905692565637) (lf 100067101294636) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161600707) (lf 17047683192) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727093284) (lf 828755799051681800) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10805715085) (lf 864790093561856052) (lf 999913473465630800) (lf 10805715085)) (node (lf 6936768500368374268044) (lf 105565330604086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 1103464382010146836) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792662138928) (lf 738667311682322444) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12416458901) (lf 1035937874518523976) (lf 12416458901) (lf 12416458901)) (node (lf 169328347742228) (lf 125357211287616) (lf 169328347742228) (lf 169328347742228)) (node (lf 14966989007) (lf 12349390886) (lf 14966989007) (lf 14966989007)) (node (lf 3547567) (lf 882786897804951572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3211591) (lf 936849888300892192) (lf 1204363)) (node (lf 10625756967207516209168) (lf 8486276978811053899804) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691405487) (lf 139653278367830) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245001371) (lf 6124985639985762959368) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112711552868493) (lf 3506553) (lf 101166881767472) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 8486529189186280128556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853827) (lf 81372987424776) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 1071957875511640072) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 139650057429044) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (node (lf 12175202411205714526218) (lf 1103469879702585366) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023635) (lf 936849886958714892) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 119860995612756) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505339063) (lf 1144030867007111240) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750395921) (lf 134701583761450) (lf 53331750395921) (lf 53331750395921)) (node (lf 3326223) (lf 6272631657866327261206) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3539277) (lf 7231889378995314442276) (lf 4630814725)) (node (lf 123708011454609) (lf 109961632350236) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751548590) (lf 139654084640880) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202833862863) (lf 5903651732698609958920) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 647179) (lf 1105931) (lf 999907981276201030) (lf 647179)) (node (lf 1400875) (lf 9150449850652492824628) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 108860778528776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196226605860044872) (lf 7674755336560062316552) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10537312403) (lf 109963646132296) (lf 10537312403) (lf 10537312403)) (node (lf 11216124835161333678096) (lf 1786042) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1495239061920104516) (lf 134702523695130) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1144050661371723958) (lf 1071933684510949388) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 15944730714125) (lf 126452897726550) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 136352864600136) (lf 12416639157) (lf 12416639157)) (node (lf 132505178579145) (lf 13960151120) (lf 132505178579145) (lf 132505178579145)) (node (lf 3391773) (lf 7305793441184017317910) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1071957877524906022) (lf 1237127)) (node (lf 55528894275619) (lf 8855464061865049227292) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557105825) (lf 9150621013826612281444) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321425) (lf 8781370829800298774536) (lf 15101321425) (lf 15101321425))) (node (node (lf 1433759) (lf 10469212171) (lf 7453376426261984362564) (lf 1433759)) (node (lf 1351106279510458404) (lf 8486529193584326639668) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 127007486189767) (lf 1103473177566429196) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203907735759) (lf 8781325796003048243212) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47832447049751) (lf 900825487650652224) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607889) (lf 1117024661466447984) (lf 132504104607889) (lf 132504104607889)) (node (lf 1062963875027697804) (lf 108862389141536) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140204243271902) (lf 6272631656766815633428) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 846764701413228684) (lf 17047437451) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711688377) (lf 126457528238156) (lf 16711688377) (lf 16711688377)) (node (lf 14295916739) (lf 134703328591940) (lf 14295916739) (lf 14295916739)) (node (lf 3309863) (lf 7305658335394219212826) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 828753601639006240) (lf 548883)) (node (lf 12819095703) (lf 16107233392) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 1144040763417215060) (lf 12953559221) (lf 12953559221)) (node (lf 16711950549) (lf 6272523563778688778248) (lf 16711950549) (lf 16711950549))) (node (node (lf 1269899) (lf 3342703) (lf 936849888971980842) (lf 1269899)) (node (lf 30239724199971) (lf 109962706092076) (lf 30239724199971) (lf 30239724199971)) (node (lf 8338874188302428700867) (lf 16442982432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260036) (lf 828759097586614280) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14026940553) (lf 98965106901044) (lf 14026940553) (lf 14026940553)) (node (lf 8707709974640019669132) (lf 1144026467752575030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101532530700077023240) (lf 1103478675661520916) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 132507191877809) (lf 7674593209172499939340) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458889) (lf 1117002667811340360) (lf 12416458889) (lf 12416458889)) (node (lf 9002839869819446395028) (lf 126456722931776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040714443) (lf 1103496269055787046) (lf 16040714443) (lf 16040714443)) (node (lf 3260681) (lf 891794097059708948) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3342663) (lf 855771897110446112) (lf 1597587)) (node (lf 12953329823) (lf 8486313007608072929308) (lf 12953329823) (lf 12953329823)) (node (lf 106115691372703) (lf 2080854) (lf 106115691372703) (lf 106115691372703)) (node (lf 122060489179290) (lf 7453151213295266594824) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 112711552966797) (lf 3416479) (lf 7674737344151785357360) (lf 112711552966797)) (node (lf 12416589991) (lf 9150620983040286703660) (lf 12416589991) (lf 12416589991)) (node (lf 125908377182403) (lf 1103469878763061256) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 8191210127429340741640) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013756563) (lf 900819990092513334) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 1116998273187381312) (lf 12819226795) (lf 12819226795)) (node (lf 120410416455883) (lf 1103478675795738646) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 7674701295563557027852) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 1026937272333533268) (lf 102815008776339) (lf 102815008776339)) (node (lf 100617327796375) (lf 123158724870216) (lf 100617327796375) (lf 100617327796375)) (node (lf 62128917192721) (lf 1103490772168654896) (lf 62128917192721) (lf 62128917192721)) (node (lf 3277077) (lf 6494019608349008805910) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 101166076461092) (lf 10000375941)) (node (lf 2885984291) (lf 112160655638556) (lf 2885984291) (lf 2885984291)) (node (lf 9371806279240076607646) (lf 8855464099248444571744) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1144037465621479630) (lf 7674539163777948139528) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 81605370723245044590002182) (lf 819740903148535836) (lf 1071967774337515594) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (node (lf 1630279) (lf 1103503963624030216) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 999873891047030792) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 14631256203) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460911) (lf 15033909344) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082885) (lf 108861986488346) (lf 114912724082885) (lf 114912724082885)) (node (lf 3080313) (lf 7305586274501646270484) (lf 3080313) (lf 3080313))) (node (node (lf 1279038238836817932) (lf 136347495612427) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136902151184567) (lf 8486457149184428113996) (lf 136902151184567) (lf 136902151184567)) (node (lf 132505178579089) (lf 1507432) (lf 132505178579089) (lf 132505178579089)) (node (lf 3522845) (lf 891795196571336726) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188959098322862084) (lf 3473761) (lf 882796793409601574) (lf 1188959098322862084)) (node (lf 12148056227) (lf 8855473069064303984668) (lf 12148056227) (lf 12148056227)) (node (lf 869299194036617376) (lf 17047519332) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709957996704) (lf 7453223270889304653832) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1187857) (lf 1116978477548142603) (lf 8781541999571487998020) (lf 1187857)) (node (lf 97318390292645) (lf 1144039661758087220) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035937878814244998) (lf 1103486371706159116) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1144046262788341966) (lf 7231817308207136849932) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10671546515) (lf 119859653435456) (lf 10671546515) (lf 10671546515)) (node (lf 12148170915) (lf 8855337980866691924032) (lf 12148170915) (lf 12148170915)) (node (lf 5436465227) (lf 134700912672800) (lf 5436465227) (lf 5436465227)) (node (lf 1148553160883421374) (lf 6494019607249497178132) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214846491) (lf 15033491552) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559963) (lf 17047322700) (lf 105016045559963) (lf 105016045559963)) (node (lf 981901281160872082) (lf 1103503967784779846) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244331) (lf 7305676349792728727578) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 765699904562872352) (lf 1138821)) (node (lf 1318945) (lf 16644137080) (lf 1318945) (lf 1318945)) (node (lf 12685058205) (lf 9150666041026793046100) (lf 12685058205) (lf 12685058205)) (node (lf 2040021) (lf 7453115184498247565320) (lf 2040021) (lf 2040021))) (node (node (lf 42334217805837) (lf 3482023) (lf 7674737340853250474026) (lf 42334217805837)) (node (lf 10847144907794593103878) (lf 116559775957036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042021443) (lf 16443228222) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820014244) (lf 792708308187611144) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7674638256168252833928) (lf 1035926879402246196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 139650191245366) (lf 3288719399) (lf 3288719399)) (node (lf 14027399367) (lf 1103490770289606676) (lf 14027399367) (lf 14027399367)) (node (lf 1085498367919390896) (lf 7453250294686092181516) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 828750302433935496) (lf 1008918475777507404) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638307581975) (lf 136352327729216) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092566125297862) (lf 1103478677137915946) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195149) (lf 1071938082557460500) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 891800694129475616) (lf 1409359877)) (node (lf 12953329821) (lf 100066027552796) (lf 12953329821) (lf 12953329821)) (node (lf 105015911309487) (lf 15302606948) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690001999) (lf 8781316786604770230280) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 7527046286980976582794) (lf 12483354635) (lf 891817192172601406) (lf 7527046286980976582794)) (node (lf 12416491657) (lf 9150666019036560490540) (lf 12416491657) (lf 12416491657)) (node (lf 125908377215173) (lf 1103475376321282056) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 7674728314962298044424) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 29139004465171) (lf 12214255623) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040583343) (lf 1080973874214862920) (lf 16040583343) (lf 16040583343)) (node (lf 981897982156300426) (lf 1103489670912180246) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 8781532961585907662860) (lf 2007253) (lf 2007253))) (node (node (lf 6862900449933387776138) (lf 14228217940) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7010591510958326464662) (lf 8855464086054305038408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 101553901350691461298454544) (lf 1103503966308384816) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227927) (lf 855785094336987158) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 936838889426518052) (lf 13221666949)) (node (lf 12013838499) (lf 1116978477548617756) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028256) (lf 8855473106447699329120) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144036915530023070) (lf 828750301493461000) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1433745) (lf 918820094950866972) (lf 1071978769453793374) (lf 1433745)) (node (lf 837765199746654346) (lf 112162266251316) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 56630687899719) (lf 1103512759717183496) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 666609717644263436) (lf 1957999) (lf 1957999))) (node (node (lf 12147925125) (lf 1523847) (lf 12147925125) (lf 12147925125)) (node (lf 11879686289) (lf 1080989267377651812) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 1103473178908606496) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 7305604288900155785236) (lf 2007277) (lf 2007277))) (node (node (lf 103914654638235) (lf 126458468032614) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 1117004865827684428) (lf 12953526453) (lf 12953526453)) (node (lf 132506252353681) (lf 1103490773108179006) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244321) (lf 828750302701420570) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188989885118226438) (lf 3391845) (lf 891803992664358950) (lf 1188989885118226438)) (node (lf 12148121765) (lf 136349911810076) (lf 12148121765) (lf 12148121765)) (node (lf 5033730115) (lf 131956831289446) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 828753600028393480) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957261) (lf 954857684640038923) (lf 8781650085962545086532) (lf 5435957261)) (node (lf 103915460059301) (lf 1144040761269731380) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120453701) (lf 111060070252556) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762097385646) (lf 828750301761896460) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805764245) (lf 1116998269764829248) (lf 10805764245) (lf 10805764245)) (node (lf 12282388627) (lf 8855392024062220468288) (lf 12282388627) (lf 12282388627)) (node (lf 5302214727) (lf 134702523777060) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 891813891221798932) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 1080987063388209163) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 14631469140) (lf 105015911276715) (lf 105015911276715)) (node (lf 186922681532436) (lf 122059347443786) (lf 186922681532436) (lf 186922681532436)) (node (lf 3506477) (lf 8781415875692177211418) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 792721502327144480) (lf 1138823)) (node (lf 10625612834976808796176) (lf 2080907) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356211759) (lf 1026943867054456918) (lf 35738356211759) (lf 35738356211759)) (node (lf 2040009) (lf 8781280757807751200776) (lf 2040009) (lf 2040009))) (node (node (lf 81000834017453136196747268) (lf 3408249) (lf 882806693846089776) (lf 81000834017453136196747268)) (node (lf 12282355879) (lf 14631141420) (lf 12282355879) (lf 12282355879)) (node (lf 46734143692805) (lf 2007144) (lf 46734143692805) (lf 46734143692805)) (node (lf 57731273252903) (lf 909828288926007304) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 12080734260) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 9150611981338590085174) (lf 7449468971) (lf 7449468971)) (node (lf 13490495625) (lf 1103503964429336596) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 792710507210866700) (lf 2007267) (lf 2007267))) (node (node (lf 1270030489893355530) (lf 13691347020) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1396149973036613654) (lf 9150503904843137646664) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 62128917192783) (lf 1103490771766001706) (lf 62128917192783) (lf 62128917192783)) (node (lf 3211535) (lf 828750302432985110) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 8781587015776552484896) (lf 2483134469)) (node (lf 123708011454621) (lf 105563585773596) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551866527) (lf 139653413552230) (lf 140200551866527) (lf 140200551866527)) (node (lf 12913153249393488019486) (lf 7305586267904576503816) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 385041) (lf 9060401163) (lf 936856486981271620) (lf 385041)) (node (lf 96768164659336) (lf 9150404814656219037748) (lf 96768164659336) (lf 96768164659336)) (node (lf 125907840311429) (lf 12349145096) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642341) (lf 7674737322161552801800) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801187861) (lf 1116992772206690358) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605713) (lf 14228602964) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388921925) (lf 134700241584150) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130743) (lf 8191291194421656813580) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539877081226) (lf 139652204912724) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651826838) (lf 8855473093253559795784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085573321) (lf 13154844740) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162395) (lf 999900282413105174) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3490135) (lf 909828290939273254) (lf 188423)) (node (lf 15235113123) (lf 123155772080156) (lf 15235113123) (lf 15235113123)) (node (lf 106115691421873) (lf 17047486560) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556818464) (lf 7453205256490795139080) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1695883) (lf 1008892087498440732) (lf 7453376422963449479230) (lf 1695883)) (node (lf 26941055131685) (lf 14631206964) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217785703672605851654) (lf 84671790792716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503521126143398363182) (lf 6493929530858903093260) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117110136348821) (lf 136351925075979) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833297) (lf 139653413290086) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306155323533) (lf 12349341728) (lf 130306155323533) (lf 130306155323533)) (node (lf 140204310388959) (lf 7231844334202947633172) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521223348365) (lf 136354072682616) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 8855446073854818779212) (lf 16711622837) (lf 16711622837)) (node (lf 8855446076609906966672) (lf 108864805060676) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162407) (lf 7674566195271317061658) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490069641) (lf 3539301) (lf 936839988938145830) (lf 13490069641)) (node (lf 15369412773) (lf 1144050655263916060) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 1144046262183395430) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 7674593206973476683784) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604689) (lf 11543085067) (lf 999907975907491910) (lf 3288604689)) (node (lf 130303739125901) (lf 9150666023434607001652) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 122055186694156) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856913457) (lf 8191075021639542636556) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416376969) (lf 954873081225707592) (lf 12416376969) (lf 12416376969)) (node (lf 1482805) (lf 14631305280) (lf 1482805) (lf 1482805)) (node (lf 7449731143) (lf 1103496268921569316) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 7305766418486741418004) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 15301640203) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844221082) (lf 8486529211176512684116) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 117112149942421) (lf 134705073422430) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260721) (lf 7305793443383040573466) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p35630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba900c0612401066e0f7819aa2df10248b75161812245828acc09122b1456e048915aa24b01ac89240b9811a02e205ac08d01691a4639a8690871f1ce41c743918e720e4229ac0930a6914e60498538854f01a415342db81220b6a169c09105a50b5604882d485af024416b511b8122446a16cc09105b113b603584ec82eb019c0ba40b3811a02ca058c08d016102de04680b68d1f1cd434746978e6a1a5a349c7350d251a5639a86948c071cdc301438d8e720e321c9c73907250e2e39c838a8373023c0dc41b7811e06da0dec08f037913be03584ee89e301ac27851418e72450289dc4852275443e034910ea44b0cdc8e651df8d9e1d72037d1df00dd066e043811d0386066a3fac8970fe9471e07d91c6a26319ac898522380ba01ba910c66d0bc113ce03584f2a43f19a41038654a43b102c200519582261772408c86710211f9e393876a8f7f22ac3df479b862e03d48ca82e10f351de600987790fcd486e08d8168a43300bc26552178062132a88ec09122391e8e19886f8852f018414b40cf8f46033a90ac1150b0a03b2909c1152423161c0764a2f945e0272907c34f01d948361a880ec8f5f222c3d7520b88a6087a904c8250f11481e410881f08b548161e883b8a40711e42955201863a46528ffc827107322b441c51fd81220c940764537812614da8fdc35f01d946d606791b502d514ee049853a8b6314142d851f9872e1eea8f9d1f30a7547de01a809ca3eb1e343f74849909216ca8f9c02501d91e9e084871a8f3b1e9c0674073819e1e74455878900e547c602e816a90971e3442551ef8f3a033a8f6c36308d946668cc82968f3702643cd87e6a3d701748f5407780ba01da8f5c03900dd47a607c83170f7546fe2298346a343196c2db47bb80ba1eec43387e7052a003400191a08f7701743c887bb237d46a600980cf23521dd28f3c32b0df1479607585e0905f204c4174a2f945e033a3cfc79f019d478e1958712a3c3476422d51dfa396087a8eec05d01e2026403891db8f1a1e62164c08905911e6e433879aa38b023408483012389476645088188ef71dec426477990ce1de23c2c78510ad475e2f1865e9143228c45047a58f4a033a428c8af10a1475635a8b54a3a7082c22751d18d6a44628e7c471112b041c44a51cd8b1203b23efc1050fbd1fae45587ea8fc7226c3f151cb8fae1e3644d878ca38f01848e351c981d2113a8c4c3810ffb46243a647ed8fda1ff41a251c7806e01ba3cbc8ad0f2d464e8c98344a38b014405851b1847e11c2517c79d11561e52513c0f505ca0d123efc08d009202c23bfca27145e09a4531477b819e1dfc3d347738fbe1f9c3b9877b0f1220b48d847a18f42033a8d8d1b100e520a644d8828a3871f9c433882ca38311e430284e0a37f01bc0008168a37b1e5c3fec8ad0ff946ee04991b98b0603b28dbd1b5019d46ce8d980ce8f6f226c3db51b58f6e226c3d051b38f46450c0b448018ef620028d8c00509bd225604681df11291ece45587b2a35f017c01c80f9232301bc06791910f111f1644587c4a35b20943e951ab91561f7a3e0c8ad0f8120964558824a35322b43cf51a78fa608828d1c0ff234546963ef88ab0fa5468e10f80cf23221f4a0ddc08f03751f96227832908e11ee63dc888b0fc946860b4806f233f1ecc45587888f5722b43d551978122465a89cc093227146763bd87e6a337040410f51998fce033c3bd87a4a32f0cbc16b41bf811e06fa8cac251052906fe09481bea327033c3fd919191561e7244ac04f01611e0e3c188948893023c0df44478892039c223480f8dc21da23c3c787101d457e209915ea31f1cec3aac73307ca1d523c2c785114d4636052856aa3171af43a55189913e200e4578802a30b1ce48c2478191421e0440c8454a30f044c124518586d60e328c1c0eb0ca9460640e878510e2197a8bfc7330ea945f68bb865ea2f744f4019517990e21e1440e8456916310340a99178902b115c1cd8815101b22c440651798e660db41f0838ca2ef2144457886aa2eb086c22b5173846a05540f25171881245c2402c80508ae1e0440c517187ba45be39b836d02b60e328b6c7c910a7228c429516b8e761da242dc8b110b545a61ff840106f20b528b3c7c922cb228c402435386ce0d4c0765163814a08f40f3516184be0cc416a515f847602940f3515d8e3e447a8adc32f05a5456619682d4a2af1b3c25d8562a2ab19742f1c8a1114621b22ecc5d901b2178a8a9c019005e131212bc25704aa100a8a8c3ff0806024412a832f05a9453e21583fea29b1ce41eb840f0715452e2058402a293035406c8650a28f16441088650a28b10443ae44eb80d613aa8a1c88b0f714506204836d071544fe06f80e5006544f612b82590e6144ee035858b09d544e62c6853aa26f1c4c38d832b226b16540765133824e17ba898c587225f081c328486191562182597c0d301c20922546ca8d08162cba896c5870bc144ae0738248a25304441b4512786561bda329c73904fe1a5a327c65301d2193a892c5850a3213aa144c28904ea00ca891c6d30e42448620c875ca23f104c3ae511d86620b5a88dc25b05a544663a68683222f227c43bc8af10ed445639086d30eb9174e093813103c916fe2df85d301d9444e2f385e9006544461a0870aa21f096c19682a6a21b1684885c4d70a15) (ReplayFast.packedGroup 6 0x11125dfc6c30d7e2efa5dbc6b90d7a1ad45db53698d7e1a1c88bd1170e9926669ac80ed011e100a4bed36912fa12744cc5369894212644c253678e0e4d963c188a4a6c71c043f65361806a4d7e2a0809aa5330b8494c525f83ee497a9aec32908894d6e8e18798a6b3024419780eca6af1dd43c551b580be46d2164c25105914d5602c8032a6a719dc3a28730a6a3029c186424f862a093c16f82c8a69f15fc34d84de868f1c041a35325841204a40ba51b78b164c920b6c1f1236e05b29a6c36b082e0e329a5c20b07f60cbc222534987f6456a973d2e70cb94d1e08480b4a68b459440c5343815e07aa9a0c66f0c36177299fc2170cbd4cf643b8682a6770d54238533987be0e3299bc15307194cd613b838aa667056c1ec838ca6631cfc8bf532f824606da996c7c710d54cae24885f2a6531cac3475327865e113237bc5950ded4c9624284ec899b1b2438d44c3898600742665323821602d2990c0530aae4c7e23f84c4a63b1c94348531b90b24c664058380a62f0db4201531590ee1a02989c8510be54c462f28602a61f0a141c8530d87b20e4a985c0af261306b40f4530786c61c52982c72b0d221a3c02c848109894c0e207875ca6030dac1c752ff89761a5297ec6350c594bee97785f4a5f308fc23552f790d6197297ac1ad0c59178e2f1874ea5e719d401952f18eb61c4a977c85725db229c3a752eb86c611c2974c89f0e9d4b9e43588510be94b962488680a5c719d43398032a5c317d42f98135092207ac2b582170b32199296fc5e50c554b76393862aa3f70d348fd52db88161d7296cc6e90dce03b411e92d78bae19ba96ac6e901d94b4e3a792d1a3b2115a11ec23d045a03b2967c34105d14b36955866ea59704fc0e752c987de1d72963c41d08ad4b160c681e4a587095416a52bf8116021495f52c1a56a1f2295fc5a50a914af619c821708d94aee3b183fea573021c04292b78436073295ac8a10e9d4ace2c385d701d94ac62c786f28f97210c3e552af80c220b4414919d00131e840048296a55b022c2bd8836a557023408380eca553457c20980ed011a079a953c47d0a2a13aa952c05301654a8e29b853b08fe15aa92dc11324b54a863cb8826a53f11e42809294a423081c0899210a53b00f402f80f30132223494dc7b30f2902660e48098902300ec07d850700e1108e18c84530f4a2044211529981ea150c0208a2ea52f00ec27d929589be48240385293809202ca948c32b0e1e4a3e2c486f2a51b082409481b6a5171b4c2b45289825e0db40db52878e6244f4019867305154a1622981f300dd4a0e0fd839702d1151607b80410a8a0272940c1b7037604c431547ed85be093c3f6527f8ef20a5a93ec03900e149ee2c38654a4f313cc291527786520da293ac7430ecd49ce24484870e611ee61cb811b24021ee40b45271a35e1312233c4670eb907860f0875ca4df1614276526d8a2e13c2935c419061d49a63738766a4cf1c948bf526586d60e2a931c067041e03b2232c4650eb9498601a85050a8a01c48ed809aa34f1ecc8d3525f823e067292bc44b089a103492b525d8e221d7291cc0f12471496e3358248a4b3084c222525786e6100a92ac3290426484a89ac2132269494e23a84dca4a304840ba5225841e019c912524f8442026c3cb87d4a49b46bc264523f8b2a48fa925c59109e544d619b9134a493164427852478f5a1e62922d1cb0441490e23e92418b2213aa91fc765245548f62c29232a4770e542225239806a488a91bc58509d548d61c08803102e1152919c47d09d548c623e84c4a45f0d0457c522d906e469a424c837109148ae19b86f6a42b485422251f5a3ea0b22914c7c50339489e89e828aa437164c23e84eca42b0cdc3b3520388ea137a185c5d10e350c1e185875b060d47de2e3871a8fdb0c543f682c8a3e3078405851ef8eca0cdc22651e9805a04ac1c6828aa2bb12cc367915d0d1d47763c68076a3871e3491151c18216157405a51bf88fa13228cfd19f244546be24184810e610efe08985da876f0edc39483bea3430a648ccd1c309bd1e6e042879a945f021451748af80c246623b9c0630ee522b60f891ae8b6303f42d848ab8ae64682451c319237d226e0459202912f15e48e0488f810a4772446c1f12435222e0359214910f07c48f8488583e247a2440c08523ed01d602e807480e30174038429580c20a5204ec0850139027e042809e85970224165419d810e06720d0c0870341137e03184de8133021404c44dd80c61372270c06309c10a66030829882d7017c0b5416d80be05b20b4c05f02d1149e04585268a53022c294409b810a026a43cc5a50a8d14ae045852a833f021c0cf485d91462172439c8a310f120fe457883e8fe322bc3f847c7915e1f1a3bbc89b0eed1eb644d87ac906f22ac8f7477191561dc2410c8ab106d207e410881e9017208440547f990421fe23e7c8210f9d0806439820090e321cc438485f90e6217a42bc87310ad21164398844906b21cc41a47cd90e61f3223dc89708f521ee44b88809087225c4214833912e20ca434c89710f5204e409888e90cf204c443484d902621a2411c81310991f76433888c8fb3219c44247d190ce1f723bec88b0fb11dd6456877488f7208c23d42018fa20802009c77d00251dde3bb80128eeb1dd400947718ee2004a037c0f900ba)) (q (ReplayFast.packedGroup 6 0x13ec8645035a17a14048604f3ba18a13ec85f4995a4ba0b0a3d7c0e1004200540ed94030812058a36fc4f5141a01ac03286df0f5e3a74a1d89951eee28163008620932b1ebc03586df00ca3a74a1d90c700ce3ee4034905d0b3a16842d585a909ea28340708135006e046c4ca87890f161e443d987970f56200494190b7140a3c9479d819728220704802c1451fb717c43104f3b80ce01ac7dc8065026a01a482e80d300b600548508317068a0b7405a80b10aae430c045883703ee065c0ea8ff8940b01940358e9d006e0384011809b110207040e481c705ba408c7fc93492822423417090a0932b01940358e9d006e488a3d7c6df00d6019c0c687af1e9e26547e647af8dbe517c0c6850900d61ebc7c749a3806a4d6c04d47af89ea28342d585a10dbe517c31085f10326141407080d300d6008400a80370236265481a90eb0bfa268479d87af0382070c05990050aae18ac0dc47af80d201ac83a8037028a1ebc3c791eb238e414c15990b0934307249234995a8be13d450685a90b421b7c0c686210e6e064c284859901ca038432885e50c0626544d0943f0eb9268601280151342131a4caca05134626543a8889d10b6181a502c75b0bca180c069801528c63f6c2ab80b1081628127edc06b0ace189c4728ef19de23f6c0e38efa9de307240e18ef0a8c71d6c2068a050c4e155c0f149a18e6a1d7436786c91341518698a875082db0e5c190816ca8bf1b7ca23c06500d6331a4cdc6d3015e15aa464c24d10291b7e2d4899b09fa13fc2ce85ab00ca3b047528e3f031a38d408d806509fa01a427f8e811c7e232407280e100d6064c4e586551cba135c0f88a090dbe1d043588321288d51765068620933713fc27e859d0b4216ac0328ec113363a92a23c7651d6150a601280150d961b24263499b80ca13f403484ff1d0238fc2cc80e501c219540c681931c6a397408d81f1102650a475887651da21c4c35086cb133550a602d8397064246cca2384d71189204e3a094288dbf01940348e8100b646cc3ce839710263ac436f87651da1516e8eb8750a3ff47fc2935459881a112aa2bc0e5004a5122a2ac4790a4d514e35086de940b038401086310ace07740db49019202248c1348a04a8a3227c4018380a89f0e5c8d94e23a89a389470181c51c455136a268e09038e391aa26c1c90386381aa25c2690d0d491e04d9247028951263658534a88f22fc8da544580d6019474e84fd1d49510e03580651c6a13f4716544187a64cc294ac01100064a5271fc06b00ce019472284fd1c7d397603580651cca13f472e543f8d96283aa18c40d286150f6364868ea87713fc28290bc879f1cfc1e7917e9d8301ac032943b21fe1424760543b89fe13f476754398da21d7294bc475252d50de43f8682a86b0394070873b0ca944263ae910181ca034c2f086cb0bb5420e880908120ea1a6c8415101a21243fc34e9100a2131a7c3509108941b0fa4a1193c101c2039432a861f286a264450684d713a150d603590c6a867005401186cf0da60a2a9a1c419268550c60d681e4a85f200c1c1542d86720afaa15d385283e20daa14c06b00d21b84358542788121d72a12c06900ce10ec1b983c0a8471ceca10c3e922fd507e20f8398a83b01ac034941b8ce21aba9f1c73b22fd4bde9f192f6902b0c5c45747738ee60a5a0fcc1f703f22052a0cc40b07fd505e126941586460a5aa09c59309d9504608884630cd2092241ec7430ed11f7631284488dbb149c36e87dd1079503e058940d881a1d72a05c10703aa02c2a04c48d0e61501e0968174a80b4b443a8540383b64cbaa00d3fb0e614ffe4298818a7fb091c2e6866ea7f7163c2468534a7f317349fbc23d0cdd4c5698a889ea7eb101c3ae53f38dc24fc63a087668bef17dc9f7c85927db202c1c2534d878e4d329f5c74308621daa9f4c49b0d861a029f3c6bf27ce21a434153e7900e0e129f2c20526b14f8e36093e1893a4c529efc75b27bb079c0f2804f01694f6e338868e8a8f1adc340854727b3211443e531f8d221a3c02c931ea7af0dc40a78390a7ab106436980af06194f4e25484b9006545b60e8916d0bf1486600c9218a633014c05c489390e6224a43fd31910fd4f464018384a79f023404886d1050a0c3a9e6c27707254f2e31a8660a7930b846cd5093a1263cac17090a6901f1d0440753c785ca3c4a9e2c1350be94f0e049808f0c5d4f0639e917ea77f09a41c253bd848a11c29ddc4a10d014ee642b85f29ebb12842f94f538ca21db2769cf5d1ea6071476953ad8d964eb29dbc13f276b0e0c9d9c80b276322a43a753a98826023404793a88f4b15ec36f87dd0f494ebe1349118a75b024c04685cb0acd4eae049808f0c8618ba9d4c23f03cd4e9e049808f273d4e962fa93a387064e864058858a73f1794318539d90d21a0294fc577253d4e6e1cd874f0f0e22a29ccc2b508e14c0e39c9302a72f17842b353958f0a17d2779c1c903863bca9c9c41126754e4619c8708a71f014c05a538d84ba097c398538b8e62097c2015389a64610640595387822a177a9c2c061049a1dc29c1c57b08f21a842705381811615e441b537f864207fc3d0537d81ea03fc704537b82ae0e4a9bcc10905e602d29bbc20b07f606da9bac11126e7081407653718aaa1d729b7c111040e03b29b6c59309e14dae102832908c6) (q (ReplayFast.packedGroup 6 0x3cec2ee4ed7842e019402d8ed70f3a4df40798e109daf0c5c76b4f6d8afa07d432c863e9ecb13d407280d30bba1b244be4e2b80021e947154eb789fa3ada4bec4f512f93d6e9b287049daf0c747424e3389f23912715ce3300ca13e40c68e2a9c6701940c68e349c4b008400a861102c51ebe92292228f4b389428387a50f5e06340358f8e8f5f00043d74e2f85ca0272713cf8d21d1389603580010f4a42f40c68f829c431b249ed489780d643b23d7c06b20691e96000806b206a000427d8501031a3e1a211c0671f91000627a80e501a6009400a84230002131430087af09fe14043d28f928f5f019427a8025002a131430080e501a6510c71887a58c22176a000c7af031a14f43d284230afa1ebc27a88290c6a038c07080d300d2016c7128e271c4207f430288970a023e4c7b6855b0a9e15742e5866d1f223b5c7b2875d011603c4a32800102da3d6c7b98f8107de11941b493432501225e29e857d00d2019402d88971c61388603280671c41389e03284230f4a019c71386051c4338842808f509c4f38943d2842309ea389c2808e270a7a15f407280d300d2019c02d8f931eda3d442a785e103fa3e44045847923fe4e0c7cb870f00023dca713c0650a7a15f4034806700b638c471088979c4e153c7178479112e38d2712c42300ca13fc27e8e348ef71dec2da442380d601942118e251f1638cc7164e25831a1eba211c7af0f4a13d4712818d00d620a42ad875d0cda009400a8f6108463d3e30884c4884701940358e2d00ce3d3c07c81fd0cb218d4070853d0a9e15742e58f891daa022c2bc803528ca3d5c21192810382493a211c06500d638b407c80671e9e01a47b580e301a6016c203840b07de0da47bf8f71072e108a712c4f50f4a18d43d780e501a6176c2a78e030bfa18ac30b84bb0b3212444ea89df0d861d4441a850a9c070fa431047af89ea20a424887a501ca034c035806900ca009400a8ffd0ab642c426284c90a7a153c2ae8e251eee3c9470185e1214e1ebc4ca50a780ca18d4034862f134e0b04131827f0bf64fbc4884e0380ca01ac74e80f10cda408c3ae87af1c063fe2712cffd09ea42c43d28e2500ca009400a84c50a9e3a7c29e8ea508f201940338e3b00d239dc2be805b112f1a7c8ff8896907320e42934e258f4a15f47fe84f5004a005485884c50aba153c07280d300d2019c02d8501219a3f048328f2b011607f430280f11c4a178485f8001214d42fe034906500ce3f040128015098a153c866805b0e1e4364191800727053896248861d134a38944e650b180ca01ac30090b11c513ff60328ffd28da42fc750546d9ffa13fca22546b8f7a18fe426863e9ffb01940358e9d1ffa43123c2c7850be5519607c8e02a8bf15f402d81fd0c0a22fc000c0fb062e20dc8da87890002488aa14cded0a0a37722adc0e501a6156ca1485dca80707ec8fc5247881606da883c7c124bd41d603494649e77034c00a9389264638de366875c940b01a4032942c8ffb1ff41c14829804a005439b873509911e9650287a500ca38dc4148667031a3a8a414c7a51c6e20a479d8065031a3a924c9c1ad06e60ffa4bec97d1326126c4d74f3b80ca13f4a2f4829905238de50287a51c6e13ec2838505092201ac79d866721fd3cee035818d1e7538de50287a500d638dc333818d20ea431485fc50121a141d603584ff1ffb14248644f8d8a1243b2794c025002a132436784c49c6f38dc0c68189205138de0358e37031a431a71bc4f509fe14048838e370c0243d271bd0f501f2009400a84c9098a1cd4367853d0aba1d740c687af1ffa380c7944a058f4a38dc7c68a0d00ca28140c690539d4a13e474d4a0589ea28127c6ca0d09ea01ac0c690529c4b38943a84e37905241d43d248298f4a01ac032946c8f4b01ac03287a51c5a20a47c58e338a123e3a712c89f10a217ea414c7a5105201ac7c684f501ca03840698f8f0cce28344fc85e10d7a1ac44f647a5905213d407280d300d2019c3d284ff09f614047c98f871efa3db47a88f950cce230c2f085db0a9e15747c88ed70aee491c01a80f113da1a84a018f969c0707144d147a580ca38a43d281931c491e960328e330f4a199c70147a580ca38cc41484f501ca038450688c3138a1954328862109ae17944f686030f4a380ea218e308f4b019c0328e2103e201a471380e501a6016c2f085db0df61b842a7855d1c6e38bc701832301e61e92414c4f501ca038406980650cb21b7c85f8a0d28d638c471985e10bb6188432885e50c0612eca384007905620a48a187a1000e05aaa38c06500d2389c0358e2d1c6a491ca37c69f28ce282aa35c659217e01ac032946b28db063474e4eb789f23ada75eced109f23af2a35d0bf00ca063475284f500ca42fc50684f9140a3a6aa34c6710d21519e35e86c313f9519603282be906b20d4453546391da086c4bb545f831a3a82a08c32123f142fe85f9075831a41d285fd0750dbe13d407280d300d242fc27d85011f263db47c385e10bb6153c2ae86fb0a7a3e4476b808b0aee11e401a80f128223e5ca1fc3230d421b72a08c0671ea201a47b694038e1e3dcc18b940303263d92a01c05b03e24642923c0e501c21ac285fc06b1a311ac640986548d5b1ac439286aca0eb01ac83a90b19eee14047be507589ea283403590538c42180481ad0350a0e) (ReplayFast.packedGroup 6 0x11e43e885e11f22395c41c87b525063e5c74c81f71c963e044ca4f978f62019402d800100d239dc0338e3b09ea32f42ad8e131e5a14f4164854f1d3e15dc23c8f911cae1f4408d928302d63a643028ea3141a44c431085e50c623e048844f91807a021408d81f10f3a03cc3cc87950f6e1ddc41b828f02d13cb627a80e501a6176c3e8c66d1f21156e2ad80d3002a157479647b1859213d407280d300d613fc2808f9701e203e481a90d11e5640ac2ae866d0bb509ae0698025002a131c05a831f0cfa0b743d887d104d53e5e000803724460b2428084ff09ea0394069806b0f12208481a90d11f2219b42ed853d0a9e43342bb94549f23000409a8f3980ce01940cb4e2783fa18140b542c980d6511c7139035288e00040358e271b820b2401b84f501ca0384069802121921424862855b0cda176c29e855d1e4a03c4911878b0f2e026c0e081c7165e3fe49fa81b6863f034c0128015016613140e0831e9e5b4e243ae4e2783260b22701c31701f6500a6b3c34108b5225e71385050a0e43f23ddc5071bb911de0fd941085930b240358d66863f17c40a242c9863e1b7ca2385090592000407c80371f2e11da36fc6590dbd11de03580671f9d0c7e164831f288e000403590c500ce01ac7e581f1023603e401b84f524461ebc3c586590f5605142f88e02860b07c408d80f9006e016c3c4878b0f1e1ecc41b87ab0efa221c0a282210be2196431b945c85930c7ca23800101f2034c035806900ce00540e081c903860c148398fcb1e72400c0f880b105ba0b248e282f320a2425c8f5824d063a47d2164c02100ce01ac7e5806920e642bc79691c723f21e2487087eb26ee0b2484b4305a88e01ac03385091f9e511c284806b00d241dc00081c1288e142423b81c900d63cf4070802103720c1418f94470002034c00a80b301621eec8e282f30a1214140358f9d112e155c7c890552132022c7d548978a12141444b4f9d80d615cc2b78f910aae189c8754f9180d643ea3ddc1f1004203840db850901f201ac7968f9d1f221eec2b790fa9f3b034c00a80b301621b4c035855728521d727c8c089011642541fd91f921bd3cb60358021062e0c8418e90a926ee421a3ddc1f101f200dc02d919088ef070c0359006860b0c7ca23800100d6034c0348067002a1eec23b81c103863e4428285091e5a3bc47f38fff016602c42ab82fd060a40047f78fe3011615bc7ce8fab863a22b27c8c06b1e72237c8014477863e11dc32c9447000203e401b806b00ce3e447e58f9783e21eba7c8d447000211dc3dd865901f200dc03580670a123cb4911878f0efa08840f881ef1f393cb603588df1e791eee18f84770cde18d43ad9447000204d427a80e1004a008400a809503923cb420681e30892189c2b387bb0a0a3d3c0e480f900d6439c2a089a28f7701ac03387bb1f953cb630e88db11da217e303885f25d9353e3df925e88ef0c7c23b9447000203e401b806b00ce488c3c487bf1a9e3f2c8018f158386497a6a7d447000203e401b92230f121efc03580670dbe353c0cd8f9c9a9f03e401b806b03e21ebc0e18d4e88ef511c03588df08ee3ce42848f3c9e1b038c07083ef088911de00081c911be11dc0f8944701f200dc070806b00d2008447c86df20e61eec0db83f507de425c870831d23f11eee034806b20e607c407c80e301c2008c206841908260b4c84b831d23f21eec91d90e091f307c407c87ae88ef000403580671f723f2c77186df08ed237e07080d3004200540ee9247016111de071806b00ce008c0e488df081a106416988f91f620b841718fb305663eaa18fc31f03e2019c03581f51f9a511c000866700ce01ac07c803709ea039406985db0a7a3f3c2838fc7244615743c58ee30f2e1e7218fc477063e13d4880875d1bbf1cdc39986208af74d6c3ce431f863e13d407280d308ee176c29e9447000203e401b806b24461e2c3cb879d19e90c7e3ac80e501a613d423b85e12202176ca23800101f200dc03580e3002a008c2ae855324461e243c5831f060a503c1698ddf006e01ac034806700b6141c83b8fcf21f6426408d8f90863f1d6407c806b01c6034c02d8015004641d41ac870f281e0b4c18f857b1e1a4ab4873850721f53c368778507220515ee191831d21350c7e035806900ce3eb48389059208641e4045831f0af622b223bd447000203e401b847723861f5a23bc659288e000407c80e100d601a40338021044207040e484771e1a3bc477181b71f2e0fbc1fa8f2d0f723c527cbc06b0002511c23b81c909ea3e5c2ad8f330a0e3cf27cbc06b19e61d7223bc1c3038203840698021002a02cc2ae855308ee3e5c0dc80d3002a02cc2a98ffd0e42199c3154ffd89ea3cea7cbc06b09ea353479d447781a6070400a80b1038603e401b80e100d601a4033805b00420bf4182840b036e40047f18fef1ffe3f9c7ce847723d6046c7c6878a8dbf196c36f4f9188ee3e323cec1c90f393e3604482510ee93e2601e879d81e6026a31fc63f0f393e06070802103ae0fbc0db4f7f8392493a4d0c0f313413dce39586029ee312ec716d3290c0538ae34f831701fe4abc270800b002220523d2c06b00ca38ac3d28eb29c573adc75d84f71d991e9675f85031d8500063d2800100d6019471590531d3938ae3d2806b00ca38ac0c68e2c9e771d7407280d30abe)))) (q (q (ReplayFast.packedGroup 6 0x399427c80651d2e13e403480651d0203fc0f8811b00ca016c18b91b3072e3ac22adc06511751176164800912021ed438887b10326000408d806900ca016c011845d1cbe39f475a8e9303e211d402280ff062e1de43e087970eea3e341268e891cde156c9a48f151c99156e16e82f90132385a22ec7b10592002448087110002038c07085770ab611744be88871cdb1d643ad80d3002a102ca07497d8eb61ed40c9811b09ea0394069806900ca15a42ed86670c2225f473c8e911d720c5c3028e5b1c5707c407f91b492fb1d6c2b4845d12fa0f44786497d826a0194a2681e311b2126446b455b85921ec400489010f6a1c440c9800109ea0394069855b12fa176c880856892fb1ed40c980650cce18444be81f103fa398a4bec97d0eba11e42bb80e300ca008c715853d25160b5473684f91cca01a40328e8108f215dc032805b1f223b5c70d86051ed939b6034806500b639e472d8f911c2938ae03480651eca39e472d8e911d723aec3028e2a92fb01943ab8735198615a44be455b8aee046c27a806900ca156c3338f3b199e32bc65a8cbb1c0f07f430280ff062e46d22adc4f52202156a45ec06900ca3a5c18b8e80907320e43bc455b80ca156c3ae47b59c0e022c03287b50aa622ee75a84f91d911ed63da84f501ca034c03285db1176184479d88bd0932330a703c08500ca385427c8e1c8f6b021c042808901c60384032802100461ed47038e0f07ea0b4c20c81b68f6b021c04580d300ca005446f93890aa639323bcc7b50ef21e7a480c0090f49231603280210382070c9bb8e4e910f0f4422247d3823620dc3d490048f2b1f5c3e987b7106e1de626a816a8e2300243d882c900021e94032855b060a1c3c75e806900d61ab438883e900ca046c034805b06b20acc1ee86970f2a3a0475d8e730d4211d4022824d118a1de4a0b479580ca13e4a3389011cd90c1627a819301ca034c2ee85e109a6199c30e86d30609156e66984f91985134e07180d307c60da2182c0e301c2034c032802108ca1d741b484190606102c0db944d11da236c47586050d8a3b3a135c0651cb613e473240098f62064c16484f509f614041358009060a0c7c818430580120b2428087b1032601a480980090592000401b87b102360c14280819300b63c0407884d305664032182c00904d61ec40c982c900020c142ad80f101f63bd22adc4f5134614f40c9811b01ca034c44391c70f121ecc713855b0f2a3bfc37d8f058cce17824d1c0e501a6009400a8f4f0bb5156e8e3878b0f2e00dc2ad809c910f140480f47958a02471c18b879110020d14780855b85ba046c8e387890f664a0c3c587970a0200dc011809b05c2071c7f0902f2692405a182c0090592140427d87b1032640c2004c26b0592140427d80010f6213d407280d300b60c14004855b0bb6178429e86fb0f2a0c7c2a988870e1e43c487c857708f250fa36ec3230db9221e27a831f21591e5627a80e501a6176c29e850109f61e5407c8f350392268a3cac0f9006e467c27a80e501a6176c2a788290a7a440402d80090a02046c0708e27111a221c9418a0d072a134426a86211f2217f47a286510c621d743ca8f2d1e391e562328f0d1e61156e0f880f9006e046c01280150cb2199c3088f050ab6131429e8f7f0f2a389c7a2455b83e2046c2ad87b70fae08840e48f349e0b03e418f919f0ab7389c87a431f9052156a182c0f904d60b2428084fb000200dc08d84f500d20c143338611063e1e547138d910ab641b23cac0f9233d0c7e333865903e2000408d82c900d20c7c785906d0392469c713431f8cce000416484f500d2009400a84c50a7a046c78890810f3a4a6c7134305806e039406980690bb614f4182831f0a9e3c4483e85278f3a15dc23c87951042149a18fc06920dd0c1607280d30bb601a42ae906e84d70b2400080370f62064c7cb8fab01f20c14135922309fe13ec034906b006e046c27a87890f161ecc41087ab110e0c7c26884d50a7a155c293907a84d73c1407c850109fe13ec01b811b09ea016c8799057244609343c4878b04d61ecc2ab8887220a134404587749e0b016c00484ff0a020acc85a400983e203e408d91c7062e1e243c687b32356221c26b84d500110c1627f85011e0a3d0428084ff00d241fc13180f9006e13d41824f0581f2140427f8037023601a402d8f0520fe134c82b4f0581f213fc07280e100d23c3c78291eb0f121ecc8d58e27110e4a0c79f84d71e5e1954a0b87651e850c1691181c9010a07c407c803702361e2c3c783050f561df418b8321028648d410f44d3810a134a7d5c4ff0a0240f2269c24d09a647ac268935689a7093404280f123d61e243d991ab270a05ac26980c9052d3e5e308865909f613fc28081931f2e42d487984f509fe14040698069002a41fc81e8fb1038207247a0932101620acc88282f320ae022c2bb8fab21393ec60f880f9006e1eba7cec90f09ae245a7cbc3e301f6184432c850109fe13ec01b8193023613d403492230f121ecc879907f207a37ec794928303e222143d7875d21ca0e540e18f0d20113e0610b88710cc93cb622e8f0c932b116c332887110391f46302946b1c4d1ec603287b10fa2511475047d180ca1ec416490530002019403387b11c76046c0348e77197a0b2427a80e501a6016c2ad8e131e5a14f42a78e9f0aee) (ReplayFast.packedGroup 6 0x1132147c253054d09ae37780eb0de105b611b841308d504f602980b0819b1ad4a3040098d425052000c0090592019c032800109f638ca000c7b1019a064c033806500120b2400084f501ca034c09e8e391c7a05b472185db063e14f42a78e051c8200f4293416d801238fa09ec06709fe14047e8850100ce064c2118fa509ea019c18f80e501a6176c29e8501006e03e42bd8ee4819b00241648001019a04f428086670cda019c0b6826b03ea3f4a135c0671f4905b6280866d00ce3e9428084fb09ea019c0b68fc900ce0c7c772416d81f200dc32c81c90f5d04f6032800900ce32aa066c06700ca00240668e3f1c850336164800900ce13fc2808fd0818b075405940c190a221ac33240bf807a3dfa009c7e1052d002616480010f620024060826b017e13f403480651d02000416487b10012030413580bf0326397427a80c1004a00540668611098a14f400082c90f62002413580bf0c3a13f42b8811b02da1344009800105921ec400480c104d602fc08081f109fa15c408d805b018a022c41c40c580ca3b22009c2c90002046c3d88009018209ac05f857109fa033430e84f5004a005430884c502da134408081f10cb2124402d80c5062e0c8c18187bd0fb62234110828f002604f409d83dd12190c0e16481010a7a196427e8571104616d418189bb0e0e0c16989889086074d9c3a5416d820207c432c805b117e27340b587b702da46d43eb8317044a0b4e3c08750819b0b2400087b10012030413580bf0326397400082c90f620024060826b017e13d407280e10dbe271426b860513da283431080cd0b4627d43588ec0819b0b2400087b10012030413580bf09fa1b7c50689f90e9622a440f85fd13da230c08081f10ae21664248811b00b6265c8ab89e905a622f43bd80cd11924da2169c00105921ec400480c104d602fc36f88c309fa046c02d8339019a27ec3a0831d064201944a889d3284a18c41f18eb126963a32066c10103e215c43ca91b3044a0e5c22a40bf89ea064c08d806500b6009400a82d30992131c2f886110c2e14f4066830506063b1c730808b08f2117405f80ff1d2a0acc7668e710d3e010c126927e88bb07c423c85770116046c032845d1d2a0acc7668e710d3e010c1269385115e1ea4190831d028a3ab44628e8a88bb07c423c85770116016c22e430389ea064c1698025002a13243088617019a0c14263853d0236019402d831f1c2e0c0c704430580d2019473f831f1c19033600a84f5004a131c29e84c90be2046c0348065007a03344d08e50819b00f404a801509ea0094263853d0236039407080d300ca016c0668e611cbe17842bb84790df60c1436e8e5526fa11940fe81f703f6398c7238e590caa13843b2888928a6399a36ec06b00d201943878e650d5a51ba182c317064639543878e6685a7064c08d84f500d2019402d8025002a0b4c042803d060a3b1c73f8e610aee11e40f881c901e6033429e84c50be2184430b81450fa61ea43d98771051e2232182c2d309ea20a40c9806500b6268c29e84bb0dba0c14387925d0e220334658471180d201ac35680651ca23a0474181c90d36238c20689548dbb00f403480650dba39442938e7c8dbb025427a806500b6033472a8e5f26fa0c5c2bb847908ca07f4731866728b91386032805b00421e5c7c6809b1ca607049bb446580b6033401e8095010a046c032802123661de41cb87971f1a396404d8e5303824ddca2640cd807a021408d81f101e603343ce42d38326046c27a806900ca016c169831f1346385c7048e0d0a7a0c0e045857708f207c41818e1101fe117618b8838860711e42bb84f5134614f40328069063e383441483051c3a1bec387869f0dba387a169c4f50326046c03480651d8e39fc7308e190aee11e40f887111d2a0b4c0b587bd105e138434f8ecc85a701943028ecb08ba064c0328e6103e201a473f882901c6038401186111e521d7423283031cda0f4416984451d161ee4756471189ea07c40328ec70aee022c0348e7f1052046c02d80ff062e38ac3ca91b30c0a0e541cb8ecb1d5a117432c86110442089479481c308a21d747868e4e88bb20a407280e101a600543288a0d0c4217f425d8631016a237ca1c426b81ca009429a84f5018209ac00487b10326000408d82c900d2019402d853d0aae1c4422e87b51cfe39840f881c901e63e24066c7990f2e1edc3bc816b019a13447c847b5800200f400487b1032603dc72e81f10dbe3dfa22ec0090592019422e471180ca021422ece1909fa3872135c54f1345030600487b10326000408d82c909ea0394069806900ca016c38889010f6a117413581f1110e176c29e8553018239e47488e15062e03fc0e48f890f2e1de2060c4f501ca034c2ed85530a7a07c408d806500b611d402284f91176033406087790f2e1e7470e48bb81ca034c2ed855300ca387407280d30bb614f4034806500b63e44740488783261ed4135811b0cb2199c4438475008a156c0f880650a7a154c45d80c10afa3dfc70d48bb80d2019402d88bb1cea3e4470848bb83e2046c034806501fe3dfc7068e071c35221e0f8806900ca39e47488eb9062e03fc302857d2369156e07280250a691176164800912021ed438887b10326000408d806900ca016c22e855b0aee221c73c8e5b1d223aa418b81f101fe513a443c06509f2)) (q (ReplayFast.packedGroup 6 0x286c049852f05ee386472e8b649c7f29ec09f8c16943714bc298809308160fec3ae871d0ed6286c16781b5081638fa72ec52f01261db470683310b960b6c33780231cb7080c0764e3f9c1200cc2e680a70cde15ac08880590621046608c8e3f169d396636b87149cab0f341db4e5380022422728c27b0d2d393e44f874a9c9b09ec1884e4785fa390e8b383868a3f147c0cb4e41827e17da70bc00111a92626000898892ff00044bf42fd8436072a08cce3f167e38fc17b82fd1c2e046271bc3310e2928ce1ae8a329c2f1664049852f05ee38640cc8d1b158228ec09f8b2d1c2b086c332932d0395342609f821b1a11096e12d832d05b538363b6876b0e821de268dc3551467104470b42fd8036006416d80e7036d0bde06b80d505b600b40db411985fa15ac71f852f0126386408c87350eba0bdc68d8a33182935a639d876a9a37346c5604d618246058a68dc4911476336609f8a8da74617ea519d31d0ed5046629782fd0ad638fc298853d05ba04642088b3f0a622b0451d8a33027e12440cc85fb10b2215c3e788a70396086c3a78a8c9467187c264488f8406092208cc0930eba28cc59f84c909ea4a3416e8119064a0b6c011802d01da058c1018e331c6e00f409f8139111d046670c871d0ed6132427a928d05ba0c4438d82551c360b6c07180e706260cb4019932f023233640a0813f1a36223e447809f0f321edc28a851f198a333c7138ca89a3733bc67c8cfd19d6337470a8ce699b3347c68d8d1319b234946878d070ae603dc0ff870100be2122519c0931c321d7438e876b05ba28cc1928e0c9467386494682db004600b412d80ed02c607b41018e371c6600f46b081c9146535866b48d6d1ac2349c6ab80f70ae6017c1908a2e9c1b024c70c875d0e3a1dac38d8e1b1c1938fe17e852f0a62024c20581b507f60b3c3ae871d0ed6286c70480331c7e045413c83109c7f15ac02c8e3d86ae0c4271bcd1f1a36196c6844e3399f233f432d8ce09c5f32d41cb8ca885fb14bc29880930aae154c05680a705fa27bc5a78e09859a06cc07642fd85fa382459f4e19865e4ddc105802101d9382604981b5059e26cc01942fd85fa0bcc04a81991c1238640da8a3b1c5704fc96587c91c3f214c2fa4e19a6ee06643ae87330e3a1dac70c8e1f17322d8c96092b714f1387e04982cd0366377c076806500d6148a70dc3310de938669bb8e1787c611a2704ce09036a2b0270ac061020607fc1cb8573236538363b68afc9c13024c48d8033059e2b02703c6b3286d381610881749aa304848f4479b80c21e6a05fc0f3017d151e24d8546868f040c1a34d4580c24dfa36ec5990db900fe01f8e2e99ef01847c64cdf8a023ada5dfc6b5177d32ae1949374813300f404c4c67881a4c2a5e0c6cb23ed2ede07b92609157040445548a381fe228a447c035111d2ece20b93368f3b00f43ce4b5381f64df24ffc40f266527ee359868293f3084c8f749f582164e224f6c20724b5223602f888c910303c444049e9880e453a3dec36d0f7904c6106813093a710549e749c582a64d324d1c32d2235198605980530cc126862ac82ff133b183c4be80b4932f0144145498b8a6e14d42f2847f0c050b6629b85350062122c97a82d892fb006c00e890185aa03ac29a48df8ece1db439383fb0c5923163508772917b06b431748998eb6221e0d6886f8c5a1cbc2014661803a013c98885388c1f035c06c82d5006214d2175c60f123a221c04580850112284433086c913fe09a417587f30fee4594422854b13b6124425089b50bca22f23fcc595066203b23e5d1670705198650886cd11fd183e48e860f0ff2210c43788470f9e18d44ed88df11ce1f2c4378635110e14f404380850b4a198410b8899118a337c9ef810b1aa1237e4438087010a073c09f89b50c2227c4464c5a50cb91fe64ed87f9110d23160d689589133021c042808913b625640d68d4505fe337a3fcd2bf0f9727c43218a1c8c1f24743fc860f11322562307c88711ce25d430789f1257e1f2c95c4899910e14f44ed81ad0c5a18bc39385eb0a6a163c3b38a1c8ff3247437d88870eb6022c04288c513e2169495f8847108a1f3c3fc88991192256450e842b12021db43b587290e82453c1fe81d50ef233da464c8c911bd254639483fc920310ac3ad876d08da1b5c9c848df8eb6021c042808911ce28744ac88ff039a10ac95e82e891931d6c043808511ce28744ac81cd0856085c1aa846c918b2474307c8870c1e26d4462861b1315231604580850b4612642a488c39082214c2f9460f910e1834307808b010a262c50a85a30d8a15243a888a1108122f63018135070d22ee450874c915f08fc3374889835a149a443c8870d9e2672443c9ff107223fc369899c90730224042826905d61fcc8b2838090530dcc1dc47e18922148a3eec73d0ea91f4e218883c8f7b10241fe47b9820e47c23dac72d0d5d1ec638593650ea11ebe39783bc8f2b00dc942477b86da10241ff47798b1e0cc43794773a52a1dca388c05502c51bc635f86b916a51bbe35f86b918c51b7e36086bb0d8a319a36ec4ff112d1ac635986c10d7e2f022dacbb9176e2eca098c1310fb915ee08292928a4f179431644e18e6246bc232c67900651176227844d080e100a211c25b22b10f86225927508890c7e1f0917e8607106471b42c9841e) (q (ReplayFast.packedGroup 6 0x1d144144eb9826a4bea738c7270c5938de14390770a6a00c4684ce3705a92406016802f120133be02880b2850f102c74a8f7f081633bc6848287210241ec4a88eb9083a10fc84a8e70a0f730547bfc40b19de34241439081210e254475c841d087e425483d8f7f027e29dc51f874f113e22a4401881f07021154131833906113dfe97d8f7f18b941ee83d8afaa12b024c77f8535004a03b48fd85d7259a0c32843cd0914f239ce57e813f1ce5420606b80eb069a14d4186801d016541fe13186969c13123433d428799de0a1c704507d827e1154a178816a0f72b8c5188e5f15850a1e1ac82cf1d6a14d4012802f091a0a1c98f50798a6a41de2c190738b1e1c4a838c41d08a90a1e04993d30d1e1a5c2468287006541be1318380a0d7160c80650598af60c4282bceb50a69415610d8fe69d6b160c75a50538bda06d431647858f0a1d3a75cc42b1d71414639489e8a087160c29a4e758d6a1d32736c5990e3538266778d09081639d49f98f0d221e3a549f990431cda38246098bd118121ad406691190936098c5d183591d7b020415f4e099d7a12847048cd914ed3cee79d8808971f03345c74e6da7e6410c7368c00a0872b6481acafb15d22b5c5788f4589420332786c43b0e861daa75ece0917d939d660a840b1d2a2bf46778d09190e38263a78e09113d39b66368e63a76e2992719c4850b1614d2704c8510bea17cc09f8a650942293a684c1ad1ce933be2058119110e231a670c58f0df125464a8876a918f231c5fb8ce119de102c74a8ecb1cc533be670840b1d962bf2670c40b02323384201872325b5338646381b9005e3c3429d4a1ba3f634241398308918f024c08c852f081621bc0d98a1b19c2231c677801501c6358470483fd089a2cbc033806507a2065a704c40b1d2a1c8c704855324ba0c32704c06b00ca18841ac85230aae0c32677c093023214bc205886f036606d42988cee918f102c2e5866f25b61c8c38e83fd118e019c03480e3089a064c1de48c7a3f6231c19b87169a1347ec01980ad061933be8fd8309061a02b4136803299c3102c1ae8ebd0619286e205852f0232024c7658eb9087a4b6c21587210c5a231c00a8d611436186c4c44a1b92362cbc47289b312e634244f748c7a3f64d44076411999c239b408c8959118e286c2058e951e89286e50d8e74918f231c670c9db023127c63808a10918f39d41fd852f0232021404989f10aa64b6c38e8cef0ed638cc4638e09022604546708ceb08a625ea719c3fb0a5e102c04988c71c12044c08a846c93e339d40da852f0a620b3c20581190126231c0198e09015a15ac02c831102221d740428e3313e13c5678a874aa05f4ecc1c24f7f94ee2e5c10d8f7ea03314ec2c1856aa02f03a4226500d8b1e1c62804c0cd18a9401e35f86c1178d40162d48664a00700044c850018002263a4b3c00112cd3ffe3e38fc98c063d0e09a82fc85e306d4167840b0bca382401980a7097a15ac301811505e13b5e5e68c7f0d6e31ca706c20b0895046608c8b471dae04647a18c45083238347e445c98b9203b27fec5990f613f3e0128fce9fcf47843a74f4382323b5c20c80af1e8631127f1c3590621383616680af0832024c2c7853b004a11fc4cd8fe307f638327f1c1e702263f8611480ec9fa70a8c3564f439d723bfc76583fb1e863f4611a81e69f9f039429d4fcd8d1e123429d4fc788763f1a7e5c89f114e214443892e09f931d7438e87669f8f1d0c3b74ed782323b5c5a3487d90ae21f27b6c48d1ed938de1928e369cfb097c73e4fb3a76e296a7d8c6b90e953eae362874a9f2f12cc9ed41298776082409481b89f234e842fa4f8d883a397a7c4d2c105f93dfe20e880507053db623f868e9ecb10ac7064ed79dae04647a24f4f8d7e1c1a7a2cadf17ee296c09f93b5188539be737874f1152207c8ba8a5a9e8714ec01293589e8312cc7284f3f827e29b279dc8570bf13b5e08c8ed718893cd69f785f49c9b0d547264f2f9e5e2e62798c43907753cbe53c80c118293cb653a813f18213c7685190190cb6429276bc7330e761d9c2c7853b0916123476b4f15a7a2227a787c73b24d13c362c785bd06b21c6277fceb724d13bd61c1934508b53b5e39d873107ee1daa765c43f1d713b263e581d09d8f040c4244ec188b647643a64ebd8aa61c6a75cc76b1d6f1c743ae4eb58b1e1c5a08cce6d02313ab619793f926b13a4e97785fa9cdb024c298852f015e3a4c756841903d2079c31685ed1d6a0c4412a80551cd93ad675a8111045247f2756ce930a5e14c40d581a7015e10647568eb706213ab60498eac9d6f3ad41ab91fc9d6b008c07182da9d5b095413c8e6c9d2b1ccc3ae4e93835a448c31642f180aa0c4208cc1191cea0bc459f4e9184aa1a52745c49d0be50bc608c862d1cea0bc45b24e89990a16a45e440c1827e086c06085f49cdb0b6c30cc0e300650bc6560872b0e4e1c8429785311cda44543b382f11cfe1de451d813f25f62d8c12d861909d61aba736d1450ed610745968a3b1cda2d3a73fc5cb0e3539f612a86909cf3215c453918a9ceb18b439092da9ce74bec64344b58b9212d42b54e7197f6294c5ba8e5f182539be5cb8a771cdb086c09f84571ccf4ffc2fa4e63990e39869db8a789cbf086c9694e5d897e0a1c34a4e198b8e386208cca1b0231386625985229437) (ReplayFast.packedGroup 6 0x395a178c5e50c2a262436584bb05e23884301856b009e02c406b810924771be438c520d98ba40bc57151ff823217943168615131214bc36581b30126173c07691ff0dd246ca8ffc1190bca18b48f388890a9e180c09a819918be2e646438f8914f147e68f78032a3ef0ac435651f582aa180a8f8c42307f947be33a868ea3d7076430151e988060ffc19782d4a3cf1cdc36593f4a3c71b0c88c4e2d82aa38b28f0c41d08013b0610d8ec0a3af1cb41fe519f8ad61f7c29150efa3ae1d3a1c2d16510e60e1475a8684a12b1f2c0e7507d88564252839c097256d286e33a82710d210bc636481b308160bc450d5035a5921daa7d9c273059e0c3a7bfc67504e61a42787c3d1118d3bfe14e867904c13b2e027856a8a97025c2a581cf1d6b124409a86029d23179402c80550c050a1e3648f6c82330a1c08c8bf69cdf1b2438949b39d220b521f5c373080908b619c90cc82330a1c46f89b3050e0464399873b1ad23c3c29d85370916123439883eb231904664d982871efe1b2c08c822d136641cc1438b7f050e310c14389b320e63dfc08c8adf1f9e1b2c737853b08fe43bc374803105aa3b2c7d94e6f8b1e3ad477f876d0672103420e8e6f20fa297a7bfc9b327e60a1c7bf9035186e310c8cf91a78d6a30f28cfd3af153d3dfe7bf8536a0e70a1c21590730eda04648cf48df8d92237a8cfc58f0a6d46363658e949d971b2c206940d12a21c8c76589990b9e4632877c53b08fe1b2c7e780930eda10f421f80ed0b9e1c5c084856aa0e7101c215876d12a2163c3748f450a75046636582871f9e024c20581191d963bfc8fd4f7f8d9a3dfa756c4a1093a2e72748c6751d2108b62e5866f20e63f3c049853b2546007408387b9281e502c058872308060ffc1168eaca0ef01642644f7f86b23ad2463c2a31efd0466463811927a93d1601882d493670a1c62248df9eda41dc29d48c3820e02c2351c71d0e3e1aa22fcc7290e5a1aa2143c2870eae1b3436486cb0bf21a8c9f989b3152e2b646008c09238e304a351cc150bf30a1c36586c90d9a1d5c29286a327e626cc44c88c30bf229945278a771e8a29b22fcd3b717da31b42fc8ab29187230c518489991320b642c788dea12b1b2ca2b86cd0eb6024c3b689510b1e1ba430780ec93671cec6b48f0f0ece14d49fd848b0c5a0fe4398484388562542351c2870d961b343518a790d961b2436690948d47240444c438789ae1a8a143c843070e0bb414391b30dd214bc04989b3234d0bb60d9843f0fce18b2143c387108646cc37486d71e764fcc829852f0a620a1c04982ed21de47848e18a5511ca29b452384d70d46467c53b51e1a7e62b3c56e891b15e2135c8f0919f9ad24f8c8a7843f01da173c8cf51e18d462bea8cfc2b30e351a0e26b86830e9d1a8e3a786bd0d07229443d86a285db210c1c38f3b27e60a1c8cf8a311452299453682690702201c43487f50d061a1435b849105d9476610b92c6a33f0e1c42182872386467a8e3c26923a1470e09f93a4a3671db43b387270e3a4b24316519f9e764fcc297809315d2246c578919f1ad210f421f91a781da173c8b3519f95f6033435a8491093a1d3456788a50b8e21ec2b587df0e26148c36b84cf0d45459e1b2871aa2b32bb435b8af4a29f1a5c34884bf25e50e1e1c38c14a2630d8c234511b8436116a884d1e30e3539ce8f3871a870f0a1c4218387220a39cc53c5105881a14bc0d688870c5a1cac397915107fe1a54197855705aa079c2fb802327c943be25990ef0d1e1a5c20681ad1fa31cb48a84e739fa2187473950fb8e8a0ef287cc2630d213f461c3873527ea2e6457e83870e6a4fd462f821b027e070479785f50b323f4442c50ef8966171c2b5868f0fbe1cb470c806b21dd43c63148730a1df1cd4259856b0d1e1a5c395872500a24a1a176ca470b8e2f042b58339012a0bb21c3c3871e7629e2874c3631781439e13490e5a8a21d3a84dc36501d93f4640f845b06721c6a79dc40d035a426a2fbc0a51fa10e1e421828715fa4edc1c38c870e664fd45cc438798de2ad413483870b9619bc10b85f6870f04fc1c3813f1e7612745e48c5f1782086c19c8ef4a1c3510464345f7827e0e1c2fb880909221f342b5809503a1437e2e5866ea19b085c22d50bf8e5e1012858c365241938de2e587129a170a8c9024843850e38dc85890791a16210c52950978e761d9a421c28720f2342c29290bf152e2f446008269012e0e0440387f510860bb484b8548a17f41e456c8d0b850e38dc8588d0b217e293c5148a65094221fe134887f0d0942fe51890b1881a221c77f82d89a170a1c68590b0a0f7152c9ec86849a1704fc85f907b217e0704549826920ee14d4018802f003a0a2c0b18d0aa17f07045548be3012e41dc29a802f003a02e40b18cda8bf3128404b85f8a1631494461cad715022ba425080971186152a71bcc151c6e221c8588a78a16b09a41c04887881a221a858d0b120f33db483c50b1850e4252854c48b2811429ea34909d8d5a0aa438c4853880e3a522fcc13f0a96210442985f8a13317443894901920225f44ce842301260b6420681ad03ce03ac0748533227e18b40f4916904ba1c9c0bb8187046e426284dc62d0e421d7284cc3bd0899425e19c8e6ca12b2bf409f8c6f17de128479d9087a77e2ad2840c58f01d941ee2508a8c9eff))))) (q (q (q (ReplayFast.packedGroup 6 0x98c20e82c723ae1a5243cc6710d2521166228555910e240436791048a973e5c60441cf82321cdc50c85e5111218b40e788431f66152c47284910aaa21146368c8315662e5c30a8bc7200e16a4a258893222121166b48ecb07de4dc22aac1190aaa1794444862d11ca11fc248884320a6024c292884511fa3f3c3a5889f10ee20fc340887917c523f62488737097a12c44c48f6500660de427088fd170e2a2c5b6826923c523f676083411552033455644e18e821382422c47f0922179439b809318d62ac45078269019a31dc3a08845097a3a440298beb012e3392422c03306f213822aac5e5111218b447284910e6e28a453a8a6511fa29dc3098ecb0aaa2112472c8430332180c09a88e5171e185c6368ab3172e09a472348e5945229d45328a3f04d20d049f38a771f1a35a22a5c1191432073c7d988430bca18b40d9819920a6222439b852511ca124425d847f096e13047198ecb0a6a176489f80eb01b20de433a836904921cc43a08e150a96320c5598b97178e30b463c83410436135c80e454b8e9e227c45288a7107e20cc2a58879173a2f545f385a90d8a442a70aca29149e29d451f8a4714aa29b42d2834109ae42ba472c119108622242f2862d03321cdc301813511ca3b2c7e68b8f19062e5c5f685a51c293f365c78a769d971cec6b4909707f25002472c5e50c0604d408c8843111218b40cc9053012614c43678f1d11ca2e3c6418b971c2a16a430a8bc691cb1b3c4728a2914ee29d49ed8a3f14da0d0434786b90cea1ec401985991d953ece42185e518b62a847e68fb3189a09a447e8eb527cd3f364448a5f1542316c7e684bb096e2f7498c85d9175e025c2d18cfa9f9b316c4218b830682222452f85e50c5a066430181351f9a2f7404b90949f9b17943018c5b13de414c04985310d9e3c7462e8e430d1e00cc338804f18aa15ac35c8ffc908b28a453a8a65148e1b042d4944b10ee224488893f5147d073e0e78617190d073e08c8a191112179431681990a4a3f345c7900917de073c53c454b908a1f345f58ab10a9629d2804c4b11eca31bc9d78ab49f9f18547b24fcd823228644448fcd18be3f3c25b93190bb22fbc55a8a791d123ffe04b8cfa9f9f28642f28b8e9f9b179425d8b8e9f131b1435c868f0ce22ef2721c4bb0d9e47ba50cc11914323e2462288431886390c6b44fb398b62a8462e8c4d170635a413483411f1b107491a4f899f1212ec23f85389f133e2429b858f188a425c6214f898d9e31146218f1da7b61cec6b48767087a4ac250cc11914323c727b2cf650d7e1b145da4f6598d61b0c5e24843880e3d944214f1d9e3a12446208a9f11fa30da78ecb8f0e4e179c29d858f0ece3112721c41d185f31045bf8a9f186e0d0413492349433286429c848b08fe2e3e3018a1d826a4ed250cc6cf09763f3425d86cf0b0615ac06c87371432180c027940e943312ec36785830ad63f3c049872b0d2a0144138911291fb09a49b448df89760e16367868e82330bc456f838502320bc430b87370cc2310c44acc370fdb1d3c44f8803216a2a7a23dc21b0cbd0e1646f82f182321844178861702310bc608c85e50c5a06cc39b82f1070a4fd483e8afd0bca18b40d9873727ea41f44448a790bca18b40d9873727ea41f40cc873727ea1b2436685e50a4a2fbc0e7cab518de025c13481cf026a180c248907a839f390c0e7438585e204642f2862d033222241c28afb158628c457184d115d22bf49f98af11cea033444f84911ffd0e1608c888905e21cdc23d84d1070a198636692da870b179431681990cc231b45f68a77172e3174559826920e60e143e44661a7e61fb43308a651452471c5364661a7e6179431681990cc204d44c586030b1e12443b68f8d14311fb66268aa1238e3152268c6c920f111ee08c888905e21794316819920a6134464385e50c5a222453c8c5f173206642f2852504363e2409a898b0c0603642998583111e12445f78c6f0c2a131c5e4847b1d221684133900a8cc31f2c17e81cf16e6025c54544d181261b24268847f096e130429a89890066036433087ed08163eca3f6cc8718be2e6453c874f113e1f1c5f790731569134604982870a6a039436491f90d923a4434b42f18232179431681b311121cdc04986cb0a5e479c30a898923fe0bc49f991b3206a1d7496d86d70dd20fd407684d10fda2bec5678af1070e2b723f6c5e50c5a18548db853d03321fb42488557112a31b45598bc718f209a435b9436912b22543a7889f114e22a44018871103e0e0c50c8a1d027623f250eca6d019a299250ccb8f170d23f63e380ef04364adc8ba865f08b6199418c81ff0ae60ce403e811703264f2447e8a2e912b31748048c4c8fdb03bc36586fb0c0615ac09a88950212063450c87ed14ee2e5c5e38c79185a086c26b90228fdb40bc78e87ed211e405432d90909433313455082692419134639286cb09761a3a178d1ff0232479c2f288890c5a18544c4852f0a62414c04982f118be491425e803315fa092c24885e50c5a0664292847b9732321c6378a79143a28645e4821b0d861d4444f88a5114e22a43e38871103e0bf495b865f0cca45d422d8137027603dc0ff857306321e7c3ba8c2f09a211ea922c119111217943168c5f0c2a180c0c58189031a44ec2f28603026a479c0cc8b9914f22f2410d8e152876) (ReplayFast.packedGroup 6 0x41e624c85f292fb06b420693b5276204d440f909503ca006c10b91e908ae1cbc20e863112fa10022aac1ad0aaa18ba7e7d31f260a18c2132c26515bd335680a889306f20dec9e949d98dce1704389426584ca310a249c29d0d5d099642390791f9e13d454f8bd913b2276c9da93b10e9e04e40a0880b113e0e04428826304ca17cc248849301021a4c34b87750ce21b243c58c3d188201d435c8cd4a3670954730519f8c6a1daa8b9c6c928d145563648696a0f3211c7e78c4320f24ba2882d1550e9d42be7fe915123d2006c01884c50d2542560f281e9020e02d2848c9b305aa421e00d8031098941e642890790be541fe3738650a0fb013415f507b85021a5a83ccbd909322eaa7e7c27517ed0b4e1a082d284af10347fe86cf0d1e1a4425682571f9d414625686949ffb1cb433a91e8803f10341ff8401003e0de47fe48158d4220523f9c0db0fe50bc680482f0a06b023404980d101be4e5a00fc08f003e3f4280ccf9707f93ff67fe8fce9d1313ac356499d811e00a48f442759d12130425b84af081a26741b6815f1f1a0e4413a89891f9d2676744899d0bca22240d686310b1a30ba80ad1e91cfa100a805c58d0b1e425a744c40d1d120db40af827f07213a26744899ca013163432a499d933a2b7a77ac06500d6034c0728ef49fff13943564ffd81c60b5277ac5df0a452b363628acc99cb2be43628ace933b33944ce8ef50bca22240d6864b185e18c27e8c3ff080202447cb4fb3811e02442004ef59dea33944ce84bb02aa2dfc206842b046e07ac2368109271d3bd64ce84c1095e12ec6728ef50e764f8c2fe860117aa064c7d94fcf881a3e5c01981a923d13f3610b90ee9deb10340aa8f8d133a12bc25d84b7098226247cb8ef5035200cc2068cfb02aa0de4621874f11422a7c620834105d13ece2068f8d03d607949c781a901a600ca7cbc37906f600ca7c6c08f011a07a27c4c67504c12676744899c9c3f10041ff80910e52387a4cec99d23e93cbe8288d1c9e5b10ac2354f1d8b5244424cec61713393bd60aa840d03d247a48b9801b016926764ce8c429d97320c1a08ab2933b1d3c44f88030e562672764d0190ad13a462c1853a9d1317948fa4e61864a0b52723c2810d25387e21591690802385619887689b6b19442ca87689b4b03ac3284d1d88561daa685c72f0e4e10ec1dd4cfb8e6a1b243ae4ce5881a31142f293a7111206b4318858d0fe61952617c4bb17df11fc29a4bd58e6a0de433a8730971f0aac8bf4aad8b4a16845e24a8d8e8a0a8c33886aa94331b2474a4a0f8e8a342a4ced06f0d25224e3478fd10d2d211635786ab100b164c27547f381ce084c8b447f18d9e3e5a174c40d0fe6206422a845b083a085c1fe81eb058e02541744549900a0e020e7c0c1039e0464206854910861fc442281ad110e4bd439783ff23d210f421f8023112604d49d2489383d207944ce852f255517de2fb80ec908b2a7c4218c3704d230bc1c0841d101635a4454874f188521061b9843b07fd1fc62068c11152e30045ba826906822fdc0d692f50e5e3e341ff454b86e610ec1fe45498a921fc424592f5188915260e780c1182a103462281ad110e14bc316872f07fe47a401185f727ca079409a85f510b231bc4059086860b04d411b81e48183073c08c85250a96124423f8845141e210c50c83050a6a152454680eb01b2160c2c78369212e03045148a4f112628fa060d3b701822e5a182c1191086124439a86cf0966153c2ab8aad0232210c5468cd906091c2609f8382860b28a45238a3f0b520d044208a77212e1b5c1828708951b3cb45464aad98222a5c5298ba316ea16a41a08aad182635a43ae841d07da48d467d82e31b492ab63628ec0943312445fd8cd914bd283e422854b08fe046450793190a6a160c62f8a79190a2ad45f785a51ffd283e422854b039e12cc2a784bf18be046460a8c4520a6058c53c8e89027e347247ec13f148d21162a5847f108a211c29c8535110e22640758e7d05a9211e39a86cf2819210636287b08fe314e448088868a97073c08c85250fe223f44218a190a9615244238aad027e03044208a0e818304fc6728a930b4a0302556c8431432152c4238a29147e0d045c78aad14ed2e3e52785a51c661ec436286b9148e29b404087410ce21abc35485230d260aac2c793870bbe4284852909f1d1e03bc2be9296908f2ac47968a7517d62e5404b821b1d9115266088a9717a2294c5ba854904360d0490388468a97210c3678f1d0a962e3c5ea8a7715662e5c09f8ce5843630b61a08ef497ab1b3c3a7889f100641fc1c04b8f94ea4edc641454b8d9e304454b8a5316ea304c1a08ec10d72152c7c44a1990862fec62d8aa114be2e0c09f834114324bec62e8aad9ad2425c20e93fb246a098c3494a198d9e3c7497d8c5c91fb1fc40e781190a4a317c47e8c15190a2ad453c8bef027e1524420ce1f1081283e5458b730a93169404b854891fb3114367852f0a62317c08c87f1039e239464388530d9e4f6c79784f30b32467c74448e59cc230523f8c1cf0232103442287f1035a18b4395872f22a21a5436788988fe3210c61987f10a6e03ac06c858306d2310454f8b7f17b2224e1a085a51b691fc63678f1d1866210c6208c430d9e10345fb8a9f16fe0d043a7889f11523f2c3f88803103e02541c0845505d2)) (q (ReplayFast.packedGroup 6 0xbc400f92750bef4a1455a42f1803e311439c8eb90bee10344ce9275003e06b430783ff080645448f4827522be10a40119359201214bc39388bd05e244d435a86bf0fe631fa75cc01f182917de00f8c4524ea007c20681ad22a2305475c8ab50bee4a168738afc9d7310340d683ff24ea007c84882051d72079293ac01f030e321a922c3e325d546de00f872f2011183e1b68739081a06b43bd840322a2183c8a0497d8d9615aa2fbc3c52281007e00f80c1081a17dc70f81ad186d17de00f80c115524914060801f180249d45c38c37081a06b457491b7068231ac2fb897ca4eb030461b92ef06da10340d6922fa2a248ba922c01f030e0304636522fa78a0e428f8d0e715bd3b2e37093f30e2a49543894e0798821d3c13a889f17b221447ae47f386da1ce445884030e561fca178c36d072204d4173d3950ea1007e00f840d1c3e06940d682f105ce1fd63fa840d1c3e06b43f647f5881a387c0d68ade85e3007c2068e1f035a061c62142e788560db43de927504aa4532163c1ad17ed007e3fa82f1248a0b1c00f87ed248a0bc43fa82c715be007e20681ad1c0e25f497d93b105ce04d440f872f03ca07a43188217015614c400f84569c0f10340d68a810e9e4ec444f881f10a217d42f981350942079456b82170bee48bc22d42c7830e310c3fa82f1248a061c20681ad15f62acc16382690bee0e045f6880909424ee2163cab31d9609a491a82c707011fd65bf82f10fea491470385f716e647862508784a31b0d942ea87189c0f2b0c5458269172a215e35f91188feb061c5cb42f1a48a061c1788c128bef09d439182e685e32b648728269152d0b9e0d685f6858f107440384010fea0b1c17342758d9650320e7c6d50eb9061e0e780c1189a073c0c3827510ae30cc39980c1081a06b470f93f505e21b5242bc275039e061c5718aa1081a463462d82691c0e1f7462a4275839e30cc0e7818704ea185c5508ae304d20e04404885717ba3d745fd4275839e2e0c62f81cf154210348c68c5b068206b40c38ae304d217dc13a91e1246920a61b991f1105147ce04991f287ef06b42068531252a3e5a0e7c1cf2846030463742f1881a06b4804872f07fe10a439993f505e2463445e92850ca9073ea118c45039e508c39980c1081a06b480487270e5e17941ff840307ee4634307917e87ef10340d691e90046100c1ff84290e664fd436a915f26b214bc45e8635190a30541fb861f1791061e0e79423081a061c0d68c4490e721cc4365285846e03649ef47f388461aaa0e7c1cf07ab508c62241cfa846073c0d6840d20121c9c39791e90806006c211909512021fcc32a909101b20f5405a83bd02ee079a458d38b23d1073e0d69423081a4a14393872f0806108c0e787f321220f541de817d02f207920e7c1ad284622c431781cf15f924060d689010c5d40260d6840d25ea18c43f99008803f107400f529582a202ac0f45285835a103431892f50a5e1fcc32a52618ab2079a8b4d33d1121206e1a09111103611521fbc5a925ed09d61bc83f704e943368b585951ad117de7e7840d133a47a420183ff00460cbc21f85f69f9f192c297862e9433163432845c98b1e42a429d45b98b721722496c1ad273d0e7e030839f125915561ef93e287b71c6c182c2b50a4509d68b5826586620b5212bc4912879061e1b683db060903060c380c104ea155456c4187830e15547e74187a4c206b4060840d0aaa099448d8a1904ae03042aa8a81081a49841328a1915f206b439a818715ae387c2d28ac30eba0d0486692848aab10341b69261035a45440a98390830f10340d685550fe645a40c390910e5e4a4e8048630a2d31554132840d1d2a06b43f9865501be03ac06c858d22d24f7c31884610e4e45fa942c1ad113218ba307c1ad085211849fa93df01b2183c32a88bc90371e0c40d527f81d2176a93ac42b0f7a496c16a52618182493c56f525b81d60cc47a9524f84fe491e1ee9140a48b0db4857c3dd176514de2c68536a02b09fc3494305a2a20e2a060c275081a0dfc0608305108e40540d692450c3e42ba922c7290ea947fe1f292eaa02b0dfc0608305231e3112182c2652846099413a840d188a06b42aa8a190c6a1fcc5068257030e424439787290c62024c18291ff032645fa0c3c1ad081a099450c85550c6a283412b83730e7e47a480a801b23fe42540c3917ea41b0aac35752078e5245fa848c403264e0ffa81ac3410e0d3ff625c86929f9f099462f93e3081a30cc0d68cd49f03098c248869699ab064c9624893867e0cec06743059ffa33547e742578d9e103444984b3097e40d412b426581822bec13a8265108e478c0608305240e424431a8ad71f022be2848c40d035a18b443793c30c5e1cbc16c88992122039466a520781822bf28ffc40d0fe64f7c8f3c0d90ca90c1657180c184ca06b420680c11c3e321c132830501813e062d29104860b10340d683052769387e2158e1e81833e045cb8847081a09940d6827523c63e048f38c1319062fb42d28ecb0182433631a865d25ce433443a40c1818218ba8fcc44d22d1479e7c08c5ca3c7103467d51d78b1a14d2848c40307fe0cbc8484f8184ca06b4423840d19f6475c4be8b9516e616949da874f026a229c7c081e4a3af211c132897d1705471e39a875ca36f1d3c9da88a9219b04d440f90cd03c9) (q (ReplayFast.packedGroup 6 0x2d434b82b3056a1a3c33991ef260a1cd49c5875d272a051c0ed913f269a4e129cac2392723078c9928196a717400c6229313260644fc019938981b619529c2c631188940360c083b68a73104c11f81ea89031cd436493850eba14e4240900ca70706340c582c2a01b1b2431093850e3647048f182390bae4e248a981e32706039c224866720194e0e11c938318894e2600a802509894e0e0f1808f2706078a9c2d1e30c420d8c1b2938f19f64e141a891530d920f448f8938b098a00ac33982870d220ad49c48481890231129c4c23927114e2e11c8017009a015c9c4c19703c605cc9c18448a70b0d941a8862122a6478c36493050e6a4e14140868b04e20aa4262837d0056009423e87310e8e1ab438786e3047203b4337864518894e161b2938f06a2188436487350d221cb43929271002e005402b823903c631149c1c1a701da170c320866ea4631b24a34867105464df41409230a6ff084c225537d8e8a1aba08bc07d022d4de61318c4921ca2b829bbc1551f194dd61018448a6e3418c38985950df14da610281e2a6cf00cc0d48fd0a6cb4afc38b535b861e0c441a682daa6a70dac9a9448180ae076c26284810c612b5657b86bd15a94d4625785e70c0542163648690a08b42149e39044a653024c994506b84260ffa29cc539050e475c806c6c9260a18ac835934c8a730a1c29c853b0b7a40328b1c1ab22c54d361438534a4ff035493f5349a57a4d1695f8714a66f0164347533386da0e32996c20b08914ca623f8032a64f046c0b5432f865e0b6a4cec0d513394c7e2e59322a63b0cdc37c53138bda06ac981930ba3ae18c2981c62b0c5a14d40d5913ea5ef069c31652f38e5250747cb52ef8b42153295ec71b257a1c52976c745214a1cc2974c3270d554b9e01b8070a5c311f49624e059c0a065a966c3bd025a1cc2964c4fd0a123a72963c6910e5a0e2a962c36f06e200ca852c375214947c603480e323e1470602991c0a57f035c06c86f89f7f193c2f28fbea57b16242ed50a586ee00ca831c5870bb540a672286051d853ed67da860521653efe3278631034e19542ca85870e313a8e8318ea3214a3efc4429028a55f168433252ad87720ef4107844a9cfb39f416d52a38346051c11481e2a53702bc2b3527582a60e4a930c72f077148be2d1910aa3f31d1c3984bcd979a16845f94125824a049c3984fe186ee0ee211ac2351fc147ce102844aa3e3019c070844b076d458e2f6862ca2bf17ac29a509b8ace4a8c29691389c2b15443ae4c7da64a0792580c6b50d7e2bca480c1ad0c6122c606b80d50899226613182ba8feb0a6c1de40c1803e1844060473f88fa13ba214c5c30bae26621fbc58f23e50b6635b8c7c8183030416c84291602007c20683f70e5e1c8c480875c8853030416c801f047e103417442d9803e030411f88b1081a0b64214873f0e5e1c8c3ae86d524c2457a39fc3f7188910a645882d90fea030216cc0c106da4c0c36a842905b231121fbc1ad08523852174c3d725d50b6600f823f081a2262060c0c106da22c416c82e922bd0b6645880c106da457c39182d885d3007c391840d0eba09d4397929725350b6620681cf0e5e007c94b83f6818303041748c45081a06b48b1873f08060b648484e0786521132060c2e9116203048af80c10df61ce470380c117ed17de9f9880f0bee10f495945f7a7e61b8440786470e3210f484d42e98bee0ba4580d15f116117de17488b1018217da55ccb0121ce2ae2174c8b123f20ba254fc7f307150ba65fb8b7f18822a7c1a0874f113e22848f882e8a3f322c420681ad23f21d3c44f8851245d47e60608c14a36f12848db4901835a18c4a2b93a9047e10340d692f50c8a190466a92749163240445891f8a4c310340d692610c6147e639792ad190d0fde1b9872f003e10340d692f50c62191404991f901c60fda956c01f252e310a94dc3730e5e007c20681ad25ea18c4322809323f2035c11c93dea52f190c97a5295956e09a457f4e15803e08fc20691e90806079c00d937919aa11c2480ce151162321a39fc40d003e06b48f4801b212a100c21180311202190429a8179031a18c439383bc85b3007c074864505b222f21e4c73f079245fa8f8c8512789458e365801f081a06b48b1802323d1458e20681ad1e760ffc20191630c8219149ac499d81b2195a214c40d035a0ffc2138429081a267400f81ad23d2458c01180ed0a5e190445e51b7893a2e7a7e7c43d0dd21da270ac0c1188622c630e801e913310ac1eb846a8fdb10f470a83fc85e317342dd80ec8183007c206899d035a190c1ff91e905da22f479d843d004622648b18fcf01d9007e17880c1003e30dc060818705e231b420685e5035a2224318858d23e2057c574929b1161007e06082f1003e31ba178c2f1236e4a5c94a87ed25371cbc20681ad25ea18c42c68a1d23e14a560c38c87030e310c8db82f10e5e4a5294bc2f106da2bf4178836d236e1cbc56f9295881a06b497a86310c9605548f851b7803e31148db82f0a50b21dc9f4527586a611c28f8c60303d2155c4c544658cee1192249c679092512ae2558602a0130f2c89842f185e2402485788b122bf47c454f5009a4ea061c4588c429d7310ec3a18828916306b420683ff0e6e179444490090ec622c23f9c26f04fa00ca307c745054619dc27286ae85e3) (ReplayFast.packedGroup 6 0x15cc2d791b5052601dc73b4f6b823617d26a1c0010c2a26026a0c9610c2600044c889e30c6a1e9439392f511e24ed409f8615137d24261f193fe909f019c03289bf0bea04d409f8197046e23c23d2c90f109e249c309874f113a203442f87a50e860e7448147a590b61e94305485f80d618141f18dc2909f184c487885f0c2627bc49387411f3a24243a788a710e2227c428806700ca185448685f50cbe04d410b91008f4b1d0448b869f1a81184e30989230e76249a309cd430c261e948798743127e27344dd845100d601a4033884f1f5a18840b384f51ed64172427c06b07c640442fa884f10b6182c1cb90b708562572808c06700ca04d409f8197046e23b27b5c06b00ca01a473d818d03263dac808813f028203e410f91cb00e1350e30987a5139a4f9c87986051a8601a40338d2a9a871d0450580670d420f8ca0a87611a8550564dd8067004200540b688ed02c604fc7a553e78c261e944f789bb27ce21ac32f941d10b2202c1c1821700ce0194a0a541d842e019c03285f5282b04d488053e780ce019442885f5026a04fc476823722030f8c0cb50f38c261e945114f29a7ce19723d2c73b286a187c4f1871d0e4e01ac03289910c5a50248808f290f4a225c36e8cdf131f13ec87946138002263c39d86131321263e0008615131d5046034806506c60b0aa05c4b728795026070802127ea1d7420981b6a80704fc2fd540180d2019c3968725077935060338d40a7ff019c69953f981660c429f7c6051d554f9e24885990a454f9636493db896e4f6a726c4111c990d1e18d8346a51702bc9455275882e49d2174c40f05d139763698e5ca7bf1b4472852ff8d9e4bfa01fc0f5007d026607980989eff1b447bf533388124cca0fcc1ef03f1001e02f8006a3331a848cc8008a7b307c499353d58a0a00ec038435b86b209dc162434b86b60d2c07653d1885611b41ad8e1ea79f19dc27553c98e761d9c19b8d68a78f09eca345335882a4cd2591c7410dda1da2066cb2307c603345918ce116092c9e948876c964718745938b23160d4efe36493a19d96203a84cc68f14364f4a591d3a10b32199c308861b16222c2c591889f114a21443c19079161a172c59286c522222a1c36990990e3a1d9c9dcc6d70e094ece20a875ca74303349d053a380ae13129d0d3b30cdd4b46324866e96471d2c8c586c516464fcc59240cd819a1874593493982264732066c0cd27661dac49c8b07083a085c9694939819a4ecc9d0876a88b31da419887ed080204bc0dc4247848e39ca066c0cd164a116449c93b30ed924e649e89390462090c96a40cd8e762c9c9d18b070e822c8c38e82170d721d3444f88a910ee207c6b38a87019a426696d8b04819b1b443698b1d161a03349f493b888b31cec59393a3160e1d045918217083a1d8422c875b21322c9435c9404a1334b448c590991615116620e873b164e4e8c583874116461c7410b875d08b22c9467d8b1d25a239d222cc6b90e9a1ae444f88a910ee207c22c8a870da21b4c58e8b0d27d21a049dccb0b094218345884459868211629d1d3a127464ece3218b18a74708cc12387410e3a1c9c49e89390eda4b549d993a30ef218ac58c53b3a7ea2c129d1c7290eb60ff458252d58dce4b529d0c42b16094e56297862aa58f11a4796c32b26dd39ce21a843301d9391e321866e99c3101c79644819ce61c4a0d1c37706ea1d14a0e86710c1e4f4c72390a4822f1b2408b841704fe0f7496341178902045c67090030345338636485cb22121c4c7108ce10ac5068e3648481022e172c9d6938b143612b401986c90e360d9488487130472051c33791370b2a068c0b793950df251a433882a910894e7e04680930ad14de604780930c6138b61dd82ab0781045e24086c9022e12ec7164117a00612049c586c91436045c347872b0e5a19cc6229379006644fc9cbc0db0caa4f0a08bc48127161b2450d84ad022e1cac3968c4526f24ca4019808f0c614de60a39163035604cc318816f0a5e19529a4c1710779045e9a4895b022d4c861a886e50e31045e240938b0d92286c25680330d224de42f681ab0c624c842a7852f2212045a9cac7270e5204ca9c5c6c9097e41ea8f8c3d123e1045e0499329254603b411a8365022d4d26240873504e91206364873522421202943c745054621127dfc1050169279e33984af0d1d18660c881ea8bfb1a5c34886730989120624086110902186471084af255a279c3648a1b0bfa4a1c371934d188a3efc98152878d92279c38a461989024ab44f386c914364d2438a871b0b864a1c347872b0ce6180c37c814d01ba1862943c9e70d924d2438d8481095e4ab450d85fd0cce4a1a9a4c9e70d924d22956c6c9098241ea4f3d2ad1c42120430085fd19f61b24a3482b305520ad41388365271e13042578671108a1ca43a290032722075c0be813300664e9c4f35385876e0aa434893718e5a1c941dd52ad8902184424086c91c5a12042fe86c906ca0d442409371050209c49565371890218441a886c90d2219d439583650d2e120426092ad895e4dc4943d303188947be0c981910581120636484811c424ab439a930523de41ec34b868f0ce61c94396938b0e2a1c6c2e186f901ba038c943931318891f063e0878aa55b1b24240869705660aa41a883630d1e1c9439691e3255a1b24240907b06ca)))) (q (q (ReplayFast.packedGroup 6 0x10c41dd817708d5120e364827f1436194c348838f0906015c0a48032891b1cac3168631091a475a46ac73926a5234e117842f08dd232e203840108da080c49c48c1878646121aec41106ba11b245fc059265122e6350869d219122de101808f022646e245ac203036d01ce02e8072833b00dc08e81c301f206743e08070865b024419680ec915b144c921484f8b06154c059801d0a6920c619c88988cc7085c231919f0cbd156e428883089b704d4a1844d9883a467a0fcc92703f213640008991031a18540c989bf12c21d3c44f88510bea04fc478943113c513663a7889f10a2000426c89910c2a213a26cc74f113e200c034806700ca25e41c093b504c604d40cb8217138e3f9a1d3c263058107e62ad8a2282d706b439783fe828305ac07080d303f2050450684d909b60e9c4568248874f28344f783a70e8624fc0348663115a518a42ec7290e4e2172456c7290e4e277c4ae885d835a4bd420692ba8f4b06b42068cd48cc7197c436887510ba207c3048457072e356226dc1f90282283451144d983f2050450689cc828307e40a089cd0e7627420a0c66303f2288c3a1892302d61d0450589df0c6a1c9c26d87a50c0a136480089ef00d2019c30a8193031a26ec695900109ea24fc465806700ca016c14888ad1c723d2409c814126ae01d2456c8ad28c51e960fc90010c2a05ac0fc89230e4e26ec4f78193031a1e94456d2f512b91e96035946311da04fc7b044db927e27bc4ef863501c60384035806900ce1e947dc905d072e136c22292f528c62cbc81147a580ce181469946638e76156e000861f13210e9e4bb873b12f107e60b583a7120e07e431a872712de259c9da8969027e234c97a8942874f156c0fc89ef074e00044f187410cc61d3c454881f113e2144401872500d6019c032805b138624d44eb8983118218e431b838104c618544d385f309221e9410e88b7083e20dc3c4807720521a4c35a89d48f4b01a4032942d08b5198e3a189e28ab727bc0fc86350e4e198c10d87a513de07e431b83a702d61c9c31a866303ea087410d88b5276a1d3c44f88030702010c13187c70ab622a440f885100021c94035806700ca016c45688f111aa1d0430a88e311b217cc24888b7083e20dc3c4807120521a4c35a88e0916f098c0348065126522b64f786370e9e227c4018381072a1c9c31a87c70ab622a440f889d101a038c070806b00ca4bd422288b7073211549cd8317115a4fba45bc9ef276a019c03286370e9e227c40183810086098c10e81f510a20004392872900d6016c20f8837128e25843c486150e8201c44e589550be6124481486930d6a254a45ac7270c6a22fc393874311e24bd48f8466383f2198c1d347a591b64bd44a5466393de1d3c454881f08ae116c18c81ff0e4e18d444f87c70ab6229c438800100ca016c3328573020620dc3c490e5276a010c0388cb1032632fa2add2b9116d0e9e0fc863513de1c9c02d88b5074e394c48184f50e9e227c45388a90f8e21c440f890f0c7218dc4888663083e241497a88cd043619947f381030f3e1e5c7388199256e0bf401e862b0ab614f44248d670139198e33192f51209198e8ba88cc89b701ac0338fb70c0a42da1d3c743124d07e60b580e501c207e43a1865512f20e543a788a9103e01a4033806509b6115c22a821706723a8c1d390691d5e22147e244db80d2019c20e820187a20eda0fcc1f90e8227bc3a788a710e2227c428800100d601944c88615128226fa0fcc9ef0e9e229c43889a508f61e9444e885b101a227c40180010e9225b4729892f130e22e41c093b51a8207e41008fdb09b50806454881f114e21c410e86630206116a0fcc21902ce10840fc82009a83046c30444db8086016c0a287a90c0e136c26c942a92db27bc3a788a710e2227c4288d4112da18544864d4193de1d3c4538871113e21440358065128227bc4d2874f114e21c423d8615113e200c1c082631152207c394806900ca236449989cb883a252420683ff035a269a4e3c339057526964f7816b12ce26944b4c61512d126964b3874f114e21c444f885112db01ac03289419e5217ca3d2c9ef02d61d3c454881f114e21c444f88030e5201a4032890f12da11ec1c088db04c61e94499d42d08a91e9620e894b081a0ffc0d689c28c2710341ff42f58afe09348cc416b85ea278c17a816b0c2a400a0b5c0e501c20bd432a816b0f4a27bc309874908a227444df89a512661d1c80189410d3213d43a790ef113e2274453885110b621c42fa85f30c12181c32e813f08ea059c2b88101043e46b426f49a58e4e26942128960934b038c070844f25ea4edc478493380d2019c72a42f58e3a0bd4a04872913490bd649987630c261d3c453887102d603840728651138e272c3ad89ef0e521c9c07280e301c2009401080230a6a18c40db83fd05aa0bd499f846c93971d6c39480e300461b4c16a83fd12ad271e3948727138e24044ab49c78c4e26964f489569267255c3a0871d01c20084797842b0eda24cc0dc80e501c61bcc484c661003d217e10b83e319c105ae30989091a82217c0b549338e3a1c9c31593f528ae210a45bc8b325ea22da45fc8cf25ea24aa0b5c7430e8227bc0348065117e271c49980010e9e227c453885110e2350c4d283e32822272c7b5816b0cca085c670894a82d707f40b591430f1e) (ReplayFast.packedGroup 6 0x241e195870f06d11ac62a99323003a410a2dac5b5177e1ac45e547eb86da241a129c25326a9093e01c80710f121fac12754678da645129c0c54f0bb9480e2b884f724054d3e280934ea39b07d49c044dd822a137240ac25110290a561cb829485b70b6ca0c82d48fd35064211840489bb0cac8e640058fd246ac417878909be001403a4007800e1372a32c4f724a5517638785e0a8af4e3416d54538b2613ca2f7c20f02e904b603483af0e6246bc09691130bdd0436032810d01d951460f98319106d513e2c487650cce19529aad1af26a900360068294a89b0cc42c787790a6a00c416d866105a9188e2c68622a89705cc1dd49798a9e25e29ffc419014607aa998c3650e36043c1624fa98d9a0d649ff4ed393aa3b4a76fc28f05893b6e07c821e96f3102c9984ac7958e0b8c16f8ede958f3b6c1708fa894872de4521813f158d50bea1788e8a88f11d49a754458c8e49a2a21ce011be21a846c9455780a61cd439b8556a453015c0b1455788fe155a90bc7350e6e006c90b5045a08a0c3a0fbc1f7245137cea21869d0d3e37caa21cd950d363632a1fc18d197950de0b78132a203014c8805435a3b613f42848cc4a36b46d4003800f801e1372998d14b04160ff2980c12f036d45f627f84f71d753e3630e864e943f006c01884c8915b19c437093f30e8222b435449dda2e60a9c15f49ab86c60b120afc15f1355270615182c29357105c7c64965878e4c02479cec5011a009c00b808f11e625944d581632662079a4d6c2a3058125964798027002e25940b189aba74e27724b2c8f3026a259411c815513564f0c31a8965042e270497d89ac938326dc8be85f493574bec4d548f3a86a27744b28a1f287e036c0688249123e23cc9db93a712b650dc4e048f392b650dc4794a1fa756287aa1fd3311f1950ee2d28664a86b2774a1a891ea86f10aca145435811a023c0f188e9274e26dc9db8964a85f247c09f89b6a853024c048808f080a1cbc31853978d9e12ec9cf5331881a256a822c01700524cc26bcd0451af20b7c1718f1aa6630d6414548ad9c421b244568712a40f037c9cb4f6985c60b847b44ef1805613aa762ce6912b539ae131830692cb259450b4e1187c64ea4209823708e20d5400f895a92cb3844a1183e912ca037406d8091011e4cc4226920708092596a118964912f140444b4e1181ba036c048808f079e1d54a1487290e761172707c69f1d89277e77889de9c17383c7358e0b05be3842735c2e105c639aaa16c6710e7a1abc5c794688f6b1ca43da542b8126023c393863087d70244047843b07d5180630084c8a713037c9c4542992b65096048808f1d094c5e15186af0e5a0ee290ec091011e4872742c407080139a6048808f08124c5a707ce0f1cd20b94742514f8d9e453a1bec031005e0df2a0ec27724e93dce25d8f7325fd40662059415059e4062a0ac033036a3f42a04c52f0c8218aa139c67504e64bfa9ffc41504ee0c229f7c13707054cfe1588196a3b7334c99f8dfa9103476c440524389fe141492153e78e661cdc9e3c2450c414d5e3ab871aa6a7163c3155243a48637c299fc4ff1be12c065808ae70d722baa963c0fd01f636ca95dc5530216160c2ee52a586b22f02930c269286d490e6f380592201482690480748aaf155c26551f18aba4a928e5c7350e661ce4576813f14d146e607e93d4a35b0914922519f827e292a8ccc7570e29456e1e88dcca2430cdc38a51018e6a1cdc8df50f38e6a1ccc39b8c05182e1b045d24c0d8e6a1ccc39b8c05182e1acc6064c0b8dd21c5253dc7350e6e29ec35c86bf17fd29ee39a873718061ad46054a7194e21acc53d50f186a20a7c16150cd9e5a1c4a835c5d50e3508d63ac823501da04240f550698dca1c5282dc72101be4de432850118e8a0f027ecd0651f820e5c85d4fd787ae44c27e2c20704063cba7dfc42b219a35a48b58407258e33827d6c7372241188e24586230a753e7621584689f2b0b3c8a54f6b84c644627abc6d1050a51a27a8c27b1e931b443484f2d8b2a3cb2794c20d20d51836265860d098d3bbe4698431107a11bc12092d49ddb1cdc3ae404980923efa775c051264538e6878840293af1b449e349d59c7227544eb4ed58d9e1a5a093c123024e18b2757c3c524c93a8e2e585629c7307244eb4d59a16e1a7c82d4d438e4e4982462c57f118934ae13586f30b2a1daa67bc33105b533562c284f099630f2c15182bc973f39cc3b54a9189361a02506ca0d038e070c77c4a0d9dde07247ec49df9daa3d840e28f5693af3bdc0e18eec93ab071c7eb49d1866e1bd23ffc77d0ffd272e20981e680df114403749c79ea23e543028f8e93874e348ad49bf822a17723b9c69f0ee52696289923c932311e42bb84de930f035407485dc92f3160c5f749779522025c5cf496f8112021c775431d8d162502009c31d002512162c5848509e525b624686310c5a1a4c23f91d6873b1b24983406180be01841ce401399ee004a4b4c75b0e35259e1f1913092c3190c316495587960ee41de82c3085a0d84931495384c643924a1c059242e0a2a4a0c059051524ce37186aa925f0f7c13f920707161d6c933869089070f742414927a6421112488d2c5006605241c645198d5a1464161490788120e42482c4910f09230613f867107161d6c3484177878e1d0c1b5840f1182)) (q (ReplayFast.packedGroup 6 0x11d623a8ac08d4b0f2ca2c4683a7ce1db21c3c40727a107367ad946e830f104c1b0823b08e102ce57e81cd15d20e7448f891b039a2ba40c383870dce1ba4364836314361c6c83d90e90526006473980b31c9a0b544658ac0870f247c48d81cd15d24efc5788add0dae2b3c8c7838715f50a4e364906a839b2bf44468afb15ba119c57181871462246448e891b123e35049f593f3157a2bc473a889f114a229c43d8871232218dc31c8adf1f9a19940e68a81158210ac51941cd8f8e1ad437d8ac108563cbc3b6819903661b5c96a81cd0d061a940778097052621228c8c46715c6223457d8d4127e62bc473a88a710e2197c7e6c2171582101c9224d41911a2bec2338ae31236247c31a8adf15821934325840708560d4c7e6846c911b52643aa418788ce061c31a8adf1a821b344464d419e762b020c3c18727ce2bf20c3c413030e47b2446c01f1581061e10b846715c643bc57d888d030e2b02446c6cd08263a523d4c64b24d11dc69f08e4e8c131cf4a3482ab283511d64cd801e82d3141456780fd15e24f543c488252406185456c8505159e2b742338ae30c3e2bec07e93d50f121ecc3a7889f113a214442d85f50c16181c08d863902d203f401d846715c6246448e874f113a22a442d881f0c16059c30386350cb618dc57e91910e822b0468e8ac3083e115a148cad915ba119c5718919123a2b0c3a790ef113e2274453821b043a0864428880d10b621c42fa85f30c12181c6a0865d008a11d40a185710f5220943d98771106e480c4468291283d442e48d891f0d7a4e845784f5b95f21afc7ad8ce49f573eac7d8874b159e442c57854998e762bf2a2ec55923ad50e6a4a8e8aa7d30a7c15186f282531d0c4208373087604a2233d45d08cd39e657c946f0d7e39e272ac2a31ca92e3e39e867128d22e3c422510b8d7e3d6e3f88ae88fc308e433747058da64b6a233c46715f9127e39a943888cf119c30e8afa88cf127c2cc84670cdd1b663f085f288cf16642338af90c3618440c88acf15b2168c7d58ad7113e214474585f315d2124428284f70d9e158c89d8cc6893f127c36b846715f2186c5678ce51eb63eaa24fc46715f2246448e93f115ba2bc4a378fb1114a2274419878310b6186c3088acf15b2135c885850f0c0e182c24f81fd0e0a1c2c18d86d901f646429f3c42b1581462e2c4904a9cf3275c5744467a8ba2bf49f98af108ce2b5c30d8acf0c3a184457d8ad91cf241e2233d3e908ce2bf2751d0df0b961b2c118824325aa1d9c3b687170e3a1d0c1948ea30889119e2338afb27ce5174578861b159e2b0c8c588a9103e437c10b8457083a1dac38e8ea31581119ea2e90df0d96186c48d891f0e663a8c57e8d692792119c102944108893a8e86f85cb0d96198408c8ea30ace014c083940ea7d351749f98afca46348c471053e795fa4fa4a2e891b123e4f9c20988af0eba170c2eb871d173d4f9e48f891b28ba186c9f48467159e4fcc57886bd048a28c456b945d27e62bc430d8acf1236247c33785c30bae39cc1ae8add19aa2a0405b84d7012e3cf2233c5cb21be4ff411992d527ce119c38b53e995fa1b2457486cb15ae186c567945d27e62bc49f48869114a462aa4bc4a11eba525643e8680a8ff09c4a3f545d95fa190c56f51a1889a443c1fe41cb827e072a866c58928b93e9e2bf86a123410f1e1e3891102ae461276ec311060e102c67b4601a19a1c6a02bc0570c012b1e7d38ac71db9113619982a684a3082c226401384a2004aa49c2a90e2952460248196a8b34b843b5525788564b8468e4f9d848250024cec4071f39195e84486aa8897195c92b844b066e084c3b2945908261d941098337133a06b422783cb28030d842384657866e084c3b2945908961d9410985950cae01ac034876504260cdc2ca81ad089e0f34a00937d2639112e19b82130eca51642ca844b035a195aa2cc1e71396516292bc76504260cdc2ca913526b2023c4e5925686eb1cb41bb837527a650f2a47c7410c8e1bac3b3548d89663b52970c46b08d23cb43b44faf80d64b820dec1b7037a08343154fa7812a2b1c7d382e51f5d522e93984eaa4b30ccc92c5489805a00c4843914f0991521e02b924ca08f0b94170904682f705ec1db54858e821daa90ad2150ed5013e0f3804f03c9520e06880db04915206971828528d9319609181b88dbf048c10181b88b6b49cc27742d98b6a1b7c16c86c30d7a319216cc6df05b231c288bc64525ed0b6633e86df05b11a1e34386c3222d49d61ee9274a8ff4b8c349547d8b4a1c1284cc6cb0eb93f8e36682791fc5302e1a88c0aa0f7426450d92e327a641ea798c17306e63cc2a3dc415258a0e42a3cc6930d2e1cb43ad8390897b12f4301530d881e4c327fec6711ff951de1b583c702ae0e3a987c41903c94996348875b24c9420620a930e9e3f105413b8eae9e3315ac2b3847f0a753c1e0498069066a42025e5cbcb1e3e3c1c16f8f18a8eb1d6c2344a19841a2862a39c7270e5e0eea97cc41325f151c636686d30bb951be57886b915f1094e0348252a7671ce49d9546d8da21a521adc3dd06b531f663e81968d0f1b0c343546b842619529b9c28302c20e429b4c10b01614c8e2068eeca5371b4c94d50898e5a1c941dc504b866e4dca824c41308d92f2e5e5908905c6412a5e5c2e505c241225dfc20b26d1) (q (ReplayFast.packedGroup 6 0x320a1d7c08f1cb503de07b8f2702063c6a07bc0f501ee428a096c767089d04061d78fab0259002e0818100800f46d400580068203040480e4fcd88160ff27e4c6cd0615122e8898602878f024c24583c69f571cc446ac5ed11a93e9e11c930e91ab17ac019448b891623527d2c205049116de2ba87010b6d2ec6088846306d12dbe82090370d42404a524c0d501ae190c1f0876c8f832dbc524821b1761066e0cd87c11db53e6617c8ebc9eff40a47674f69882a4f324d1c9a3232e0ee25f0c58f0a6915c62f681328a8b15c495085448ff302443fc43f984160fe49804bcf81ae03ac9a04b9b97362f3c24e8be09eb7035407485e09e8310ac797c40707f93cb608c92de9e3307d40fe8fa49dbf051c0f14c898c864fc2640cf6919b531d66408c890d6631d2557caaf156e1acc5554edd8ed23cb43b54edb806e03e49114eb58afa13ec75a47a181120c543d04ecb822a178275ad253007648221e1d3eb08620f0c9704e798b9639ae38d8567021204f2726c7290e5a1aaa09ec567027a158a724c5991c8d28f620c840b1479387e3a186430ed5386e2208b2295031d6c1ac8a810e2935c63ad8f18950310643ad827b150239426a8c0951cd5289e01f91bd144d350613d835922aa1c54540cf7f099a2a0476e47ff8af60c1a1a1c02f003a058a13cc26d04f200ca112c0ff06861ffc1124b51a2a648a20e5c13f0f96072a5a6cb510d722d32672c0f908ed22167f48fd51fca3e644428e48981b02cc51d813f167d2bee9fd862a95f309ec8aa4af18cca45dca014ae983324bf2095c12b0bdd05660de86308297052c0ac80328227044c8c5419d83de0672571c213289d0a56190829495bf13f48be4add83e23b6a56cc0fb00ed213e085884e923f00b448f40c18cfa030248ec91d101d246e073891a89e71c7c2794ad7822a4332567c6d31e8115c62b8946495871b4c9d94abd882a4dca483c115120d0c761ee941c84b3096418e4a7b94f630324b7c0db20b5234e2c78e1a865b01a419646df879a234a0e9c1d30dbd0826042896e837f08240df4a81821647c222cc43d08b128ce206936694630ddc9664a198d9a4d6a1cfc05f073d265639e86aa923f0064989491d90263b2a48dc43324b5246600c8d50911b101c70f42ed8c9a0bb225ac6c9214d028605084b490f711f424386028fc744ec91e85668f5f101c7e847719dbe0b0a062c10701891c1e3138a188db701548bd400d8f6e1f8c00692828be3160c9c045e38c4e44e22dac3231f4d16be27c94468b3f1c9c3d744f38e4a1cb42da44b18966158a23ad3f324b2203a233c751113e21dc9da8eb50d010a462509460816721ec57d80b30c6a119c571829121dd02ce43d8afb02d22be457e80b31236247c9f98af10d6a1af45748acf0d9241ec4ec8081005e13cc70c85350bc605a457c887b15f602cc57e93f315e21ad457486c90d7a2b3c48d891f20f6119c57182910cca2b7c2cc85ed0c6639bc8b381b125a902ce57e8ac108ce2b8c0598ac310f62bec148945b0c6a05a457c8adf0232501420e92dd0ed50a4657e859f09622ba4059816915f221ec57d84750d6a2bc49f98635052111d62d78acf08ce2b8c2cf8ad909622ba40598ac3043628c40b48af910f62beca30849109422b5c2e384748b5f167c56c84b115d221ec57d86c30ee1167e2588ae901662b0c2338ae3043628c40b48af910f62bec39b8615159e1b0c3a5889f250a223456b44b181662b0c2338ae3043628c40b48af910f6167c56c8615022e119c57180b31586167c56c821b1462055430a8acf15ba05a457c86c910f62bec48d891f277e2bc425888a51066442c2d78603092212ec8868ad68b5f179456f459f82d22be436480b31586119c571821b146221ec57d891b123e17c4148863515be458c83d846710f63f6a258c87b0e9e2bea0e6c171032d05a60e6887b15f612c456c8adf15820b9c09a89951ae202cc561846715c6073443d8afb09622b643a588a50f0605a4578833d05ce2b04453887115be04d44ca889f10a217cc33285af0b3e197c48c891d0326064456e86390f421e349ea8cbe867b0cf436d870682d321ec57d81cd08ce2b8c2588ad905ce2b043a588a710e22b7c09a8995113e21442f986650d3205a46b88193032232fa4cac0b31586119c5718217043650c451841cd90f62bec2338ae30df602cc5618e79039a2a0456b83410b4a2b0400f8a311113086c4ca44b18df621ec57d84b10c2a3392258c87b15f61d2c44f88a70f8e21c45198a3109622b5c4448ac0896321ec57d874b113e1f1c4538871146628c443d8afb0e96229c43888a50f06119c57180b3158612c488886651502085c0aa93428963119c57185990b522b3c25884749467119c57180b31586086c23d86650c6a16942d48adf0a4e2b5c56785e5033212c47e4488990f62bec2338ae30e96229c43885a50cba2b7c31a888891971b347d648499092007a446c275158121eea118afc90931b4ca0640b395fa246c48f80b315f62b04341c3e71f7d02ce56f80b31582189639787271a3a18944f440b388ce2b8c05988490d0651bc43d8635220921ee3a08d1d15811a0e424846715c602cc57c874b114a229c3c188710cba18d49dc86829093119c57180b315f2169456b8fab114e21c4424865f0c6a18ac4218ac09093085c1f18ce11581) (ReplayFast.packedGroup 6 0x1940cb8e250f02178245dc3e3004922ce45d886c913326bc4dc89fb136120c63658eec9027104c8d845a78c6a118c3b5422780ce0194010801502c6065a111c5a7235102f611380bd04450756012806700ca08dc0ea47bd893a50e23c0d411004919761b68f4089a710344c943a78f021d3a19dc33b00e5050e3688fac80b726e47a789ae804b00941e889890286016c01283dd07d2098c30a89bb21ca243217dc6b913f9050e17d805b028618544dd897311b2186c4f7821b12e641d419c8fe685f7185417d83a706b241d21d3c05b0c36007c4a442fb85f6016c012861507d226ea17dca0500b60bec3de8615121a26e41d3874d0d7e1ae44d789d713610e9e4b9889f1152200c40f838308b604d410b89492862269a17dc02509a641d210ec4190439016e17d8a0500b50bee01283dd04c602cc87282fa843b02bc369831080b700940c9802507ba087402d861b031a0bec3a7889f100621441d3801f12ad0e9e034934306b23af4131827b070224547ae890a85f7050c509421d804a0f7401283e91426272402d861b00d601943a7889f10a217cc2488523004a27bc3a7889f1006064c0c680e501a601ac0348067002a008c2cc85df220a4d0c2698ebd1f6a098c14583810fe2248435c891681c72154359939c80b70bec409805b11b625cc7f3821b074d016e409897305f6016c071874f1152207c30d89ef22361d3c44f88510bea17cc0228491114e21c410e88eb13de01ac03380650a463bd42cc865d1f6a1afc35c88e10fe2238a10ec8eb116627bc4b9874f1152207c4538871004a0004035806700ca134c2918ef50b322b3c332865d11c2115410e82190c6a18dc35f841f00e63dfa409c02507ba0ce417d806900ca0afc3d5c2630db343940594549817a01c21d3c61b13dd0bee30f8a1280b7050c1d3854901c60e9c17d86fb00b61eaa1d3c2fb0df6038c36c805b074d1ef61ee802480b725cc000805b0c361d3c4f7889f114e22a410d90ef0f8e21c440f845708b64ae43328421083e15cc76343a78db200941ee8143074d1b660a188ed00d6019417d88d71c32238473a889f10a2171c36c47ab91c6204c47845499416204c51142fb8c3627bc01283dd07d20bec47683a7a386248a17dc9730e9e227c4288659028207e417d821b119a43942f98f5d04c612448aa88e085f743bc26c92d282870fa401240e3804a038c30f8615031a24fc49889350286233ca18892a828700949db83dd1205038e0c9802581c625cc0a1854913de00943a788a710e20bec46c821b0f5611ea17dc74f113e200c033806505f6065c09a81530706243217dc217031220c448693331291009630a80248287038c0128b450c2a26ea071c0250c3625cc5a28143074e248c17d80e301c201ac033806513de1ef44e28153032e4ccc10b8445139a3edc85b84570c0a46023decb4513de25cc0a183a712460bec0338065165e518c0cb8457026a399a17dc739083a25748a084090f7a038c3ae82fb2585050e0a189ef0a93186c01241438cb20e9c0a18549121e43bc3d581532666252a3d5c97300d601a40338065165e3e7c811900f1cae517c7f34549828625cc1d382170436019c032890f11b607560a981968287019c032874f113e21442fa81351f5e1d3c44f88510bea17cc0228135114e21c432c83a701c2034c033806521de19944a391b90f161eac0cb824903822edc0a1811b023a3b840ea8f9a874f25cc01293a50c360194033813513de065c10b88990c6a0dfc0fc814100d21dac20e83a70a91226603480650cbe21ac43a8803103e116c19c88990701251e035806700ca38ec3028e9c8cfb3d2c7bb86051ef500960128f39026a2d14800867d25f625fa33ec973004a2d14800861113de3ce4000806b00ce055470b8981043643bc7cf860520450096012897f042e2d14800897300021d3c418889f1ca621444a393c52665009601284910002184433e85e5130519f607080d31f390096000867d130a2d1480080e101a6009400a80231b7e085c0c48fb30c2227bc12489830bca180c25d90ef0c6a4c0a7d9cb4520021d3c44f88510be625fa6dfcb4520021d3c44f88031e7204d41c18e531b7e056c4bf4dbf9e7204d45a28e93200119f65a2900112e6019c03280250cfa36fc02b8faf000220c47299333128d20c63a7889f100601a4032838110623f9a7d7c217032d3e768fa8248968b187c9f19002967b03940699220966f1acc3404b3388124262598c40708563ecc92b4adf8c96149a4ffce7328b1263e1f18f9c8dbb090423846878d0e3b344c790fc894f27fc397815b094e180a343c6dd15be3b0a2fcc5f91662169459b45f98b4216a459e44a787b2056c7b4815b261a01641ec916f12b627fc1b89007094e1a1c01980010bf11a1e0ad930d00b227fc1b8872f07b245bc255847f095e404c0ac8b44894f0f648b7861716c6056c986805907b245bc4ad89ff06e2401c34384a70bf300cc30a8946894f0f648b7815b081e4c344ff895b0d0e01647d78263004a129c42b9119166e1ad49229131166609042fc86e32095404e207815b07b2461484a823703d64c94a4846878922098c343500786de27fa7b8c6cf1ee13f6e39286928bff1cdc09285ff0db53d8e10993f1088d071e7ed81c7038a3d8a7edccdb03863bf278dc25b0611396e7b28c6d200e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47cb48f180023f42270c00109c123b6000914e91d700049e948e3800247f2470c00126dd236e000935891b300044cc48d7800232aa467c00123f5233600092aa847b000411e48bb80024aa2459c00125b1228600092b2913300049084887800244d2436c00124a9217e000921286a700041a94857800244da144c001051103b600080ec8b7f00042df4033800200ca427c0012225210e366891c90331d0c21d8f0d09a641fc3b448179f063e143028f4c90171ce459947c184c6491a169c36d05a51ee61ee93328f0f359c88882171c911e0638280c08d4b190c4b0915f0c5d1a0e96e82268cc74a0431746078e860f0a2d3c0010e82523c5cf454582a64d0a295c0b3148e4edc5e343c3800210c4352430f80a61ee217dc26324e907e620781f885cf00043a1883d24aa1d9a0fcc0010e860f0a003c007179105ae206816b1201038611c943081a70b9c13181350fd5001ea11830f1756001c0698bbd0e821b84113862081a70c3c5d580d3000e2f1c1878ba317562cd43a7889f10a217cc2fa813501c22ed43648f3b148e04fc059827f0fd5038609a8b3523a23ab413186cb0fd63cec47e80b2800f0c3c5d5800701a7190c310400781a6001ca4240d3978a2f1c1878ba301a62db45d58b35177a3ec435c88a705ce21c409a80e10c6a190c5d7847b0cbe291c10b943081c32f1c5e28bbd0d723ec44528783000e2f140698b6d17562cd43b5876d0e4e1ca436b862b206a1de47e68a8e800f038400382fb061e07e45d48a4517424edc565439f974a46dc5dc435f881a4c2218ac43b1e1d0c3e1878bab0bca184430b860301a62cd45b68bc7175e1d3c453835f10e20c5425d885d173a291c10d847b0cca18d45568f2d081233ea18ac31516690d7e5da8bc717561794187860309221cdc59a889f10ee1a043428e5b04c619843f58a8f069b439c05943158002179430193a70e6e3dc49a884c117aa3e5c0198731036a1232187c61702b604d405993b5178d0bee59a87a5175507e60fc80e1083a0bec22b8817103e200c9d8834c85f703841878ad305f62e947c8834c861f07e40708b35087610743a788a1062a4ec440c939b061e115218aca3516124edc55d430f842e001c5d5830f062a18140c681950c42348466886591c8e00dc47c884f039233fa187c0ff0e9e227442d8007061e37dc303819508f215dc668852b00ee1e3441d430f83e21814187434d95a60bec1c14315842e44ec0c681950c42346466386591c8e00dc47c884f039233d2187c41d166a10ec3c3839f103e03fc0698007175618bc187934b1bd636840ca85790f424774663430f83f210745d5862f0c560fe439087270bd6522c277948f148e45d45d7400783f2038459a843f087610745d58bc727621d3c40f880b113e115422b8851042e0c3c1af8dcb000e1884723905302ea34cc18a86051b8644ec91b85eb0c550c565658a450e122e82003cdcb03ea03fc59a843f08762eac06990530a4e4b7c0ba934b227634cc6cd8dc3069a0c542be800686bf07e420e93b1103e115c22a8bab01a618d43b286431ba61f043809105175d0d366e592df0c0a44ec6e1430f966a50c409a83830bea055456442fba33e2e920fcc0d316d907560a4814081c32f140ea80e10aaa2f1a070cb3501a62db41b6841d03f21d045de80e1151e0b4e1ee933483f310740698b6d175607e4113c6430ecd07e65d78b3506da42bc72f8a4683ab2cd41b684090ec20c7c1ee838b04fe396c6e7414180022a7a072d03504d245a2070c6b905a5034e06980e10c862eaa070cbab01c2034c31a8b35175e03945e3885f28b503960008b350856509434140e180022cd4070874107c62cc2070d18f178e0004069864d0c9618d459a842b284a101c070835308da085c8778bae81c32ef435c8bc481a72cd45d5806b9a3a1c74393842b290a1db420389510c561d7442186cb289901a61f1846e80cf10c40b64065a2f2199202dc00128fd0096000888725ea0b3c46a40238d9e15aa010c6050a89005600086cd015e0c3c10e834d06be4d0c0f483af0b7a4a6c2c6852f002a28643f58118802b00b416793748003009400083e5168a000650988cd002a000401283d90c2a0ce4035806900ca0d8c160827f00ce04d401086ad0dae1d3c44f88a510a21e0c2fa805a804309fc131802506c60084727887710a217d444c402184fe00941b180230042008c17d4067804a0f6403480650582075430d89ef081e0394070806b00ce065c1c6872f0e521ed494480d30cc6487c31689e281a709fc012836310da22cc450802313fa3ec401040238d6a1afc5044001804a00541ec8001119a0094034806506c60b044c6826304fe215c4c24021804a0d8c13f8a02802b005445d806900ca394c4a982c0802b0054466802500d60194291861b0c2a07e4248874f113e229c428887107c600940338065004208dc0cb8ce1026a17ec4a44021804a05044f78663044d0056466802500ce01942cc80150042008c30d81f913de050445d91050b4e065a011c8cd004a1e041b18b3c802b233401280e501a601a403280150046104c46788bb06c60d5416085dd051650cc8e348cf804a2334072806900ca0054011861b11760d8c1aa82c1270e45741454021804200540c481630c2a1e02466c02500d201941f182c28f0322ec07280d300ce) (ReplayFast.packedGroup 6 0xf02499c7370bca1cc243dc737109e24fa1e0c5c10baa03b21dcc531006505fe1dc817f0781216e1678308886f10dc21c80ec82c31b2c73c414f82c2053a3dac655041a18c23c2c0a501d91bc696b80ec8caf1ab43558591279d18e63658a450212426a305c6cb1c6d128e02c907c867701fc251833b067f31bc3618bc8867701fc251833f0c360cea303c3591f91119637184e70d590cfe1e58363138232c402582a30e8a23cc420833f0dbe01f4232842d126603b2251c2a30e8a23cc37093f3101e110c22086ab0d5a19dc2c884eb231a03b219dcb9900fe128c19f841d07a21d243a282a311e60cec310818b030201e41de87b510f623f2251c33f083a0f44040833a874f1614a45433f87a20a8c3a288f3240a4c5c1db8e4d0b2605cc37280ed130601f44e0433b874e270218ac21301d909668ec943081431d3c44f88510c0d01fe050861b00fe1b0c00340a180fe1ad435f80a118ed07e6242852282cb086c87787851fce32fc31c863709460cfc19d40a180fe1b0c003816503821d1447982a30c1e0f44040884105821fcc13c80a10c2a01fc35f831515ca4edc5fe40a18c1e23cc3a283d10546210404082c104f21fcc4e080a10de21cb4844825912aa10bc2738fd309ba148a050c1f901410c560e0874507a20a8c42082c10e2227048e28657067244a40cb807f0d7e0c5482a8ac4862b01fc35f8ab907a2070418a928d13aa4ed2033c3cd00cd181e2f9867f21c901ee15188f300f60b020b2c07f0d7e29d40b2874505460f4442088f30c1e020416087f30c0d059603f874505460f4442088f30c1e020416082791382195c19c83692252045435f8b950d7e1d3c1e888f301020b04454881f0c16059447e460ba0e248120b2c89d10b6054402c81970a460594267860b1855298e1218948829f053c01948c787960d8423746578e8a0ca4195865690830ddc9a4407f908201fc3a4861b05b121065318841118d298e4208c72923319043159409115e14cc82148418d8a01fc2b8c61b000d04a60d5857080ff04a403f8b57081a24644208c72923306b461c48c7862a2d5a33cc6ed0dd603b2094c07f138a04a2303c2a30e8a104c4798607046e0f3404089c105820d54378872b0e3e19e4913899702a207aa378c3cd010227041a782a31611152e0408006825304a437881290a950e9e19c83a68a970f4415186c5000e0204160826321ca2b02094c3d100fe04a435c854b087631a22a5c4d3186904a6362800705461d141b983bd02e201fc479860f01020b0413c801e80ff2d5403f8129189d07e621283cb118d04a635c8c4b07a2231c21d8c5280ff01fc5aa88f312320f1478f914104fa09bc09481f918e504a65338b890436102439c837321de18d46398fc70e86152c0949161134d24665aa807f12321d2416c8615159124661e888c7087631ca03fca6516aa1ae44798919078a3c7c03f8a6303f231a2531caa7170a086c1a08d5f1b56282489449198d721d2448c82d90c2a298a48cc3d116aa1b1400388c7087618545658c0680ff450413e8f1f08121ce41b988f30e8a0a8c1de891902821194939937c80f72c8c30782a30e8a01ec03f88fd07720ef422092629647139c3758fd296131d143558b0926f9028630782a30e8a23cc21893eb0fa6181c59193171caa0ee46a18fe10b2a1d6c108914711fa03b40ac80a11c652c2627386f495d704fc79a4ae7853609bc1604adf84fa51da565d3b715dd298e5318bfe9593299c60193b715d5298e57393b714c52aee1c180b2953f0d8c98387190d960efa522c6cb1cfd28d62078fd680d309140344a33847e4122511c13f0ff90d762158d1d0cba44bc106835d11191fa61b98211041a1fa41e04a0ba7e6282c4074a198e6e447a509cd2b0ed126661f187411331282e1098da508890d261a4835701d9282606b912a940b1db410283e08043432479590d521a23f0401090c084771844124422b847608ac89787f9035a3a124f1c13113c61daa501c95b124127fe32486f30ed927f6996844913df19243b549e3a5be4cb24c5c449139524b60d6892d15be262a4e6c381070608b61318135268608b410e476f86d20ca4195876e939348545df876a93770af408682c09373257411e80ed021607aa4d8c4070856259a32ec42b1b6a3472177c36d0cba0f648a6899d05de46ca498c361126117de06b85dc80d7190c0354101a7e619242fb40b7821202da000c001020117fe00085fe8917000424547f980021fe21d7c001075d26be00089fe934f00047d548d5800223524ccc00116610f1e00083c68db7000436d499380023b7213cc00104f1052e000814a8f5f00043d7498d80023efa089c001022526260009458930b00047514601800218024c1c00121610dd6000837493030004a3d497f800252024b9c0012911257600093f688cb00042324957800246ea4a5c00126a922fe00088be89bb000426e49498002412a4a3c001203124fe00092ec92730004a0a493580024b8a11ac001046924c6000920e92570004777492380024efa1a5c001069524860008e72848f00041234917800224e245bc001116d120e000848292230004488491580024b52487c00120f524360008a329217000499445f7800217da481c00125890bc600082f08853000421448fd800242922dcc0010b711fce00087f291f3)) (q (ReplayFast.packedGroup 6 0x284c3b4829f06560b0a000c07f161252340bd874305ce0004395807b010210bc1e882c1053e0a6c33983c306ee05c49b8843108861cd421d945709721a245a5835712da006428f8133018a49ac124496d824625b45a34b4b9762147c591c135276a2b0225cd3df09710f0e3a188f3121e23ac3ad86d1078612e61b480d9022a49e2000c08107a20b0414d8377053e10bc39a88f31ea21a4c39884b9000246bca3988d522662ec428f4b098e921882579d0e513a12a36256838494630f444798841058201e449a435786ae01f416243ab87a21d0c39a88f31ea21a44349875b0d9e0f0c1d582c1057a01f41b4832b08821da21d5c743053e284c1d883ab235e1312173c6c905ce1b9c41e83d10e8623cc84293310e5a03b44ddc443289501ee03f867100f60f1413f926480f705ec03f8a8d0dda1bac479807b04a60a8c1e887ab137501ee03d817b00fe1d0c15186710e6a1d2447983d1146220a4307862080f705ec03f8743054621e457983d100f52bce338941b08fa2112173c8f30e260b9c38a4455a762207c22a8b2c95cf0b141d182be95bf03b456dc365052517e60bd843b0bf22d32568c9830bae1332262c3d1098a4e8c026819705820b1414f9128959b1b3c5914a1d943a065a540c6b90d8a2daa41ec4410dd220f24e8c9d10d722b324e8cad10d7a2bca28ec27f0a39259647986930e5619cc33a814b0c05255656f83d111e609fc4b29265029224d20bdc9550d7205ec63d41a3828e04a20bdc6c502f601fc5e48a8d0e8a0a8ca0d859313a223cc0d1920492ab05ec642490d8eb6243a43dc8d50c550dde479872d06ee23ac3494829850209c40194819a8d2286c14080328a3b23cc3499479086f19cc33a814e877b439457e437581ae03ac2ef433b8ce21d144798879098212bc43d417b82f6186c19d4305860a45521b5c6450cdd0cee0bd861110310ade0b98231032d05ee19d807f0d9223cc4878171067601fc0bd940b0e4a12dc8aa86c911e6243c9f2802f06ea0dac28e83bd056e0acc21b451d85520ab421bc71928a6148a1b5c17b067601fc4798375096e502c39291551c5a17042ea843716c905ee19d807f0d9223cc487802f0032286c1b5817b1ca20d64540827b061220a428e871a905323cc15f82c50746243412d442f81020f4416243cd803e2d920bdc36b00fe0cec0bd86c911e6243c1ba808107a205c40a390f1032e007c8f99473026606ac5a5436b867601fc04083d106d60d6413d82c486d720a419d807f0d9223cc487817106d60f44040817b15b60dd44aa842f079a065a217cae7085d0f36131802f026a048c5b2915125e2514c29184910799255619d807f0d9223cc1e8808121e20f0428d868f0e4a3cc45b2482980fe1b2434b8491105105ee4798363073a13344aa817a95b70cec03f86c911e6243c00c8a1b06ea1cd43a28671134e31124f7d4530e250f363a7889f10a217ec1e648298e9e227c42885f3182910be4148718879b439456d43b7879a10bc0b983b6867701fc584833b0e92045c5ad89ef0e9e229c43880070d7a29cc62c8be915ab086c957481980fe20641b5c8f306d6120a40cc74900fe0cec08b8ad516e21af440c4b71981e4edc5394b5b8d920d8c1ce92bf25792d5e32a934d25bd20a650492bf10521be25a2d27f230d2cf6677830c966723cc34b8691098224d2597c8f3165d2cc639a88f3126a252ca1e4b2f806624d4256943c964723cc34b84ad11d92c263a4807f0d922b143104ae78d924e141b28fa4958b23cc4f384bb1ee21a3c33a814a949b173c2de80ec93df2e4c35e8b70938b0d8c266433b80fe1b2447987451c4245cc3388059138a01fc19d9230938b279c43dc87b10890cee19d807e92570364414c0e90491206652693b7174d0cee7108671095a4a1a03fc07f0c360cea12cc643168d094e3a1844313dd01fe129807f04b220a45aa874308763c343f4881886770cec00389178d861af46314253905231344148a6504b2094c3a1874f114e22a4438881f09b1094e1298b871053096436180070e8601fc47983d1010243c448b843b1e6220f41e089150dce10b41b289691051245e19d86b516b91b7e8d792730a45136623d84d922e91b762c3871284b31b7436f86bd1776185436e8c530dba094c48b8b8d180e24ac3a792fb115204d440f8259187524ae36e86df0d7a2eec0408253171a0dcc1e88a6b276e2bbc99984091e3e2b9c95a81350f920bf40cc91e889a71dec99981991e85096612c84d2922f1b745ad46df8dba0cec63446dd8dba1ad419d86df18b2245c30a8c0e922f1ad4129833b17260dcc1e880a115ee450499984091e3e271495a813514e61f2417e819922a11b7e35a833b16bd1b7619d8b08885b23cc36688cf0e35094e03f8253080e109480443b3803202d2129c33b04a6245c21886151645094e1e68b2f00fe23cc36f8917085a10bc4aa86dd0b260d8c874808126ae0b0c29182c507560ecc90c8252922f2cbc0bd807e8dbf0f3403f833b11e60d8c4958b2282f70d8c36f83cd08de245c878833502f5245e4798ac5122e11ba597c7d316c92c8e5848bbb0d7a31a2584c6b50d862f0a572c5270b1a2ae2565c04f016a272a564d4750e291b76479835301da25a436e4ac592d211a255cc5e502b30564091863094cf03548f3487b854a21ea4aac42f085a) (q (ReplayFast.packedGroup 6 0xa7e059829f12a645ca14fc0b3053e29948738a28853f02e400088f30bf21b8440784ad083a04042fe90e7053d17f65458e5f154117e663790e7156916ae370880f095b10d42564101901e4fcc10985d10202249a256c8f306c610cc1e087188757171c4be40b9800e02e41d586c50d7a31da1d5c007075623cc256848384fe421439684828b3b1d3c44f88510be630221d5c0070d7a1b1405c83ab18ed0876837821c87570eac30883ab095a02e435e859d17ce31542d0910516ba18d47968c3c8b3b1b2456283aa87f3106436883f88a3f1b346a044c5967a0c221fcc21d062202a42fe43ab800e02cc35e86c5017231dc35e86c307f202e41d5840d19f6318a1d5c4c50d7a0eaa262c6bd017212d225cc499173512d679f93b4828f1c940a344ad8d7a1b0c05c8c6287f3001c05c891715821b145b086bd21ca1d3c131889f22aa214424885f307550ef6131849122a90eae05c8c08851317a4144417f8dc61c6205cc00702fe184405c433f8c860fe43b5417f867e275c0bf86c518b605fc1de833f017219c446f86c50756007c3a78a75172a2fac453821b10e24aba22ac27f24e90ef61d5817f0d8a266464243ab82fe1b145b043778e9e22a440f88a710e245d410d841f08423f9c33285ab0b3a464a19fc17f0d861b14635417f82fe275c19f43578c6a3cb219fc6c302fe01fc637433b912e337c75985031d7d0a6e9648ea10a0243120bfc0b90c2223cc0bf89230ce202e436489e711be0a6c62242e7835e50da14dce210bca0a6c37182e70c56161c2c884b485cf38cc82184b4853730bc2f2862b0c6208345ab417f800223cc0bf833b05ce05fc000801f05361d0437093f308ea195a173c17f000223cc173833b85361d04370880f27e6192432b833302021112173c17f05361b0c407841d053f4ec440f8b87189a45d4532429b8d8631ba130c8f30e825114370880f27e610d4219835311421c620bfc6c318de26c45aa40e1800223cc48e8b20817302e44eb80e1174605fc07086c51821091e39a91de81c3038405c827f048e02e212cc9fd034e190c90a40e1800e05fc36281a30d8a05fc97d813518822d84070801e848f241443c41a381664ed409f8a7482ff02e48b9827f017223cc491917304c60ef20bdc8d5036218c205cc0b91ec905c64c489af048e500205cc33f0e8200043a488f30dc2203c9f98657066602e423a81010c4102e6109874911e60d8c38c88a10c4101fe479884280f7111c20782e9235a08bc22780eb0dca2a7a000c0010c2a01fc4aa800102f61d0c39a88f300f60a04138884f017219cc398935106e62c8a05cc28104e2213c3a18735105223f40bf407b87a200040bd874300fe1cd44798965098212bc47e807b0da21a24398884f05360984902843b134501ee479800100fe259425784c111fa12ec0bd83d10e86286c3488b330296213c5188171053e4dc40998431088610ec73e80b900f6050c0dd407b87a20d5c0b881a300f608ec99f40b980fe05ec34883d100022ccc0b8937108762d1c03f8001067625540bd825907a21a44599817126e21d0c518829f087639f44b284af11e61304308843111fa107425d85d913a20e540d180b915e62cb496993b508aa17e47de908f1e4e0b7c94e42598e861cd447986c9255a0b9c4f38a1b11fa2cc4427817f829605c43988e2d02661a2c221843b262247d40dd400180fe255400041478e56190c57d82268253133444c846e824b03641b4407b8ffe2b9a03cd059057d0006000861b00fe05ec0008079024a0eac140826304a60f4403d87430e6a23cc094868d24e24c141b98259083a10c422083ad02fe051c03e80ed0c8e1d9c2c487e107f21e1212cc17b0e8609643b5412980f6000403f817b075601e4092828104c60f443a188f3025210742188377095a24d40b88841055a051a256c37700fe01e40bd8001075601ec1408125025210c421d8441083a09c43a1873511e612b41d684b8895b01fc0bd83ab04e20a04131825307a21d0c479814700fa0ab4076859f0c8e1d9c9b6858f091e210489f414793a2065c10b823925a6051c5408a41027e2dda1bbc07f00f205ec00083ab00f6098c0bfc135028f40bc4e8412987a21d0c479876b14260ddc32192490a6e0a7c0bf90891a86123c47e4125850209ec1e887430e6a23cc367875d02521a2c25688fd10521cc40b88841024a342c1dd82ad032e10c411c841a82531cd4367875d04a60f443a188f30d1e1cb4339893502e221041dd829f086210ec178841b0ac61f840a3812922710eae129874311e620f4a228ad101d901e6000861b00fe05ec173800104a60f4403d874311e60eac4e8872b0e5a19cc518829f142610c421d83b100f21a24262835701da191c3b385890b1e1f8428f9153036e1e164b08b468a3f1f84566866f2502062409944c585ce094c39a88f3098a1d741788acd083608e433781470252191c3c2909a80f301fc0bd874300f60b9c1d58a31053e284c1d8843b0ce61cb4395825311e61a5c76a875b0da201e449a851f00fa01240c8818b01da04cc0f586470cde410c940451f82f61d0c1e8807f05ce01ec1d58a31053e284c1d886970da2147a03cc17b00fe0b9c03d8743075628c414f8a130d2e1b441d883d100f2147e1628bb1143912e64d38b4680031eac00043c3a8a6492c3b343778e86) (ReplayFast.packedGroup 6 0x38f226cc48f0e4e1aba25ed0f521fe13ec76744b1a1c63ac427d90dc88cb2ae429a80e9265e2b9219fc72f067e258221fc6eb135d0f3646a8533113218aa03dcec506c60ba41ee840f22620f3428c807a879b1b849f9843311321c621b8c52716310dbe972931086b70db439c924d290e09f43f5414f86de053c25e8902845310fc21e88d8834b10fc794948483470f74481851c82d30f7403c8dce815308fc29c812313950096a18835f042e02a432f8635004902e60668b288143007c58240798172185405080790d7e30dc5aa86ef034a3134114801f063a05a49da874f026a229ca188c6710e2085ca1d8be282cb104c1f1823718f9028605c80a1096e119425880b2814302840d28165034602cc33890e50e9e098c44f88791e922144248801f0be62cfa0b2c0a10ce206947ab83cd017223cc20b801f167e09fc1b890150722124409a8e92814302e403c86b9034a13640d18b5d06b630f203cc56b00f202e40b280b318d618540508c1082cb01e40b2815307ba4ccc5b0456b82ca069403c80b918822d841adc01f035a3d44567848c82cb069405c835b0c2a059228ec911005a05021adc8f301720e3c1ad44d9817223cc1c7c27f06e20f741c7838b0292243225acc730d6a31fa258d3b521ca04d413186030e561a4a254c643291e4fc4376895c86e31cb41b7837111d64052236c301268d119625b851c885b00bc29a41718e82523c0b843cd834a08a20eac3dd08120754999422986b602e41e6867111e60f741149015118212a448143cd82ca1afc532835b02ca1afc1e68c6f05de2d521e6c35b07ba1afc6268b870436357c2328b5482cb01e453a8079182201e41ad8165190a0bbc5b04165817202041ee807909ea2d846358a1118b62e5461582d302ca2ac21ccc27d02ae4c321adc0b90c36068a114c2811ff9068e05c86150166068c35c8229096a3022114c2290ce21cd405c88f321ca4ed43a793b104c6239444f88a7103e21e47fe8c0d0e822144438849109524bcc2f983cd0e622fec529862509b22dd20d1c4b103450a7e09a9310845308a40d1428d964e11b2114c6bf0b3906a62c385890259069630d80b8834701e4070c1a3182103062c486f480ff12dc8aa40798172185406080b9254a030403c831d018201e420c80b900020384216807e81c30d6436689d704f6038203fc0c106b201fc366871a80ff01fc2fe80b9018201fc2e0807903520d64344860711e600940d2856b0ca9069610981a4835301fc14f41a5834a1064000840106b608a40f340e19d7a443c184407f8182038403f8b6481c302e42e080c100f203841ac88f301da1b9415082cd0bf2393475e84e5229606a413c40e1818202e403c86890d8a084c08c80e104c60a345bc82f9177e04d481780b2851b23cc397872d11f2139428d848e81c31b1420e80c106b21b3405c80011d7a0a3403f874f113e2274428880d0732038458a8f5d161d1b1603c81a50172030430386130e462422344c41901523f8a216c0d501b21754216446583124cca1add10f1f3101e600080c10d9a23cc05c835b123a4a9423283590d9a105403c8fa888cb0304366851f06b623cc48e846480f3443c13b807886b7030405c808106b61d3c44f88030caf305457e870914f1194e0d986470c5e1cbc7944647836618c22d5cf1b057d09b600d826d27f115ae36688f3119e245438a42838506055c3f540c1818212c630a80b8860b193496f429fa34e30da060c29f017216ac36489d9018223cc2b5890f181600641828adb01da02d495143058d92171c2598bc109621214182456b853e02e42d586c913b223cc6058adf053e02e42d586c913b215ac479890f005e14d46058a1b05aa06bc3238b46835f0dec21f81af0809191e2f6864d036218ca2b5c6c90b8e52342598bc1238a15aa2d5c0b90c3603042d5801f0bf916ae2d580c1053e02e4000864708120db447983dd01024ccc8a0814922a209bc0a091a105860d441b284ad087e260c48a8c650782192c2cbc53309c6165a323c0c10bfb47545ae45ab8182119605990e508ca16767318c0088cb1ad433f859c879b1d3c44f88510be62fda14fc465079a0a7a23ac72d06de0dc4475943c88cb02e430a8464853f030414f446581821d3c44f8851053e1b2460a85f30bea29e4248813f0ca62bf214fcc7b0d6a31ba130c3e302ff0d8c16282c3051e0cd41998ac88203084c23540c181720004479829f0182098408040c182fe03041e6c7350d9250345b240c182fe2d940608c6e853f05fc05c800111e6007c1e685ab053e1d0448e86e1101e11d43ab875b083a3d8c22284650d5a1aac4c1932109ca44943958a0b057e247c77586db03d6085c9698b2c8b5702e40bf801f0b562d922fcc8f30d5a1c6415083c08a330d8c8988471040a113c37282a10a324c821e6c8f30d96247414fc3cd02fd08ce119836a82ff0a7c05c800111e605fc2fc891d0eb60f749f9880f04261b848c687410bfa0db47e79141266623648a887a918c917f69f9880f04261b843a08475088a1aac3568329264219dc89282c28bf305fc14f80b900022d941ee88f306da10248a0933304a2454409186e505423ffc3f9425186da10248a084ad04a24542256c36d0812450496183fc82ff0a7c05c840f05d20f5c51a820506c623cc040898f05860a841e0817f01d9)))) (q (q (ReplayFast.packedGroup 6 0x1c120a1c0790e9a227c43b87fd026a050a0afc0b300f228fc5c3815f14462dd20afc07908ce17945bf4025804a057c20a86d10e721d720afc0790e9a227c01288eb10a2057c5f18bd116764cf413193c50fd5057e03c874d113e0094475887705a6057a1b7c13510a201e41b785f518010dbe43b93bb06dd057e59f93bb16a9009600a802502be1254368873500f21d3444f880301660e0c96d8c0c892b01e43a6889f100602cc27088770a3a1c24600836f8d02126c30d8ba282bf1844012c15f002a02cc01280790e9a227c401836f092a1386527870917a1125603c874d113e200c36880b3114e21c424a870917f6086c760943b0cca0ce473680e0892b01e43a6889f10a2213c529436f804a01e43a68615114e21c400a836f149e2f745ce821b08f6199431a8b3b17b216a47968bea86df009403c80b30e9a227c4018383026a057c30a8735002a229c43888a51066088c14189f3184230cc62f8b4f0bca4c449a88661092213044728c5b11f206d43f484e118a90a0e10d92af000d088e39a807911d2295452f8a7914b6179498893510c2a12442608a3b11ca23e452381b509c24434536415f802a009403c874d113e200c05983832312010c44e880d00c222a440f88a710e221dc111851d27de1c244da8bfb18022fd410d91750d02099c0b3865f0cca107c31b815f17a1088e03c874d113e200c0598383026a21dc1118be30d0212449888bd8844701e43a6889f100602cc1c18135114e21c443b814304464c4424886150d02001c56a8c4c844701e43a6889f10064fbc1c191890086227440680611152207c453887110ee30746198c3713b6059c10d917508f61a041338665083e18dc0afc4950445050e532836f14b50096012814303ee057c5ba41438286009403c854d03ee2dd43a5889f10a20a0c596454d802a02cc03c8a3f276e2dd43fe802516e601e43a688a710e2227c41f813517061cd45bf8b2d2622198430a8491172a2ab4a1d81c90a99050e00a8a3f0166015e03c87fd027e18445ba402596e62e1c03c829116ea1d2c44f88770d02126c30a8b6c802b01e400a874d113e22a4401881f028600944e680b3029e4d0c11c8419015e07a436980570bfa319c7e58b4e8bfb106405786d31f9630ca012c5fd004a01e43a6889f1006050c7d38b3b035a2f622fec02500f21d3444f880302863e9c308854580f21d3444f88510c36015c2f982c78932001a02bc2c7167d009602b80250da201e43a6889f10a2057c05991891f0217ca0afc0790e9a227c428815e877b1d3444f885123120ef42f94143826a054c55d402580ae050c03c874d113e21442fa813517ba267c03c874d114e21c444c80251675050e03c874d113e214402b81431eba31320a1c0790e9a229c438889f10a20a4450085f5026a2d540128c3680af015c0a18bfb0bfa1154059405780f21d34453887100ae26dc5fd85fd0166054c2a245fd936e01e43a688a710e2227c4018383026a15165fb8025167d015e18e80b300ae2f8c03c84670bca2f6202bc15500f21d3444f887700ae17f454885448bfb2d544968c368a8b1854003405788324ddc0aa80790e9a229c4388b65188a009462f401580f22df400a8b830472015c2a288c52685015e20c849f00ad087644f885120f2186c5b6405796e62df400a8b8300f22e1c308949716e9005600a8b9512ea25c420c81c100f21d2c45288a70f0621c402b8b730da602bc7e58b75002a2e5403c874b113e200c30a814f16da02cc2d487b10672087202bd43b0b4a2324a3e81f50e1618dc18d91a2802b1b3420c80150472471c30d8611170e2dd48f08b73015e172c3709343253611fc02b40158d9a106403c8b830e9617f45b980af002a3f2c5ba401582aa053c3d580148bfb01e43a5889f10a2232c5ba82910be62e1c2488af887230a1436983910f0a1cb48284157826a055c2fe4785850a274c1c889810e5a3972301c6cd01220234822830c8a8b08e42a241f782b61e120afc2850c0617ca0a7c15f02b607dc0a78bb303264d0a1cdc11d00250bf623d8ae905f9059e21081670735240e95c837681bb034406e836891db0cfc39846038bea124409a860328d9182e36484ab1cf2182c522858f130614ec118864521bd0a0e14282830fd604d42fec1490bf612442fe46038e5a420221bc4bb26210a2625d843703ee0a24301478593a60a143c2908126a2130448148eb82b60f747b4485b80620d6413c86cd0816216a324c6cf022e437c2e586430c9218e631c885691cb17949858526918b02cc09a87fc9183098c09a8f72912f025c44b48a1a16a2d5228ec51d14c9226603c8c3705222f6244bc5a30a99213e99593de90870c9c153480f87821c6a3ffc4bb1da910de97f9397086e3dca3f4c8a5106648bc0034785882a4f5c2fe946d0e5a2af20a7c72f029d12a69d584a883ab0db40ea42e786f60b9a21cc4390fd11dce2158a02802b106400a45b7820616da362c0290d891a2627a86888ddf12ac476433f8e520cfa370c5cb12f9179e017891e895719cc546412b875a04aa0fbc5e70955047e08f81f688b3039c22c46db8a021dca362c01b12e51ad607f94508d1314249214607a85224e2191c323118917f64e9897e8bf348744a3459d80f22c749d78a868ad7430486484f721a1147603c8a4f0522294a28cc6d3014e) (ReplayFast.packedGroup 6 0x1845928b1b160e169403c874b16322294453878310e244443328a87042e0c740598b0509b64ed2030c01500f21d2c44f885100c22c2c04f8b111d1641e458e8b0d0e6a09d4582409f802a232c0504061802a018430a8b1080c3005403c874b113e21442f9849100c2171c4cd80a080c3005403c874b113e21442f98491161a0a4458e86c90d2e098c36c801500f22c341488b1d160e1d2c4528783082e0a14070405789760554945899b26a24c4474840258ea2227c3e38f15007e074200ac169013e009400a80790166018409c805723121ff413181351ee6057c0b380790e9a22a440f88a50f06227c40180b30342195a0b3ca29027e2a5a0afc0b300f200543fe8135004a46241318f73285e182c04f4139816601e40af918902721d34454881f114a1e0c44f880304c61ff4030809f004a059c32b819f0343068409f8bf70f0e30420d0c07914b61e1c53a419f834204fc0cf8bf68343296c0cfc1472109059e308809e827302cc03c80150ffa018404f8a29027e04e20afc06100af02cc04f8057147d01860598015013e196401280790e92070411c815f0d9e067c8c4874d04c6229444e88a90f06203440f8061108e256c54489590c3651a459a864916ba2d846b3903522222d0419e85750b5a059c916419f847201e43fe813516fe50c4596415f813e08e400a80b3004a01e40af91890e9a098c4528783033e2a245a38b65028e391c842859922222d820cfc09f016601e43fe81350c2208e4206943103ca15145ec415f813e01e45b9861116ea08743a5415ba72e056c144409f802a057c04f80250342067c03c874d1152207c4ad8a8914762d3c10d8d6709062d820d0cb2d033f027c927802482bf027c22a802481c3007c5448b4f167633ec1658b60813f009400a807901661d343fe889f026a200c41f838104c603840af809f083628ec5448b4f1d820d0467d8b6082bf005403c874d113e200c07080b3004a2144596838104c622943c18a89169e057c59f85f3092245545b091110b4a16a459d948d1669057e0708b4f002a2a244ad8b4700f21d3444f8803016600943fe8135165a0e0413188a50f0618547b99311000e2cec2f384c10b4224d4888822316c1038600a8025016601e43a687fd026a227c41f88030702098c00f809f113a203403088a9103e229c43887c702be067c07093ef0e1226d45fd91751d82099c21081a10f8a11ec5fa86371125038600a80250e9202cc03c874d113e200c1c082630ffa04d441f809f114e21c40af8283114a1e0c4288a5f14a652342f9852b0922455478e80e0850701e43a6889f100602cc452878309c20bec384809717f63b041a0828301c10bee059807914be294c1de80e105971694888419f80f21d3444f88030166005401287fd026a229c438838104c6007c41f809f02be3dcc0cf8c3314b62f64760809706823104141d1552632340a0cfc0b300f200543fe8135004a1d3444f88030702098c7b988a710e2007c41f809f02be229441987c7274e4c449a88615092213044728007033206d449a819f0446099c5ee889718b5099e76082e5256d088e05980790e9a227c401838104c64214012419f8446293a0afcaa114524edc54b8f73152604de30a8282813f2a2c5c18a3f276e2dd47b98b73012e2dfc988861509224bbc5b64025802a009404f813702be2d5455480790e9a22a440f88a50f0630dc637819f10161e1c635419f80f218443a6889f17c60dbc3dc415f813e04dc0af80790e9a4c543088b3f093a15c209bc09f004a01e43a688a9103e227c3e38015026e067c5328c4d0436115c20e8b5507ba134a0cfc15f00f21d34454881f113e4cf45448a3b169e086c22d83dd05be357c6cd8a0905ad057e03c874d113e050e03c87c1267904de00a801f16aa027c03c874d113e0bec99e409f80f21d3444f8803002a02cc09b809f0286299438486111801050e03c874d113e200c9d78a290e1204e63088a96813f027c03c87fd026a08e4a188894826f005401280b3013e01e43a688a9103e227c401801f026e29945548c4d04361c246b38c0118d630dc1ab90ee826f01e43a6889d101a01844538871275e23fc5508a29276e086c54b8615151e40141bb409f80f21d3444f880311422a22012cb87004a01e409b8b750e96227c04f8b2c826f2e1c0128b2d01a7056c03c8f6b0fd5009600a834d151500560128ac30029027e069933c802b009400a80790166027c09b87fd181a102c123413780f21ff446090e4813f02cc00a802500f2057c3fe8143013e04dc09f8b3f016601e43fe813f0e9a227c401918904c61b4c20585190cae2fdc3ae833f0c860bb4390871d0ed650243f688d8826f050c5328a5300f21d3444f88770d02127430d8a46813f02cc03c815f0e9a227440680611152207c44f87c723121ff402182630da6027c09b813f136a30045fd826722ea3b0420e842106722cfc2058311012a02b495b819911e211cc3bb87c30341027e51d80790e9a02cc5328a530ffa04e48c48267285e227440680610086239c03c874d113e214429e82dd0be64f8452d8497148e1dd43bb80810f161e643e187ef107601d404f819f059614a465c8ca3195a332c16780ad036a0ee20a1c0b30c2a050c30880790e9a22744068061114e21c444f87c705ba12540038b4f0436401448144958e6e)) (q (ReplayFast.packedGroup 6 0x141c27c8eaa86af0a7c1ab86bd09710dd600a8b6280f701ec2048b6486e34f0c46a862c80f72d941b68bb300f5055672b815520410dbe075901686b7135c5a142cb8182148a128c0490c3104e633b84d881a70cac1b4407b80f609f45b28e6905a60754165836f027211f41b8801504a2035c05885650b8a33540698c8685d33ca432a413985960dc41b78b651cd2075403d802f06da0ddc09c85eb0c564ccc927916f05a609f430d866704a2035c058856506b60ba415086ad05420cac9c1437186de2d9473481d505a601ec1ba802f06da04e42f5862b06e219521bbcb6505a601ec1bac0e704a10dbe1658b651cd2075401782d306da01ec298825101ce04e21abc6bd0d862ffa19ec50f106a1d2a174c61d0e8d0b2e165807b0c3a068a165cb651cd20754018933305a60db403d82e9059645fc39e818b06ad0b2e5b28e6903aa0db439c836f067a121c165433d85d20dbc0408b651cd2075401882d306da01ec19e8357a3420b0c1a88250867b2d94174807b05a60d5c19e86ac86df2d948b7862086af1b9412842e996ca0b4c999924f22de01ec17483570c3e0dbc278837181d609421b7c61f0bb2062c146435796ca39a40ea803106da0ba48d082d300f60d5c1ba85d901020b0c08a836886af2d9473481d506da0ba48b787390c4202043a386de85d32d94927916f266639a40ea836d0e720ba430f873d09861764939818b02750cf615082508677140c00342e980f6068a14fc29f05d2301213ec27d26f50bbe162884305810ba624c849d17c90a7e24d849d17a509de1748c7483a7005450b41a3802a321a0bbc01516d1055627d9022824b03ac092415381ce03541b441398372424203dc33d02ee04e40408153067a0bbc03d8399081e3b140d18139071e263c04083d7053e09dc058833b094a0d5c3948741071a055407581d282ab2484234834f02a90d5e4c489af086610d40d4852d0ac90cee09c8081081e263c1c7839903460a7c13b8739039d0a7e19e840f02720f5c39c914d06761cbc394872d06aa26bc271829f039d09ce325827283a703a429681d282ab2484076815508d6081c3b6434d9cc2108c161433d82d204e430f8c8683a712940e942e985d212d203dc13901020f5c03d817e86770f5c162431fa52618b20e9c5b903a6159218ec4a1182d0bee6238c3f0d6630ea174c6b90d7e31a2165c4e5091247e214fc4a50a5a123a14dc079190d0a4655586c1156d0a36261813a8513277c71184fb141a336c14481c51ea90a267af84fb1ec10a1601784c8850708dc23841d18b261d9a0a9c23702a6074213ac831098d099e490828c8273129c09c41d3a38a473a0cfc19f0d3a1a7c865419fa0ba1a6c833418584ce39ec34d8e82829303f403b413b82ce001a09cc139081e0f640a4818507b2103c15a813b277a11c4234807d230a4ccc1c6822f1d8a1ca40cf8719066e2454227419f82262a7c0758587025905261ec8139135604e413a83d9081e259c1b1826f0292067c0bb842516c90526207896707b20d8c161833305d208bc137898f07124cd402a814913823b1403d87f301da454427486e303a60f3484e427587b2103c1c68729063e4f1c0e8c3d9081e074423542738a6618ca133c69d1c1d06161c9818525d5050e850909f09f63a3a09cc139081e0f640a193bd056a062c1c94143827218841ec840f22fe062c3949338827304e430e8169028508b60b48b62827318841eb840f284645fc9e083cf125e1ca41c5933904de04d40cf8339179204e464242238e7239a41b689a6843b1d7417886d483ef161476541d1871a04ac0cb41a1806e00d466d419f85861134234416786761a1a0adc29b02b5057e30290ca82b73a9486884ff2191055e07591c882ab0cac379414fa196419c34f90d882872d8c1778c86827304e436086bb18c504ee0c29398827304e45fd87bd189904e62d4870b112221442fa8c1505de2cfa070c29b0ad5034e39e831e8173260c26640a181423dca057c5e913c502869cb84bb0d9e4d447648051091609cc05880d9021614ec8ab406184a61d0c0308643044e198c2c785350d4a027e01781b680c310ec70f40578e86089a012c5e511ca11fc318401580c200545838057146e2c6c10d809f004a02840ad8b11127a01e43a8889f1152214440f80af150e359c2418b24815f10540ab83908143009404f801500ae28dc03c80b3276e2c4425d87ff04c63c5414f8b18804b005458e802500f21d4444f81431609009604f853d002a2c6c02b8a37160e01e405993af276e2c4410d8937127601e43a89405113e229c45487c710e2207c332847b08b615cc081863503fe0c643cf8797004a04ec51792b703320dc204fc015160e015c51b8b1b04362c3404f80a1015e2a1c10d807925825014839841d03321dec58240af80f21d440fb8b11127a227c453885110e2055ca1d92af21022c9423a8b0a814300545868b0700ae28dc58d80b3276e2c4410d874f114e21c495786151615027e00a8b1d013e01e458682911622034c582409f802a2c740598079161a0a445888b190bca119a02bc05700c3005405c4057802a2c6c03c874b00c22c3404f80a10d9e1064057805701c1027e00a8b1b00f21d2c454881f00c22c3404f80a1082e1b4c057814f01c33f2c588409f802a2c1c059859d276a08b48724061802a) (q (ReplayFast.packedGroup 6 0x1e5c04d936101f2408c77b8591011a24c207cc0770f12209411b83e308f24d3c81540f1a4a2059204dc3e3046e409a01ac6bf00da1af411b83e30382065c01a80f901e203f436090391dfa02340ec89311fbe16442ca9033207e11e404d9107104d026e9a7903c806b08dc1f1806d032e1afc35e81c106c201dc3c4878b104a1e5c36d80350136023c0ec8931110e1b542c890250a824d8481345419df611e49a78f00813700d403b878b0f2e1e2435e82370382026c2a0856d1a9e1b622b6cfdf26c23ba22a0c23707c6409204dc03500ee1e243df82370d7e1af40e0808d126215b42c8809b1fba497c7d0409b86aa0f8c0368237032e05441b080b500ee1e2441090230a7a515201ac0770f1e1df41f181c108a2087c56e81ef1f3601dc3c7877d0382114456e86db0f161e5c3c48825046e0f8c03681970d7e1af41b0808f03b224c444385911f7600d47738ee308f24d3c7724035806a026c2a08fbc8db70f8c0b646d99f464d8476c46d5a0763c0c01a935f207d16ce37e85b28d7f08dc1f186be8d9b03e407e90268d8303e407e8fa28d7f104c08046bd846e104c049858d12620f8c08040df811e037c45d85de8d7300cc47e87f489c7138c5424129879604a2356d1ff032205fa34ed48f04a6386c076468791f2101233bc1a1244516b62be85ac8cbf0a1c29a91d70b1e1db232bc6c90901110631084410c9d02ae2b385630156132216bc01f05ad19261c68c488c6f27bc2914619a82649bc38944b38966045a307d13b19aa1cfc2b145b181ae035422245ad81f60c5c36d453f8ade14fc2d8400f8f662094302857d001e389a1d3d48b074e16b2305d0a9208518068a49062850b006414241c79c46071c27f89de8bfb3c9470984fb1e45170602e80631d3916e67bb8e2909f63dd22d6c5910cdd168e61f84d71759071e0e38fdf038e3bcc7ac427984f20c1a2ced249090a13bc243862a8b2f09bc72345718d92286c9c584ab00651536721854c854b0a9446a4565949a159a2aac051118504a641e8363086204a49f5454d8956052c7b844f389e61cfc3474545949a25f229dca6b15de04fc603452d9216159a274ca77027e304a271ca9b027e28b2249ccdb19020b947b743dd8eb611c21dbcaff0d662bd2165c08100f61d1415184e313820f7427483b706c60d3c49884e709263f4c4a082ca89d30a8c1db87d3086213a433c452b80a24da2294d13b0fc615a228ec0071d161b04a4a4029805200ca28cd00d058113a612088c689cb49742b344e38e8a0a8c420860f04f20f72137c2530e8609ba270c0e701d21be226dd379281203b20fcc1f90ac5136615786aa89a71c9c48c44c78c964e5225cc7e508d512d62b091ea8963192c37593f0895b0d54141c41307c60a0a1e6c5a3000d02a61e680a90891129e78886a11e7912961348aea89431cdc2f2814711d9126e1a184ee872f020408785dc805300a442d417b803205ea02dc01b00b500361cb800c84e717ac1394499811e1bc2115c5950455125e9d68984887f1d0421f432180f6489a0bdc0db02f5016e014805a801b0c84006424f81f6093a04fc09f208512563798d2b0b1e165496e448f9ce21d9a1ded3a912320ef2245c10f2579120e1be90a888eb242c43d446d895e13049d388fd0bce24d44994469842e501459644678ece4a3c3374441831a4c4221bc14b262100960da8024871b0e3403c83df87a2373a1eec08113590ece260803281530ecc05443cd847e104c565425183160942054c23f0152262a1e4c4310e8626221e3c04902c902be39380ae878b01ec059438f8c9a24521c6c01500f20f8c6e7438b910248e2112c31908a608921b6cb431672135c5af430b926a269a169ca4d12d109f6364830a84df199c17884410ed508b62c485870ed9008684980208447014423640a1886e028204bca9d012e2f5a0eac1150bb505a64f686008283064c7234139886a06da090c0e701d210d44ff407b8e7201ec2338e6908120db40b483c50e8a0a8c87d91851d5e0484137894b02820f1c939813882d30e3c03d874108ce0db42048e6907ba0b4c0ea90af04fa4ccc018867704460f3203dc169079201ea0b4c07b07be4f8c1c7407b80f608b42048739213211a4116836d081205a423a83dd071a0e2c09a826318da304c63c8c8313f621f42fa4475a2e208b2234d24f045910a63a189ba881f471438d427fa4ee1db203dc46706da42bc03d41cf82b6001a03dc3dd039e01ec0b490e0839f0f749f1846908ea0f74233836d266a450413f826f2666102473487391d7245441dc91a1036a1fcc0e7840f0c424e0c4c1864b0dce17042cb440fa6660db42048643081e120c21e8428890712b4374876c88eb0f74233914106da4cd4137933308120f32234d17108cf0f74233807b288208b21cfc29f073d119e2aa822c863b0c745f8428d83220a3222dc3fd085219ba216c42d1169115688e91970ed106ee0dd820b041a1daa227c64d25ed10ee7908f091dc211dc709442599023d9a20bc983148910562c78662805700ac04980d1273e04f42e384c8881f062433743d99c1a4dfc31643d78b9618821e6d1e918ca0ee607382d507710ef688b80ec87730ff41058402873303ac15343938b0a26fa1c8c75d0cce1544315438f87ba01ea1c4d36d19aa1c4a1bbc4b106ee3aa428090da86ef) (ReplayFast.packedGroup 6 0x293421e927a8403046404986cb0e5210141098763130609741fd87170b9649ea056c6cb0122032408c862704224fd43ae852f0126080448e825d087202b212ec6cb01f2260c83442118eb21c8c20142019c121b2c06481190c4614bc049875d27ea1cc41b980a7015b50840d140a78d96193460580f881231b2c05380ad0121032639c9426815b0fd4313875d0e720462048c6cb0052029c68482d104be097429780910192188c10080ad0c8a105a100c6cb0c9a293438987650ebe0ffc3ac8730815b00a405386cb0a6203243118d0904ba006c211852f015a120418f946b1e5208443d7875920224e3400a873d190d02b6014801f014e1b2c29880c90c463424168825d084614bc04885c70aa6153c5268f290eb24e34056873d1d121c3c3109383262102b668482d104be0974016801b084602443d180ad0e29032631681190e42509a056cf290c46238443682110eb2102439880ad02c6185c22085190e8d02b605687531da629e2056c2010e8d029e01486cb014e1d741f883ed07ea18c42f285eb015a159c2b485cb0b8e16f4264801b019102b601486cb014e50343ae83f507da0fc405680b1027a006c2e585bd0193099431887270c5e1da416d80e70ca902b636580a70eba04242e78968814f024436587210eb21c8c38e86470c56029c0568566814f1c8431586470e3a1c8c3ac8091014e02b62e58a4d0fda49ea053c721120200a436587a7027900a6365840b005202b43298cfb1586180c1ac80c906220c2405382cd0ff2293438b40c9815a1b2c205875d19f62b0c30186530052032416682f90ac903261ac87230816180c365830d1f9a029c4438714815b00a420586cb0c4e14bc056875d08161c8c1ac8f292832100c46d80a70b9e131a056c0290a6214bc313809308161b2c016801906f6181c794840311b6233c16680a70622151400c8cfb178209d2014c4b520a64f0c31587210bd6032405680288193102c32986cb0ace13940648a4c898f102c365830d062225f416788be896b01ec08c412d96561acc58f40a9825a02a41dec727077903d607980f5203d124e338868f254e1822244c4cd056a1b24a1e83db091218da23cc031003a0a2a004cb01001109d613a9076851f0a3c19a9492889708f4224c643044e0cdc3b5414f9b0e22e40a7443f9ab242ea212d13d0d210fee2ca876526390f7e0229253105620bc8a187930a924c9a1dbc543017d0ed645186b50ff50ec63da864e860715ec181804881ff03fc905431582361f4217bc4fd000d0bd626682b521090b4e8dc884b0a7d0a662ca80ec84a31b2473793e30b2a4f0424041ef8a02001a0f2c2e507150766282800683571424003419f909a1f6c110416d8aea16ca0b2c10f022a0b0a0afcd230eb9039635980e482630aa490241018fe2045a07cc98305a5037e24f87350da245147a887252842037c078c07907be005206fc40b16c5032e71f8afe81930b3418640bda1ae057c7e140ab871a2da204dca39027e2c4a046c6430da61c843ac871d0c5a089c3b5820b066e136c17880a705ee391c088830c80cf161c18a4043899a146c8aa40118746443a004c3b715d900162498424800715fc350800500120044001920909bd00d61b1834f06c20f8c2098e11006a1654065843f0de900d61f18237017a104c235803506c60f8c11b84f5011a384415a83550d7a47dc04d82b10192037c03386ef0826062c0f5818101563384a1883fb1f1a0b64078875d1be2348c6fc8d3f1b06364c6d38e0108f21a8408d8043002503c63ab8781187502ae0748361069e112409884c7077a055ca208621096a2862033c413031608dc1a7835507c600d427a808d23ee0d8c1b080670192037c0f5802d005e04bc0d585d301561d5c2b086cf08d619ec39887631f1a0b642b540ab869e0d541f186bd006a13d41b18361046e019c06f802f0826471c50c80aa81bf104c12840c9846e104c0c581e481370f8c11b8e110826026a05ec03509ea03242c88ef1017903261f18363069e0d8411b803509ea056c033c58700ce4be47654035846e0f8c2098361069e0d8c01a846b00cf084c43693a901bd00d60338035046e0f8c2a58e5680cf00d41f180670a963a74046ce110179019e033803507c607041b0845108f202340788991019220ac416877d233a03e48cd81f30a963a62078c4cf01e20ac415a819f209e419417a90d881e33a9c34d8ea48193084c1b083e300ce023423c8035038211444c8882b105a1df48ce80c901f2466c0f8854b01e238ea07ccea121a60ac415a9061282e4132064c3950192466c75090d3056216d483040c9872a03240f882990a9638ec1d88e76811b08dc0b68887011a112a065d23f02d902f611b83e30826164404dc1011261019e01a86bd07c6152c74f40358d7a08dc1f181c106c20d3c228806d0d7e00d436680770f1e1df404d821f03e607bc0338ffb2172023c93188870b22433c861832301e20ec482f406787c608dc35f86cd00ee1e3c3be84510382026c05e821f019607bc0f98789104246ac01a83551136196403683e301e20e54033801f0caa164485b8ff91b820ec41da813113864174900908c81370f8c11b86bd204a0f8c11b86bf0d9a01dc3c587970382026c9b080f902ca1654498808d1ded059611b83e3205903e60e083e3046e1afc36680770f16))))) (q (q (q (ReplayFast.packedGroup 6 0x3340c98fd8818b07f42be8605139e18fa04fc2432756027c4a481130b26186c0a08191039d027e1028023013e0ccc21e82270e4e2584321862b090a425c01180210c2208e445a80c5031e00540a78c78818b19b406240df9486032c40d84e281ab153c90c40c58c36001c1428166813f190c11387270c5612140108a0509b6255c42e823b0c360a32034c1110c861dac3b68727065618ac2c7806880470084321804b00460444054849f08164dac3b6832b0222012c0108643047208c4958809e8153034c13f409f8c5e18ac33187270ed61dbc1f7849e80471cd410b80210c86008c96f862f0c5619b40cc82030e4e1cbc2f5876b242a0f0c0d683ef0eba091c00a861d00f6186c0c981910152421c34691a10581008e01086430046089c3b6872712c2064404f88b702821dc2054c0e1174a2b4c0e58a4a813f08e403d80eb087a22d401785350422091a011c04b0b1e008c3794069a756190c1d789490fce2582011c0df0b1e4eac06b84490e4e258499286432792008400a84850e4a1ca419a833700961de4011853517de007405a809f015206b44a880690282064407b80e1087625dc52540a980420dd204fc02100964eac321919500d225441ba4069805e2432011c07b00424eac3218531048e1b3c0eb841b20a601a4011897900d720a434a40698aaa0c3c34a4023a756190c01184bf08ea09c47c44021848a008432193eb1c8e01a4644876d0ee610cc08a810f018901a60548e47004201ac321806901aa4ff404f86a4818b0f8c3b84069818a00843b9806881b3190c86f86f2818b391c32193ab0e1e045426e85a7024102a67238643015228cc3b5876d065604541de40a98826391c0108643275610d43b984331372045412f408d811a01e40c28c78811b3b3c7618e971da238747468e811e3215f404288148043008432193eb00d603ac06c80e9011a391c2c185bb045a16240548662811b12c407480eb0c864fac035823f0cc6163c3b6846108c606443b840218c864fac03593ab0822127c12a825102720234946862b046603a42c184b10b1e162c299900b036e391c3b6802d003211840628463065e11343068021029e097603c8c78846709449d5808d0465094612a84110c864fac03593ab115e069c128843304ba26e41a5825f831a204a12ec4d303510236035808d28cd08ce321806b04aa04e431584110a6a00bc0db88b501aa08cc2d3826682731c9c2f681390ed50956208864312c218bc24785eb222a2f82128ca33045a0d2a112c1c10c8628f436991231d6e502488b844905e225720e8c59103a1084606f841a8403354495b41b58c86170c352809f04161db4386875d0ed61c9c3159043003a27d49f9944d0e1e07b403093ab0096174426180070cb219b430e81b5002a31e41cf841b05ba28f418382630402456435b8e411809080686e90ad044a40c204fc09f250106d62eb85c306c6248403440f99e663cdc3508f0a812741b487b86a121d5012e07c804b012609f42e88e47040245cc3388e210a2a06d439382a90d5d06d602580f90126174413e866f0c820dac9bc8982812703e4364809303a606d431586410c8a4de44c18667099906d63648f6d0369080607c804b0d9219bc320848083a7179498241b58126012c8eb90430cdd068e79290c30b82408c863908d214242f42bc81f5253105a6a20828e82c33b4c53b413d831a0f444e441179e6a2e92080c015188503e630e80c9871a310a05cd3370d2102b62eb8914814f00b473040938096172c0498e4725a2437c9d686c90c71024e02590df0b961b240498e6f04a244242ca84930df1024e2e58093022e12cc08084892919024e04991730b961b2405380ad01be4e2c058409b81362afa053c0930096172c86f86c922e6159c2c684808127012c86f85cb275a1b2439a80930ace1b8484d847f0c461634345805906d6005c522848106a624fc0bb40938b961b24207404b8c3a012c028c38d190d012e3368231048639bc0148914805719cc34a4029871a285a00bc0290d9600ac00b81ad081a1d743919150802f03e405c8623005600a436580c9012611e42f1852f002e04f4108875d27ea029c0b4820106420154028805900960eac89d8007051229e209ec2551a1102e607c80290126005c01586cb019211e40b081a30b7a02e477685e5014e0ec207cc02b00521b2c064809308f2046479681a301731b2c2e390770a5615a2049c0932786414c2b840938d9600a401582711a121cd49fa82810126188c46a8161240e508c1f581d2812712ac015828119f61b2c9bc88f90ae206d431884050a5e084c4c1912101f100ae01486cb00561cd4842915527161cac39687250cea34249bc830b036a414c31884050a5e25e410980b8802f1b2c00b40918eba1c8c1fe402b812200a4365809304ba04f460582ed0346293400bc017274e00aa0d1c6cb1cd504f604980290d96024412e8161240e068c1b28351027a29342de81b304ea51ac31741a380521b2c048825d01260584903825f0e2a1c6c1328275149a0cd415e83e907a2068a13ac1b3217e191a132c5cf110e0cdc31781b31499097e365840727ea0d8c32987230e363cbc2138a4c84bb06b4108940c815b04249b2409381221b2c06480930a5e14c408c862704221d7410080ad00360de477f868707f6084c4c187170b96) (ReplayFast.packedGroup 6 0x43c1d3800704f208744148879092201ac5e580051c16032c5218501068236c2046c019291e190c35294850e8201a40308021041648541f793ab19121bb40768023002a4d2c2508147067e017c30e807b0a6a2fbc71c8031003a010439a87570b7e042c1cf830d1a2a36b4678828b208e138a034c05f003232243768643290a523c3a080212756458c254844b286201a43978961222e096407683a1075a043c0cb406980be00643a093ab291e112ca1884a90042190c034808d04de154c4e4408d80d20064254805f19121bb43219485291e1d049d586a50c16082c3ac89b880d3017c00c87412756523c22594310952190c8b181c119121bb4a42802125be18bc315820b04b21c8407684dd05e216fc1ca93ff0216043c1d3919700d2130c00382a3027a361c0a185fd0b720c5c01e81a30f36422c27d8e8680d300643218c890dda4eaca42862f0416017ca4789b90eb6458c31585eb1031017e03d80190c8652143a080212756049c034808d25be18bc315820b012622f490a818d02f2054402f4093a4521c4443c406980d2190c093807b003232243769485291e1d049f98021275606243088e47011a18bc315820b26961c84076921509ba042c0d683ef0e220c1c10e408d80320624723861b000e06340c593ab0042190c03480150c3a01ec64486ed0e824fcc34c865922764aec4bc808d0e421cbc314860b0a7a0bc41768e1503da024c0e0822502a2241c1b8824b053a05540a18d8716a60c5c11091a5052d024e00a841b05ba28f40aa85fd038a0e2c725408d80f6006464486ed0c8652143a0802127562584105921505e24a5c090406980323224321948f27e64eac34e8057031a4fa40b2405f854a167a02bc64300325214a478c89275601065318e468047044408a8e468033187400c80231c8e036402080e70de60104176861100f6008c72380d90c86437c04f81a702721c740da40418032008c72393ab015a4eac00c80231c8e137430d859d00d2184406c80210c86017c04687270e3a1d0c3b0862b12c24aec9928093000e0b640208195012e17341c8805708160dd204bc6592682130c0778377097a07fc04b8f8f216640dc79e8ec303921e5204bc57d0c7a21943c686771c6a0c5472240938c363d4402b80d70de502360118e4701b2059a035ca8515363364516405f8046391c06c872502cd015e03d86d7268217c400a8c79070a0392020c197021e3c1c9a085f1070a0b6406640198c86008411387270c561c940118e4701b201a49d5861b0032458ca188a490082012c9a085f10a62154403540418c861db401082270e4e2584105806900460064a1883e106660c4c02b935d0382186c308934b264a18ac242909700f6391c32c8007008207ac20c801518f2017c86f82d921062dbc78c80df01c203d40cf405f92f214942cc9043073e11e4049808d158e025c07c805f01e6411c06290aa812f406c8238ef8811b2a542a38aaa8083190c3b68021044e1c9c4b0820b07c2186c315871d1c8e03642a981dd25763adc04c830302310066011861b00d21844321876d00ae0084113872712c2082c992862b090a425c03d8e47011a0f840db935d066600640178097000e035404c80410aa627d204cc6430e4e18ac38e8e4701b20e4475b9449179d010632c841b05ba00548218c790a7a437c16c908316de3c6407088630f2e037c07a8099013a01047c340df894e3d1a04bc021011a2924011861b0c86089c393862b0e4a391c06c804b268217c41c2408d8c86425c03d80690c22008c30d876d00ae0084113872712c24d2c10593250c56121420e87250e52391c2cc93ab0cb210f41f7845b05e2255c95d80ef022a043c0a0849f002a25e48218c790062468404686770f122184349908304c6037c04b80cb022f1aec003409799b6025c40b8507022e2b4a04bc09714ad037e06f8f19138e18ea0a0d097000e0b6426184bd1e320384432878d0f6e19dc7bf8e651c8a4f6471a40e18c7a18ec26a85812205036632185830b121a0a034c0e10046391c321814121be16ec0b387270e3a25841c880690eda082c1f7932e80d3008c72381410c8616ec03d80e10316049c94880d9066a18440c6806882cf11243798226828303840118e470282089c2c481390d49050672386430e4e18ac03d81218242410a09cc0230c861dac22482270416126437941218c220d0a070c0231c8e062c010864301c21c9c38e885d0c56258488b858303b60e4475b85350c360484524811900961772090c0231c8e190c393862b0b06445c9d58761116617dc24a411980f60084321876d14920f84194833328e211e415f40e18046391c3218449044e16240708961222e1264233411399a603de6f884fb1bcd0386321876b024e00849d585eb01ee082c0d680e1242903de0118e47044e16242248643013e119a070c18d02a205e435c409f8c86437c35240698e220aea011c0231c3e015c3218f0d04a64eac11c841514c5008e0118069013e01a401193ab0dce298a04fc20500f6008432182270e4e18ac4b08119088a03ac08c8497047210b2034c07b00464eac321876b0eda01a439386e70dd218ac4b0823d023222d40178a450a69008e011809f04860382066cfd90199039664180b3156631b40728b9681c3190c6b4876d0ed61c9c4b082030c563c1c992861b05b2)) (q (ReplayFast.packedGroup 6 0x1b2408f89e70a6a07548848127024200a40348cfb02520b5c99181dd037e02bc0cb91f505ea130407541298bca18c4182931103ba0434236939080d301ec02b808d0c2e1b244f38083023e14d401481290bca3bb43189311004a106c1f984c117aa01a2094c6c90106047c30b89e709d6049c0908029000e023436489e70106047c02581d5016e0e34389910902c2056c0dd82b505ea043434b867522c206bc1d941278d92012c041811f00ae03349d394832646253a090c2b90d92279c04688ad0c32012c041811f03aa04ec04686170d92020c08f84c119f60acc842838d0cea34241b2938f142e03aa08fc6e70dba49a2075c93506ca023402b804b00f607547378983013a4a8c20d409d926a06bc48a408380ae020c39d87430201020e39286c913ce1a4434788df00ae01ec9d38eed10520096012809c80af047c25d84b700ae1c9404186c90d22012c15a848b05e9020e02b87430e82098202bc11f010612ec3648a19095e12dc0258735025e015c77688e50f524fd409381bd03620d4c090802d0e2a4af438d868b0dd2043c09489dc80af04f4215813d086a10c402580eb025e248c364805706ce1c6c087826080af03b448a80570e2504f608f84b7009612ec3b58601138904be047888d12b5020e25784b709761b24025872b0e5e074c2f486910106256c41441278d92415c22f865e824312ec25788e512661ea40978c2f0379047e3648a190e6a047c9fa93110bca0564143808d08c9047e02586c901d626cc1ce86e7168e3d04394835c81d7039c07584330dd23d4a08cc2a90e1e053a02fc05f076901ce02f80728223017c6a240cf80be033a083c05f106d041602f919281ff16543b2946a8193070c08f40c786660c9c23740c3871a001c30f8c4281330264a1180c881330e3462480230c3e2eb2011c38d1892008c1c68c4907d2026461d86b7018502661c68c4907d2026462386bb01874f0461f409987d201ec570861722fe2fe4392943d210a12441318098817702ec17182e51b2d02ee6b982e11ae902966798d9f05c236ba04fc507000d022e37d8699011301e436340878c964d4c3b64085a1aa1a7c86340839a3a19742038f2880bf0e3402f8083142a508c4bd40838116020c042807b11e9021604f808b010602ec47d92b90f92459450a87090c2e23da041c09f142a021c042808900f602ec04192cf0fee1f3495c80a50165020e03d8a150106508c4944083942a0fa405d809f010627dc30b917f10722fec3928cd904ae27aa041c09f043628541f480bb0106017c04380851abe33b46a48107111d02ee30e8a14813f020c473408b942a185c04f87c922ca01ec045808311ba244c38489a8813f01ec0458083010e021446e8913259626a2045c3c500be021c042837f0116027c4a2840b024238ac4b5409f811602ec50a809f2572086c3e787cd10ea207422b841d1ad218d423d40bb942a027c002808b010e021405d88090f9a029696580a48177001438480a58c2e2fea04fc96308160dfc0888a148117020c50a88d106fe1ccc17592da8107285402f812700f6020c20681108107258c08c81c10176031c0618083010e022439d808b201603fc04f8d69212e4f2422a82091fea02942d889491faa1ac47f9865b033e18f2052c443010603b41ca8087011208247f588cd020a04241d283a31109027e07f808b2016046439d8733010e022409e809f22d63fb40a0807b0906021c04482090106050c326945d23ae07840528fd501da0cac7f4845312e9050e2e4837d227105061e98fea813f021c04480ff0232022c09e82090d623fcc3b28ff70426402c39d80830ca2050424680a50ab203b404f832913e23fa20a0c6230e66021c044873102820e847f541418112021c7fb92591fca265450384850d423fba09ec73b08a903fe39d811908aa022c07f8707010a02246b493c9041611141e98f128117046439d80870116022409e84551fe104f608c813d01ff01ec39981dd01fd04f639d808b010a022422a8f168273100421e80ec8233106439981190eb9049e03d8111081a2534002896282230bac74a405f80be278404183e713ca26344a6405f80be04444b1807b05d6214a090c2eb1dd9046603d82ea8223289402fd18f12be01ec203842b0c4a044447781ad10ba4bd422784010ed21fe402f838682232494043808505d63bb471589bc81ff0bac3ae40f98d92503207ac03311f23e52072c66510e61a02070cd110eb9037e103829881b3035c8f2403189de13c4018839881ab29cc09f8c0e819b235c4c940c58d6e001a056ca7114d1027e48a80ed0ed20ca438b409d8bce106a04cd31b0be5025e39e875309e6056a049c1f301fd015e0748056811b4e5c2a6406b805a05ea02dc02d00b501a639a830a80c313d41ab405f847e08aa02bc0eb0351006628f827b11960062021c40d281a05ac0d6835f13421002020c4ed0e7e19cca1e402387d2373a010c73d22fe1b2471086090a2a11f45c740198a3e0d6402183f8800b00143218019290a107401093ab004600540008f0d08d2165a011c005003232243768643290a523c9d5802305da0bc402040238c3a2d8a002c069067e017c30e807b0c860064a428c890dda523c3a093f300424eac35280610942082c9a5801501da4854011905307de023431587210bd6015c33685bf0216) (q (ReplayFast.packedGroup 6 0x1c8c3ac87330eae1ce43b4832b00ea0f441dd8a0f026237340bc800914f62abc6bb80e1046a09a48e540758e661c8c3ac8091264a01d2048c08100020d24399808713061ce438e80cd0ed2137406980ef192a0abc084832b0e6e13d40488135046a290c04d80cb192e38bc03b878b0f2e04d40d08421083e01cc05784771a4e34ec04e8cdc815f355c6c78ce7013b166c3ce4091810200041a4808713061c743b480d301de325415780911a0e343465284771a2502460c68c9480eb0ffc5b1406b8e661c8c3ac87570caa333c0358e071bb22da4048909111c64c940778d3d08ee36441578dc880d70f446e44001810e1c7439187330e42039c03583d11e6205cc2148dcd077600041ec8c4880d7021c04084f50e42325415782b300d6084c105862d018501ae1c6806b0e3a1c8c3ac873300ea1dac794864d1691025e39a873316b101d639187590e6601d47948b6880eb1c8c3ac87331bb2333c6c88d8116d200e412683ff00ea4c943c48d3d23560a52035c71d0e661c8431a876b00d618b40d98176810f025c30d8086812f0f8c6e6836301021cd43ac8733012e0f241658001017231e46e0869b04d6374204bc0e91b9a0d841aa834f06c61cd438e8721012e02e404e84dd12ae217c3b380ae81731cd438e8721090a07442c880af8c560bea04eccbd09ea37140a4879310461e2407e80e91b9a3704291809d005a485c0ba853d1a6205b40078dd10b2a372204ec7350e722504177409781d21c7c38e872109ce1abc35185950cf23c1c046c62b00d5021e1f183610e3a1d643908931135e08bc235946b041618b4035c7330c91015e2818dbc80ab054c06e871f0e3a045426e92e906d1012e6fd8cd3000e476c90d85051bcd01062848de2806b32d466286a119ad006600c8ce0804f038c2f9402389d24e9200cc42b284a008c31280870031008e2158241046e09147e280230e523d044f4891b037200b468d82d4804710aca1284071a3a1da422c80de804300d4141401987c600647e28ce080330f8c498899c802f01eca11801700961b2400c938914ce49ec42b401980421b2430f801909c24c1a00cc017040e084c10680e901b600843648a1b0032012c39a8d090046195c255938b0ae21a1c32791df00d6106c2a98ede8047195c02586c90bb607549a240178c3e01041b1807b00321cd40118027056645fca158055002e477c2b89163083501560208027056645fc393802309a218aa013c0410d92009c50d83512882008415383e90581009e15a82b924ce4212011c04128421c9484282b500f6508c00c804106c651040118097088e0d4416486c90042286c1b287350c2e0fa4a10819705de1ca43928055287a503c046804106c65104a1180231c0e1b242238019004230fc1b7838914360ee408c8d708047508c3648a1b008201ec00c873500ae185c1f494210e521c9405c9085056a009c0cb8023281a35841a68404804f508439280410d9202e43948057284651040108389004e0d9400c8179264a02743098022813b02c44ef8a5c80af01041b183650d92286c1a8944100420a9c8f782b30502508c025873502fa062402b892b281a008e0118b3880af1b2450d917f0e521c9c02583af090204cc59785da804f1b2450d804106a2510401082a7004e47bc30f804106c61b2401382b327c645fc393802106ca012c39a805703120db4a06824929060b9c2b84097840a381a02bc04105664f8c010836d00821b24159917f056a009c1b18057012e001a02bc04b0e6a03e45a240278c2e01041b19441004e187ca11844706a20b2403d83e928421c94842943d04c60ad42488197026a023400b804106c601eca11841d0672015c91a8ae080af01ec02b85fb10b24fb4570408da3c62d42013c3e90d92286c8bf87250172185c0138b2f00820d94364917f0e4a02e400c80b5009601eca20943d210a0ad430b80270c3e35a4010836d23c62d440cb932502ea39c493f8bad099e071c2d18a58804f187c013804122fe1c9484282b5287a1c9c8a9809d13064e54013804106a245fc3929085056a02745268e6f06ca0fdc013804106a245fc3929085056a027436480b91ad200841b280190e6a1594a07808c813b05bc10a8123032d02365d6835b187d010602086c90e36148408794210e4e012c95e8725287a153c31583d480830234364871b0a2e1c542c489a51c420102046c6c9285a0fa416181690589020e262826d19ed01fe0349423185101a61c68c7880af508c5bd403383e60c64049877d019d00ae257802a804b185c01486c900d2009404689e713b214d438a86e90066502c8b0829328164ab404e8b4680674e9c182880e804b01a4046808300ae1b24025807b0e6a279c95e80d100fe179477680eb262213040128935084a00ca03fc0690d921c6c046804b257a043c38a86e9010618043b5807f210a19d457389dc80ff012c03486c90e36023495e810f01a2020c08f83bf13ce185c02b882901d604041e881cc80d3020c364804b13ce047c03493db096e01fc1e183db0e1e04543b4876704260ca403393a70ca101a605780690d92020c30b802901d7279c0a586750d1e17fc34840af8d92023404189e7264633ec057815d029a076c472894f126a42142ff868e815f049c364808d01d602bc0f140eb844604249c78696815f012c041808d0c2e) (ReplayFast.packedGroup 6 0xd40248593100a48cc00e8cc30122222c38789870a52011c160830108f1011e0008015003a001c02a80490052164c9198cc30eae0244387832b11e6222c4c38529022a00d465a880508e64db434c82b3031a0f8c0c18cb3194a034c654804705e6046c0098cb6803b00a40008049100a11cc00e802f0b2648cc9b68699227600d419588f30e3a1c8c3ac87370eae1ce415a82b9021a013403a870f15ae0e5c945852902c60bcc37a8b79000a06ec6de8d871b3235dc6a380e1008e0e6a026c2b91b8a000401480490572164c919805500ae001a024c03500aa00a400a80010e6a1c7c38e87330d5e0b641ac870f009a33146f682b500920202026c02900021cd4399805505b21c3c00a800709fa01346664035802a00d202ac015013900a600a8029006b0ac41578cbc8053015400087350e661d5c01a82b900520e2416c8dcc805301540148001000e1cd4399806105b237cc1ac8c790d862a9a030c09b006b00d400a807919a500d602a801500021ccc3ab8c7900c2183c01a40558e3e1c7435580550d45018600a80010e6a1ccc39b806080ab1d5c00080150e6a1ccc39b82b10552334c659807900aa14a4030c4c3073e330a02ac079002a000439a87332202330c33f8c6c802b000438f871d0eae015400a860f012a136404a800100aa1d5c00a8529220244ec037928b0e7223cc2b1858506921c8c1798b79246e00bc39b801d02c60d640fb806d0e3a1ccc15b80610ece02aa04ac001000e025428380550eae44ec00a85292202158c91b802f0e4201bc94588f30b0a0d2439182f316f206f418080b90e6e007439c816308e6183c34c87590d4e364c0af8d550736369a04ac05500021d5c89d80150a5244042b19237005e1c84037928b11e616141a4872305e62de40de830101721cdc00e873902c611cc30786990152367468a8d4b0d4e04740098d8a80df015400087572276005429491010ac648dc04a87350e7211e403740a980aa00043ab80150a52440489d8563012a1cd439980a90552379c03783591cb502a602a80010eae0054307871f0e3a1aaa00ac7350e6e00042618055227601b400387330c42196400a8393015214240488de2802b000402a88f30e661d5c1b18389002a247464340a99bf237ec1698de680ab01b40148001000e1cd439b8041098614f402a91db0aba0e2c68040558e6a1cdc00084c30a7a00a400385090a0237b42ae838b19e5010603680af01ed00a600080070e6a1c7c38e87370e720b740148479056a41dc154884509de02d2014c2dd000200a402080a9016e48dc66a801d00de328400087330e6e188498f805507c632f2037c001016e48dc00e8cd5134a045400387330e6e02e431086670cda02c42838d011bfe01bc6b740b18e6e000439986210cda199c08a8cf11ac63794037c0b1263e07d40e0806f00a902e601d80391af502de0548001000e02b48e080b5822602be05787bb198902be27c8501198502b66808cf30a023282054c2b1057201d438e871f0d5e000439a87331b9a0b643878df304b901d615c82b111e6000438f871d0eb2161466a86ab06561c3c4838ad702e21bd2020c0750082013615c8dc4808301d4014804105ba0004003804d199a021e6f685011bf501d6014804105ba00040038049009a50d2030c6691c09013608480010eae44ec8808563016a02dc00e924100021ccc39b87e10c41012600087570092013489d91010ac5013615c8dc10572000400384fd1b99010600080070e6a1cdc3ab8cf9008233c426185290ace33cc23f84ff0992013465040418002001c2818d00805300a404a82dd0002001c39a87370eae021c0548061010214a426180750122010466140918a0e140c66640758e6a1cdc0008757012a0b74014808701520184040852909861ccc15c80751b79020600387350e6e1d5c6f685030a1237740488cc480c3000400387350e3e1c743998737015a02046ee8507198a0ac431086af05b21b8403040ad864a00047a292368153021c04a80010e6a1ccc39b87571be214a426180751bcd021e0008007010e140427d80811bcd021e043809d99a6026e15c8dcc810f025400080070e6a1cdc3ab84f909fa021c6f18ccd0123130c14286c5009a14b2043c001000e13e426780950e6a1c7c38e87590e661cdc39c8081198635ec1588621031619b43578d8b1a2a07ac6b1869f03921dfa040c32500021cdc36282d48053025400080070e6a1c7c38e87330e6e1d5c01484c3050a14a404080870a021b1404882b1009a1abc48582d900f2159c63c870f1be5024665b82e3196500a604a8001000e1d5c01480910a52020427c80868123000439a87330e6e0e7c03c80879b060b8c6d340819afa0b8c6cf4075871a0e7a014cd7b05c63672000c0010e6600a2000c0870002005600a807922b50006000871d0e6601d42c7858d00d501d6000873300ea321c3258c4280eb1c843158733188501ae3b38c868003186c04387350e3a1ccc39c800113060d24035863501e201d406680a9022a02440598c51154a09a40404091991e196c64d408199220acc64a40758e66321a035c38d010e00044c1808100d601d4040806b01224d7464a82af013627e464e409b8e3e1c743b386ab0ca21e940c68c9f0e6a1ccc39c800914f602b409f8c8c81230f4464a40758e3a00041a489830e6a)))) (q (q (ReplayFast.packedGroup 6 0x21fc638403580024b1c6c78d5707c600d401b818d1a1900d603887910f26200441188a3115636246c883d113f2365418d85750b6e0d1c10c8072803b064c00e40298e6a1ccc638873924c202ca00ec00100120b0a009c00900020afc27a87350e6e004c00e8cc30006333483b847d198a13f4669401d8006004c666850319a5004e0018013003a378c0488dfa803b000c00984f5010e1cd439b80090002128c8df40138d12002400940158002324a004c0150006000439a87330e7200746d98dfb001201e401a8029007209a416f8c711b460d0488783cb171500e60008003002a00746fd803505561d643ab803900760c2201ac0031b8a007600a8045006a007401d803f1922000403c87330e6a1ce4004826918e21c0c649403f800236e46c182df1b4d007601a8015003a00ee1e8910e803b01140008003003a4b1c00a87590eae0c2401c8db91b06369c01d84f500964d8c700403b800200543ac8757008a0c2401c8db91b4e00741278d8280731cd43998079155d00d602280010589007600e82ab1979007600a8cd300f21ccc39a80011976000c666870318e2288439c800902061d643ab82c51966012494a826906220c242ab910f19922b9c1d4856f198232a418c81fb0209005664f800119261a640018015003a1bfc3818dfd0d4e000c6f68501000e148c00092c7005200e493e929f0f1637d43cb858f0aae33e401f853d17dd007634c801500060074019c4f50112219c3c98ad8805335fc1558dc4803b1cd439b8007012214042848ded1bc646fc35384c3220201646fe853d19f200746bf401580061cd439b8ccd0e060054003809109fa330c66284c3220246fc353853d1942016466b8cb3003b0c6c51340158d320e3427a8003199a1c0c00087350eb21ccc3ab87390d8e31c44418825197a0aac6598049252a14541888cc50aae26446644003993e000c000801d000e0afc00a80af0e6a1ccc2c2800700021d643ab80290bba042c1888423071a00d414840298e6a1ccc16c86a70b0a1c74014810b0bc2199c03c806a80531d5c29440158e6a1cdc00e84c30aba14f464f80150006000439982c5057e0b64150800711e6063491e80ad0c42196417881ed005202fc65785011ac900a668b85011949007600180010eb21d5c390801d005200cc2c4803b06220c24085804711a60232024ccb30cfe330a023c71d0e461d643b5822904b500ee00e8423003a00cc19a85890dea00cc014871d0ed61ccc1c6858900061c8c3ac803b021608a45b1403b871a1ccc5598035800202ec6758ce305be33a2019c0290a2e327c39a871f0e3a1ccc354876704ed00a628b801d193e000c0008029058a00d41998032806b1c7438f86a911e6000439a87590e661d5c01983a300ce443c085830900f231e455780bb014a1a6c68240338e661c743b4829a805300745718335005203040008759003a161c00187230eae00cc18883090b56042c0d2832c80671ccc3918759071a108c1fe8b628053327c00180010e461d64399842f071a443c63c83fd008d00760018012802b1ccc39b866d0c41004e00082be8007000c64a82ab0e3a1c7c02c80150d5e1ccc00e838d18f2004c13587230eb2162437987ed008d007664a800305561c7438f8059002a1abc399838d18f2004c13585890de60cdc3b587230eb21fb419880d700021d5c6698db91bb6369c782801d0bbe1574680830d05c22aca00ec0011b7203ec02c80151be200746fc857700c61cd43ac87370eae1ce42e2866b1286020c6b781c10065004e6f994428007000c03c8c9507a2011401a80290006004c27a87350e3e1c7439987390a2e060c0c986af001229ec63c813f009200ec71740498e6a1ccc09640478e662d9c3598096808b0aac64a4035992a0aac64a81830006004c01a84f5000236146c58cb51a52362456c8789104a011428b8d8d001e16bc6c8923f1b29011638f871d008900d6009871f0e3a00d4022c5170d5d00d600180130e66145c034869f193100a664a82ab005200d201dc001007634bc6ad8ce51b0900ee07d8ad90f1e1df40498d2708ee355a01ac001031a060c6528d0f1a1a344c7018d0680533254014818d194900a664a80290556004c27a8001006a48fc28b818d1a2e343c6868d2501f60c8a01acc9500060aac00980010a2e063468b8d0f1a1a16b468f40298026325428b80288007004c28b801309ea32543ac875719a606340af8003030634fa001cdf10052000c1558d92800700046dc80fb25ce1e240078dff0f66046c00192831c0248fc6ed40298e3e1c749064013800e02d464a80290026334c2c2871f0e3a0aac01a86ab24d900d601d81831a7e00046dc8d93062e03ec02e83d103260f8c23b92231ade376c3c481f113f2041c6ff8579227637e2009c0290b0a325400380010e6a1d64399850705b200d41558699196a060c654938303263294657811b03e2004c2f0810b071a07ac879849d2395004e02287350e721964402913b08e611e46648013076e32dc17c8ca0805332546618de7006a0f8c01440358e6a1c7c38e873305b20aac35540298556060c69b80011b5a362c18b805d01f60f449c1819308ee34546b18dd51db627e43c48de5227647346f0401d8e6a1cdc23f854f0995005639a87370a2646fa000c7350eae1ce4000800711e60054014832b00aa) (ReplayFast.packedGroup 6 0x44b41588ad7029e01fc33e805900c600ac00880d5078900f600893930fbe06040c58063005611447bc90271f7a3c9c08d81f1039200f4079821f0fae1f543d687b70f2e05149ec879d0a7a0b1c539804b008a019e0158011078a016460c813f14f9000e001802b00220f1402c8bfb027e2982032c02b16c9016e7148f7703de3df201fd17f0001006e03d8059003500ae9f180008037006c0168162802308dc008402180023f6c8bf401d8d8a016a008c01d00420044209818727b90086209933a803b00ac209846b08e20ca4000944127c6474a008c41308d6008400e820b139600442ac803e803b000430e801d00aa104ca1184b88097000430e83e706c6012c0c8807d07ba4af2031c7dd0001018600087550e4a0e1202fc61d00010176004851c80970004a20804a80ab0f3c000404b80021f7402a4047808e06ac19d82f71d65011e0238ebb00963b0a024d0fd00923b32023c1d9008e43b202cc6170001014e9e0800080a3039c8c140458be6156c01dc041022e014a007ce311f2607bc7c54005867601147bc8cd51eed000e30e800f000a014403d803b027e000a002c611001e0012028c02100b24fac30e805080b304d429c823f004219bc25680110abe0f1a02bc8b106de178202ac3e502fd001e286800680a7142c003404f8a1e001a026c511000d012e27b8006809313ec003404789fe001a022c4f9000d010e2d480068083135c003403f8c5e026201ac633013100ae0d68098805317b404c402587c61f743564023803248ea00fd44100010066a118000802b0fa400040138b42001a002c38d1835000e1c68a7e80030e34643838d00022e5c00c8b6280030e3403d80b30002000c0118c1280070e34002800f18ba004c00a8c83003e02641c686d100f602cc002840b000229dc62e821b142e185400385a9111201943328339083a21ac3e3880304f6000c0158311059e10dc02985f8803f0e34009807b0166001400a800114ee310c2f2801f026a0e0c3e5880910e20bf200fc38d18da320c53b821b2622185424880071cb616a40724013871a01ec059800114ee2acc00f838d1566000453b821b00f611440128c830026359c09a881d014221c409b8bec803f0e346368269216a310c40388090bca21a43e688710d0a1244988813505f900161c68b6280030e345b18099071a001400f801519060e34002801f18ba06b4206807b0166285c00e802905da2fb42f385a5007e085c00081e9026a0e0c9d28809182621c49e5852680030e3450b8005003e103401482ed003a179c01f8217035a2fb462e81df01460bfc000886f087a019c01a403f835a103402781e701ea028c17f8273027100ee1c68b0280734c9409585ef041e029c22e40378c56026201ac5a51ad6064c6e3401987c60062019ca83027e2a62000c001008500a6000875c803b0004424401580021982009c0b319062acc6168b968023000488f400f800a0262004c49d000d000e2058401033208041c04001992a065400a801109ea1c8400980010c62030a000c001001e000c00880090ba225bc2e385d50e3a1da41c785368003003c001801100121744000875701fe1c5200ac00300024d5c007820d0006004400e808f0baa174448a927a8027002400880030ba2003c2c387230eb20ba439980aa8023003c00180011bbe199c9ab400f801e1cdc39a80110e66002400183d7098500460048015001e00440098003005200cc39b87350e66001c2e5838d053d00ce0078dde80531ccc39b83d70e661cdc3108029006615e47198de08067064c6b185c30bae00046d6805d0df600cc6f488f300be375419b80ed0416352c0cd818d1a2900ce00087571cb100a602080068023003c0098dff000236dc00387350e6e14042838def1bca440423e84c319fa41dc29e8028801f0054009800900061bec000875709ea146c38a800f1b6e37946ff881111e61e44400818d0326347c6b688a31bb20cdc1e0820b033a354a007c0010eae1c5428d851709ea1bec0c1818d032600d40198ad911e61e3c3c888010fb2022c0078d391a2e35944518dd7066e0f0410580c91a99003e56c879110021e343c480fb00ba15f42d6800f1a52349c0fa88a30f4234d40088d2c80671d643ab8df11bce34fc019815e806b00046d68daf1a5e343c019c57d0c0a0f7a00ec0012332000a00ac0130012000c00e8dc90066357400a85d5000236a402e86fb0eae145c38a8dc111e615f4912805f1b750056009800900061cd439b80071bbe172c2618014806705f400e402983ca360200ecdc91a62004c00480290c0a370428b89a5003900a60018009002600a439987370c42145c28d8dc11d6a36f2014c7350e6e17442e584c3003b001c00acdbd0a0e3732009cccf002632a40fe8009002a13d428b851b198a330c302857d24a620ac8a19327287e329200ac7330e6e188400a873700061ccc31085cb0e6a130c661839f000e166426780790679005600187350e6e17442e58007098602bc6694013830632f2004c00300024d5a001c0030012005464f8703193500260008009058600040018c8b258e00540048013003a00d418b80770f2220041a28733000e1cd439b8757071a00dc6388491063a00a4019869903f100de000800319164b1c00a80090026007401a831700ee1e4440083450e661ce40598735071a)) (q (ReplayFast.packedGroup 5 0x42012d0c1217a07bc74d401398b2010c63f400f801e010c009402380a21bda00ed13b249200da002c00518bd005e138801c8007000c02b4001802e0002010c00306dd006e30f80008027000c5c0401180060da2007c0031721001e0018124800b010c5e6400380020f94000861f00b2001c02f802b0006001400880130072003a009c02b00ba309a007c5f3001e2152008c06300560174634400f906621a459b803b0086314a002c003000a06240c88217004a018c0158011078a019c53e8c731dae0024a4b8e4122da09a41c58ca680070004012802b00220f143aa872500421244007800314fa00f45f9400380c6008439f8491000a062402f802b0026000c62c8c25022e01047c74013800a085c1e2804315e2006a007c06300421cfc248800503120644012805500be0f1402c853d0bb2421c177826300260f34025800f027e006a009c02500be14f42ec8005031206440158c6100ce004c0074021804a017c0158011078a00840198263058e39040118a60800b0014013803980120b1c248802b18de00ce0158011078a01840108a5104c62baa002c005004f0164003c02b18290016003802500560044002802394fa006e015801100862964031802b0022011453940058072098c002802700aa018c008819700360bba003d39300aa016402f8063005600441e2800317f629840118007000a00cc720826305de1b14010403380c6004403d805909220cec0ec8047093638d2003d3930046017c02c8bfb004a0154031801100f6001c0198343003613bc17782630096124416380610bb22f6c5ef81170091012e015801100be298402c8bfb007339041e240238056017c02c8bfb004a018c0114033832e009e0008055272645fc39493250056019420383ff084e00e42384007804a062c003402580020154012840700c9008e0118026800f01b49c9805f00c6013442a804b1066009c6118c57006601042488006809b017c02c8bfb000617d2025c02b00be01645fd800300c621544198c59022e3e4c026804f0bb21244004804100c2307a01ec6cf21f23902019c00122fe1c94010868f056a0f72013c05f005600441e2805917f6298462784a51545008e62c8c530012009a002c03d000a000c021802308de0d8c0334023807a16640028003008600449c987df00aa018c015807b00b201a40ab804b221e0ac415680c71af2008c0198a2a80d300040018043080e47fc033404b80aa018c015801102ae13c40258363069e449c8e9814f13aa29ba025c47112d2019a002c03d0316018c7be800505ee3dd439f8f76807b000403e81810316017c031803d00ca335420391ff08e2) (q (ReplayFast.packedGroup 4 0x130c1779343132d001e001801b00be00347ad9407005649ec06c800b264a001c161811512ae00d2006c0030036014c0028007039d002e029800300be006c0038031001605d401682a701b2073a005c05f00b2006c00380e71eb60a9c6e38017143e011a003c1810005001627784f1005e03a40ba40038036014c01380050006000402f8007056a0ab40c88011001a03646e3800f1b0e008c2b9800a802313bc243801c801b001c03e8027000a0a040c882ad056a09c4001805f1b0e00446e380230ae6003c005c013008210fc7dc800b001a0442009c05f004e00040158012801f008c31a8005000e0ab4131800300be009c000802b00f61074010922b029e02f400780b318fe1c0491a4023804e001400382ad0056000402f80290046053c0094029800a001c1568d87004e00ac000805f010a004a008c001005617647ad927b0bc2255c255913f005200da003c007039e009c002827b0002017c06c8010800f009c002827b000200c427880070585001601380050d221c9401f40058036009c02f800100561b3c002401180221dc2001c05300fe009c015800100be2c5c6128c310036009c015800100be001408b80430d9e371c50d80d900060a9c7ec40278056006c0138c6f006703146e740278056014c63d40058bb200146e34011822a) (ReplayFast.packedGroup 2 0xa801f003600040198001000606040bc8053000a016c02c801900f62bdc60780d50012002c0124001800e000c0c0817900a6001402d80590002006403d8c2718d214ec020800b21923a7404f80248017000c0bc817d264a078c003818100b2014c000807b143e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35630 : (runProg 6 (evenMask 217) (s35630,get4 s35630 0) p35630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 34] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6631 := (m.poolC false [34, 36] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6663 := (m.poolC false [36, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h107 h108 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s35630 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,Z7377,(R u1 Z5 1)⟩,⟨Z728,(R (R Z4680 u53 53) u117 117),Z728,Z728⟩,⟨(R Z1497 u125 125),(R (R Z5775 u53 53) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2177 108),(R Z6710 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3789,(R Z7630 u116 116),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z906 84),(R (R Z5204 u53 53) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1694 65),(R Z5868 u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z6816 u116 116),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z4246,Z7831,(R u7 Z343 7)⟩,⟨Z1114,(R Z5416 u63 63),Z1114,Z1114⟩,⟨Z1828,(R Z6094 u116 116),Z1828,Z1828⟩,⟨Z2888,(R Z6944 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4478 u107 107),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5633,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1997 7),Z6390,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3333,(R Z7143 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7445 u28 28),(R u65 Z25 65)⟩,⟨(R Z780 u12 12),Z4721,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1559,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1559,Z1559⟩,⟨(R u108 (R Z2289 u107 107) 108),Z6731,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩⟩,⟨⟨Z286,Z3860,(R Z7690 u28 28),Z286⟩,⟨(R u84 Z950 84),(R (R Z5294 u53 53) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1729,Z5954,Z1729,Z1729⟩,⟨Z2632,(R Z6843 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z415 65),Z4302,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z5498 u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z1862 108),(R u61 Z6159 61),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2952 121),(R Z6992 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4542,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1368,(R Z5663 u107 107),Z1368,Z1368⟩,⟨Z2041,(R u61 Z6467 61),Z2041,Z2041⟩,⟨Z3385,Z7196,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,(R Z7488 u116 116),(R u1 Z42 1)⟩,⟨(R u76 Z801 76),Z4988,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1597,(R (R (R Z5832 u45 45) u53 53) u117 117),Z1597,Z1597⟩,⟨Z2429,Z6758,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z306 7),(R Z3943 u45 45),(R (R Z7746 u28 28) u116 116),(R u7 Z306 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5336 u29 29) u53 53) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1758,Z5994,Z1758,Z1758⟩,⟨Z2678,Z6866,Z2678,Z2678⟩⟩,⟨⟨Z460,(R Z4366 u63 63),Z460,Z460⟩,⟨Z1197,(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),Z1197,Z1197⟩,⟨Z1928,(R (R u61 Z6227 61) u116 116),Z1928,Z1928⟩,⟨(R u121 Z3055 121),(R Z7029 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z652,(R Z4588 u63 63),Z652,Z652⟩,⟨Z1393,Z5700,Z1393,Z1393⟩,⟨Z2062,(R Z6542 u28 28),Z2062,Z2062⟩,⟨Z3443,(R (R Z7255 u28 28) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R Z7592 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R Z5041 u63 63),Z859,Z859⟩,⟨Z1638,(R Z5851 u63 63),Z1638,Z1638⟩,⟨(R (R Z2478 u46 46) u64 64),Z6788,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4098,Z7777,(R u71 Z327 71)⟩,⟨Z1079,(R (R Z5396 u45 45) u63 63),Z1079,Z1079⟩,⟨Z1791,Z6042,Z1791,Z1791⟩,⟨Z2856,(R Z6907 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z486,(R (R Z4418 u29 29) u63 63),Z486,Z486⟩,⟨(R u84 Z1225 84),(R (R (R Z5581 u29 29) u53 53) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1969,Z6314,Z1969,Z1969⟩,⟨Z3255,Z7075,Z3255,Z3255⟩⟩,⟨⟨Z692,(R Z4643 u45 45),Z692,Z692⟩,⟨(R u76 Z1436 76),Z5738,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2081,Z6606,Z2081,Z2081⟩,⟨Z3500,(R Z7305 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R Z7390 u116 116),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),Z4698,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1533 126),(R (R Z5779 u53 53) u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),Z6716,(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3820,(R Z7641 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z910,(R (R (R Z5231 u29 29) u53 53) u117 117),Z910,Z910⟩,⟨(R u65 Z1701 65),(R Z5872 u63 63),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2592,Z6823,Z2592,Z2592⟩⟩,⟨⟨(R u71 Z363 71),Z4266,(R Z7852 u116 116),(R u71 Z363 71)⟩,⟨Z1124,Z5444,Z1124,Z1124⟩,⟨Z1837,Z6110,Z1837,Z1837⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6961 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z4498 u53 53) u117 117),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1322,Z5640,Z1322,Z1322⟩,⟨(R u71 Z2013 71),Z6414,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3351,Z7152,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R Z7450 u28 28),(R u65 Z29 65)⟩,⟨(R u76 Z785 76),(R (R Z4933 u53 53) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1582,(R (R Z5810 u63 63) u107 107),Z1582,Z1582⟩,⟨Z2339,(R Z6738 u28 28),Z2339,Z2339⟩⟩,⟨⟨Z290,Z3864,Z7698,Z290⟩,⟨(R u84 Z997 84),(R (R Z5299 u53 53) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1741,Z5962,Z1741,Z1741⟩,⟨(R Z2660 u116 116),Z6848,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4311 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5505 u53 53) u63 63) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1896 u45 45) u53 53),Z6182,(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R u121 Z2957 121),(R Z6998 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,(R Z4559 u45 45),Z631,Z631⟩,⟨Z1375,(R Z5678 u107 107),Z1375,Z1375⟩,⟨Z2047,(R Z6494 u28 28),Z2047,Z2047⟩,⟨Z3412,Z7204,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R Z7510 u116 116),(R u65 Z62 65)⟩,⟨Z808,Z4999,Z808,Z808⟩,⟨Z1602,(R (R Z5837 u45 45) u63 63),Z1602,Z1602⟩,⟨Z2437,Z6767,Z2437,Z2437⟩⟩,⟨⟨(R u7 Z314 7),Z3963,(R (R Z7752 u28 28) u116 116),(R u7 Z314 7)⟩,⟨(R Z1044 u29 29),Z5353,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1762,Z6006,Z1762,Z1762⟩,⟨(R u126 Z2809 126),(R Z6872 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4382 u29 29),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1209 84),(R (R Z5564 u29 29) u45 45),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 (R Z6255 u28 28) 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3071,Z7038,Z3071,Z3071⟩⟩,⟨⟨Z663,(R (R (R Z4606 u53 53) u107 107) u117 117),Z663,Z663⟩,⟨Z1424,(R (R (R Z5704 u53 53) u63 63) u117 117),Z1424,Z1424⟩,⟨Z2069,(R Z6558 u28 28),Z2069,Z2069⟩,⟨Z3454,(R Z7270 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,Z7602,(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z5045,Z882,Z882⟩,⟨(R Z1654 u128 128),(R Z5856 u63 63),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u108 Z2487 108),Z6794,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4108 u53 53) u117 117),Z7798,(R u71 Z331 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5404 u53 53) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1803,Z6054,Z1803,Z1803⟩,⟨Z2860,Z6917,Z2860,Z2860⟩⟩,⟨⟨(R Z514 u12 12),Z4430,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1232,(R (R Z5586 u29 29) u63 63),Z1232,Z1232⟩,⟨(R Z1975 u110 110),Z6330,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7084,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z703 u110 110),Z4650,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5746 u63 63),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2119 121),Z6626,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3506,Z7332,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3611,Z7416,(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R (R Z4711 u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1541 126),(R (R Z5783 u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6720,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,(R Z7649 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z932,Z5256,Z932,Z932⟩,⟨Z1712,(R u61 Z5899 61),Z1712,Z1712⟩,⟨(R Z2608 u116 116),Z6831,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4282 u45 45),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1128,(R (R Z5469 u53 53) u117 117),Z1128,Z1128⟩,⟨(R Z1844 u44 44),(R Z6130 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2920,(R Z6969 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4510 u63 63),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1339,Z5644,Z1339,Z1339⟩,⟨(R u71 Z2021 71),Z6438,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3357,(R Z7161 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3653,(R Z7466 u116 116),(R u65 Z33 65)⟩,⟨(R u76 Z791 76),(R (R Z4948 u53 53) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1586,(R (R Z5815 u63 63) u107 107),Z1586,Z1586⟩,⟨(R (R Z2346 u110 110) u125 125),Z6743,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z294,Z3881,Z7715,Z294⟩,⟨(R u84 Z1002 84),(R (R Z5307 u53 53) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1749,(R u61 Z5971 61),Z1749,Z1749⟩,⟨(R Z2664 u116 116),(R Z6854 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4330,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R Z5521 u29 29),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1902,(R Z6194 u28 28),Z1902,Z1902⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7007 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z638,Z4570,Z638,Z638⟩,⟨Z1384,Z5690,Z1384,Z1384⟩,⟨Z2052,(R u61 Z6507 61),Z2052,Z2052⟩,⟨Z3418,Z7231,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,Z7547,(R u65 Z67 65)⟩,⟨(R u1 Z823 1),(R Z5011 u63 63),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨(R Z2449 u107 107),Z6780,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4067 u29 29),(R (R Z7761 u28 28) u116 116),(R u71 Z318 71)⟩,⟨Z1060,Z5360,Z1060,Z1060⟩,⟨Z1767,(R u61 Z6019 61),Z1767,Z1767⟩,⟨(R u126 Z2816 126),(R Z6883 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4394 u29 29),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1215 84),(R Z5569 u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1953,(R u61 Z6275 61),Z1953,Z1953⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7051 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4618 u63 63) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5713 u53 53) u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2073,(R Z6566 u28 28),Z2073,Z2073⟩,⟨Z3465,(R Z7285 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3762,Z7612,(R Z163 u12 12)⟩,⟨(R u84 Z894 84),Z5049,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1658 u128 128),Z5860,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2535 121),Z6801,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4118 u63 63),(R Z7806 u116 116),(R u7 Z335 7)⟩,⟨Z1104,(R (R Z5408 u53 53) u117 117),Z1104,Z1104⟩,⟨(R Z1816 u107 107),Z6070,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2873 u117 117),Z6925,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4453 u53 53) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1271 121),(R Z5597 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1984 7),(R (R u61 Z6343 61) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3317,Z7121,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4659 u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1478,Z5750,Z1478,Z1478⟩,⟨Z2136,(R Z6646 u116 116),Z2136,Z2136⟩,⟨Z3528,Z7337,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7434 u28 28),(R u65 Z21 65)⟩,⟨Z768,(R (R (R Z4717 u53 53) u63 63) u117 117),Z768,Z768⟩,⟨(R u126 Z1546 126),(R Z5787 u63 63),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2285 108),Z6726,(R u108 Z2285 108),(R u108 Z2285 108)⟩⟩,⟨⟨Z268,Z3831,(R Z7671 u116 116),Z268⟩,⟨(R Z942 u20 20),Z5274,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1723,(R u61 Z5927 61),Z1723,Z1723⟩,⟨Z2613,(R Z6839 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z387,(R (R Z4297 u53 53) u117 117),Z387,Z387⟩,⟨(R u7 Z1137 7),(R (R (R Z5484 u45 45) u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1851,(R u61 Z6143 61),Z1851,Z1851⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6980 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z599,Z4530,Z599,Z599⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z5649 u53 53) u63 63) u117 117),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2030,(R Z6454 u28 28),Z2030,Z2030⟩,⟨Z3375,Z7176,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z7474,(R u1 Z38 1)⟩,⟨(R u76 Z797 76),Z4964,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1591,(R Z5825 u45 45),Z1591,Z1591⟩,⟨Z2408,Z6749,Z2408,Z2408⟩⟩,⟨⟨Z298,Z3927,(R Z7735 u28 28),Z298⟩,⟨(R u84 Z1013 84),(R Z5311 u63 63),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1754,(R u61 Z5983 61),Z1754,Z1754⟩,⟨Z2671,Z6860,Z2671,Z2671⟩⟩,⟨⟨Z450,(R (R Z4354 u53 53) u117 117),Z450,Z450⟩,⟨Z1182,(R (R Z5531 u29 29) u63 63),Z1182,Z1182⟩,⟨(R Z1922 u117 117),Z6206,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7017,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z647,Z4578,Z647,Z647⟩,⟨Z1389,Z5696,Z1389,Z1389⟩,⟨Z2057,(R Z6526 u116 116),Z2057,Z2057⟩,⟨Z3427,(R Z7250 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,Z7571,(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R (R Z5028 u63 63) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5846 u63 63),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2454,Z6784,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z322 71),Z4082,(R (R Z7768 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R Z1074 u117 117),(R (R Z5378 u53 53) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1779,Z6030,Z1779,Z1779⟩,⟨Z2831,Z6902,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4407 u29 29) u53 53) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1221 84),(R Z5575 u29 29),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1960,(R u61 Z6299 61),Z1960,Z1960⟩,⟨(R u126 Z3206 126),Z7063,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z683,(R (R (R Z4633 u45 45) u53 53) u117 117),Z683,Z683⟩,⟨(R u76 Z1432 76),(R (R (R Z5728 u45 45) u53 53) u117 117),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2077,Z6590,Z2077,Z2077⟩,⟨Z3472,Z7299,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3778,Z7617,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z902 84),(R (R (R Z5053 u53 53) u63 63) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1672 1),(R (R Z5864 u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6810,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4226,(R Z7817 u116 116),(R u7 Z339 7)⟩,⟨Z1108,(R (R Z5412 u53 53) u117 117),Z1108,Z1108⟩,⟨Z1821,Z6082,Z1821,Z1821⟩,⟨(R Z2877 u117 117),Z6938,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4466 u63 63),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u121 Z1279 121),Z5615,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1992 7),(R u61 (R Z6363 u28 28) 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3325,(R Z7132 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z719 7),Z4666,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R (R Z5767 u45 45) u63 63),Z1485,Z1485⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z6666 u116 116),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3534,(R Z7355 u28 28),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,Z7378,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4682,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1498 u125 125),Z5776,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2187 u110 110),Z6713,(R Z2187 u110 110),(R Z2187 u110 110)⟩⟩,⟨⟨Z194,Z3793,Z7631,Z194⟩,⟨Z907,Z5205,Z907,Z907⟩,⟨(R u65 Z1695 65),(R (R Z5869 u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z6817,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z4254,(R Z7832 u116 116),(R u7 Z344 7)⟩,⟨Z1116,(R Z5417 u63 63),Z1116,Z1116⟩,⟨Z1830,(R (R u61 Z6095 61) u116 116),Z1830,Z1830⟩,⟨Z2897,Z6945,Z2897,Z2897⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4482 u45 45),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5634 u53 53) u117 117),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2007 71),(R Z6394 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3335,Z7145,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3627,(R Z7446 u28 28),(R u65 Z26 65)⟩,⟨(R Z781 u12 12),(R Z4730 u63 63),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1574 u29 29),(R Z5799 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2332,Z6732,Z2332,Z2332⟩⟩,⟨⟨Z287,Z3861,(R Z7692 u28 28),Z287⟩,⟨(R u84 Z952 84),Z5295,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1732,(R u61 Z5955 61),Z1732,Z1732⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z6845 u28 28),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R (R Z5499 u53 53) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1867 u116 116),(R Z6162 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2953 121),(R Z6993 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z626,Z4546,Z626,Z626⟩,⟨Z1372,(R (R Z5668 u53 53) u117 117),Z1372,Z1372⟩,⟨Z2042,Z6474,Z2042,Z2042⟩,⟨Z3386,Z7197,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,Z7494,(R u1 Z43 1)⟩,⟨(R u76 Z802 76),Z4989,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1598,(R (R (R Z5833 u45 45) u53 53) u117 117),Z1598,Z1598⟩,⟨Z2430,Z6759,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z308 7),Z3947,(R Z7748 u28 28),(R u7 Z308 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5348 u53 53) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1759,Z5998,Z1759,Z1759⟩,⟨Z2680,(R Z6867 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R Z461 u12 12),(R Z4370 u29 29),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1203 u20 20),(R (R (R Z5558 u29 29) u63 63) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1931,(R u61 Z6231 61),Z1931,Z1931⟩,⟨(R u121 Z3057 121),Z7030,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z653,(R (R Z4590 u45 45) u107 107),Z653,Z653⟩,⟨Z1421,(R Z5701 u63 63),Z1421,Z1421⟩,⟨Z2064,(R u61 (R Z6543 u28 28) 61),Z2064,Z2064⟩,⟨Z3445,(R Z7256 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R Z7594 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z5042,Z864,Z864⟩,⟨Z1640,(R (R Z5853 u53 53) u117 117),Z1640,Z1640⟩,⟨(R (R Z2479 u44 44) u64 64),Z6790,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4102,(R Z7780 u116 116),(R u71 Z328 71)⟩,⟨Z1082,(R (R Z5399 u53 53) u117 117),Z1082,Z1082⟩,⟨Z1792,Z6046,Z1792,Z1792⟩,⟨Z2857,Z6910,Z2857,Z2857⟩⟩,⟨⟨Z491,(R (R Z4419 u29 29) u63 63),Z491,Z491⟩,⟨(R u84 Z1226 84),(R (R (R Z5582 u29 29) u53 53) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1971 u110 110),Z6318,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3256,Z7077,Z3256,Z3256⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4646 u45 45) u63 63),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5739 u53 53) u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2082,Z6610,Z2082,Z2082⟩,⟨Z3501,Z7313,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,Z7406,(R u1 Z14 1)⟩,⟨(R u71 Z745 71),Z4702,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1535 126),Z5780,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2213 u41 41) u44 44) u59 59),Z6717,(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R (R Z2213 u41 41) u44 44) u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R Z7644 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z915,(R (R Z5243 u53 53) u117 117),Z915,Z915⟩,⟨(R u65 Z1703 65),(R u61 Z5875 61),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z6824,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z364 71),Z4270,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1125,(R (R Z5450 u53 53) u117 117),Z1125,Z1125⟩,⟨(R Z1839 u44 44),(R u61 Z6115 61),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6963,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z4499 u53 53) u117 117),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1336,Z5641,Z1336,Z1336⟩,⟨(R u71 Z2016 71),Z6418,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3352,Z7153,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R (R Z7451 u28 28) u116 116),(R u65 Z30 65)⟩,⟨Z787,Z4934,Z787,Z787⟩,⟨Z1583,(R (R (R Z5811 u53 53) u107 107) u117 117),Z1583,Z1583⟩,⟨(R (R Z2342 u110 110) u125 125),Z6740,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z291,Z3866,Z7705,Z291⟩,⟨(R u84 Z998 84),Z5301,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1743,(R u61 Z5963 61),Z1743,Z1743⟩,⟨(R Z2661 u116 116),Z6849,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4314 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z5506,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 Z6183 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u121 Z2961 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,(R Z4560 u45 45),Z632,Z632⟩,⟨Z1378,(R (R (R Z5683 u45 45) u53 53) u117 117),Z1378,Z1378⟩,⟨Z2048,(R u61 (R Z6495 u28 28) 61),Z2048,Z2048⟩,⟨Z3413,Z7208,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R Z7520 u116 116),(R u65 Z64 65)⟩,⟨Z811,Z5000,Z811,Z811⟩,⟨Z1603,Z5838,Z1603,Z1603⟩,⟨Z2441,(R Z6769 u28 28),Z2441,Z2441⟩⟩,⟨⟨(R u7 Z315 7),Z3967,(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1048 u29 29) u53 53),(R Z5354 u107 107),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1763,(R u61 Z6007 61),Z1763,Z1763⟩,⟨(R u126 Z2812 126),Z6875,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4386 u29 29) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1210,(R (R (R Z5565 u29 29) u45 45) u63 63),Z1210,Z1210⟩,⟨(R (R Z1949 u46 46) u54 54),Z6262,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R Z7043 u28 28),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4610 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),Z5705,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2070,(R u61 (R Z6559 u28 28) 61),Z2070,Z2070⟩,⟨Z3455,Z7273,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,Z7607,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z887 u20 20),(R Z5046 u63 63),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1655 u128 128),(R (R Z5857 u53 53) u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2489,Z6795,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z332 71),Z4110,Z7800,(R u71 Z332 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5405,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1813 u107 107),Z6058,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2868,Z6920,Z2868,Z2868⟩⟩,⟨⟨(R Z515 u12 12),Z4431,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1265 121),Z5593,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1976 u110 110),(R u61 Z6331 61),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7100,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z704 u110 110),Z4651,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1474,(R (R Z5747 u53 53) u117 117),Z1474,Z1474⟩,⟨(R u121 Z2126 121),(R u61 Z6631 61),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3517,(R Z7333 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7421 u116 116),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R (R Z4714 u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1542 126),(R (R Z5784 u53 53) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2282 108),(R Z6721 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z935,(R (R Z5264 u53 53) u117 117),Z935,Z935⟩,⟨Z1717,(R u61 Z5911 61),Z1717,Z1717⟩,⟨(R Z2610 u116 116),Z6833,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4283 u45 45),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,Z5471,Z1129,Z1129⟩,⟨Z1845,Z6134,Z1845,Z1845⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6972 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4514,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1340,(R Z5646 u63 63),Z1340,Z1340⟩,⟨(R u71 Z2022 71),(R Z6442 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3359,(R Z7165 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,Z7469,(R u65 Z34 65)⟩,⟨Z794,(R Z4951 u63 63),Z794,Z794⟩,⟨Z1588,(R (R (R Z5819 u45 45) u53 53) u117 117),Z1588,Z1588⟩,⟨(R Z2347 u125 125),Z6745,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z295,Z3899,(R Z7716 u116 116),Z295⟩,⟨(R u84 Z1007 84),(R (R Z5308 u53 53) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1750,Z5974,Z1750,Z1750⟩,⟨Z2667,Z6856,Z2667,Z2667⟩⟩,⟨⟨Z436,(R Z4334 u107 107),Z436,Z436⟩,⟨(R u71 Z1172 71),(R Z5527 u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1908,(R u61 (R Z6195 u28 28) 61),Z1908,Z1908⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7009,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z641,(R (R Z4574 u53 53) u117 117),Z641,Z641⟩,⟨Z1385,Z5693,Z1385,Z1385⟩,⟨Z2053,Z6514,Z2053,Z2053⟩,⟨Z3422,Z7241,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,Z7549,(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R (R Z5017 u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,(R Z5842 u63 63),Z1614,Z1614⟩,⟨(R Z2450 u107 107),Z6781,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u71 Z319 71),Z4070,(R Z7762 u28 28),(R u71 Z319 71)⟩,⟨Z1070,Z5361,Z1070,Z1070⟩,⟨Z1768,(R Z6022 u116 116),Z1768,Z1768⟩,⟨(R u126 Z2818 126),(R Z6891 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4398 u29 29),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1217,(R Z5572 u29 29),Z1217,Z1217⟩,⟨Z1954,Z6282,Z1954,Z1954⟩,⟨(R u108 Z3107 108),(R Z7058 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z679,(R Z4622 u45 45),Z679,Z679⟩,⟨(R u84 Z1429 84),Z5715,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2074,(R u61 (R Z6567 u28 28) 61),Z2074,Z2074⟩,⟨Z3469,(R Z7290 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,Z7613,(R Z164 u20 20)⟩,⟨Z897,(R Z5050 u63 63),Z897,Z897⟩,⟨Z1659,(R Z5861 u63 63),Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z6804 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4120 u63 63),(R Z7810 u116 116),(R u7 Z336 7)⟩,⟨Z1105,Z5409,Z1105,Z1105⟩,⟨(R Z1817 u107 107),Z6074,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2874 u117 117),Z6927,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4454 u53 53) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1274 121),(R (R Z5604 u53 53) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1986 7),Z6354,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3318,(R Z7126 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4660 u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1479,(R Z5751 u63 63),Z1479,Z1479⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z6650,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3530,Z7338,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7436,(R u65 Z22 65)⟩,⟨Z774,(R (R (R Z4718 u53 53) u63 63) u117 117),Z774,Z774⟩,⟨Z1547,(R Z5788 u63 63),Z1547,Z1547⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6728,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩⟩,⟨⟨Z269,Z3854,Z7672,Z269⟩,⟨(R u84 Z945 84),Z5275,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1724,(R u61 Z5935 61),Z1724,Z1724⟩,⟨Z2619,(R Z6840 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4298 u53 53) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R (R Z5490 u53 53) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z1855 108),Z6150,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6982 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),Z4534,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5658,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2033,(R u61 (R Z6455 u28 28) 61),Z2033,Z2033⟩,⟨Z3378,(R Z7178 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7478,(R u1 Z39 1)⟩,⟨Z798,(R (R (R Z4975 u29 29) u53 53) u117 117),Z798,Z798⟩,⟨Z1592,(R (R Z5827 u45 45) u63 63),Z1592,Z1592⟩,⟨(R (R Z2424 u45 45) u63 63),(R Z6754 u28 28),(R (R Z2424 u45 45) u63 63),(R (R Z2424 u45 45) u63 63)⟩⟩,⟨⟨(R u7 Z302 7),Z3931,(R (R Z7739 u28 28) u116 116),(R u7 Z302 7)⟩,⟨(R u84 Z1017 84),Z5315,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1755,Z5986,Z1755,Z1755⟩,⟨Z2672,(R Z6861 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z457,(R (R Z4355 u53 53) u117 117),Z457,Z457⟩,⟨Z1184,(R (R (R Z5538 u29 29) u53 53) u117 117),Z1184,Z1184⟩,⟨(R Z1923 u117 117),Z6214,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3045 121),Z7019,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z649,Z4582,Z649,Z649⟩,⟨Z1390,(R Z5697 u63 63),Z1390,Z1390⟩,⟨Z2058,(R Z6534 u28 28),Z2058,Z2058⟩,⟨Z3428,(R Z7251 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7588 u28 28),Z88⟩,⟨(R u65 Z849 65),(R (R (R Z5032 u45 45) u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5847 u53 53) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6785,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z324 71),(R Z4086 u107 107),Z7769,(R u71 Z324 71)⟩,⟨(R Z1075 u117 117),(R Z5381 u63 63),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1782,(R u61 Z6031 61),Z1782,Z1782⟩,⟨Z2832,Z6903,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z4408 u29 29) u53 53) u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1222,(R (R Z5576 u29 29) u63 63),Z1222,Z1222⟩,⟨Z1962,Z6306,Z1962,Z1962⟩,⟨(R u126 Z3208 126),(R Z7066 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z684,(R (R (R Z4635 u45 45) u53 53) u117 117),Z684,Z684⟩,⟨Z1433,Z5733,Z1433,Z1433⟩,⟨Z2078,(R Z6594 u116 116),Z2078,Z2078⟩,⟨Z3475,Z7300,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3780,Z7618,(R u84 Z183 84)⟩,⟨(R u84 Z903 84),Z5054,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1680 u41 41) u49 49),(R (R (R Z5865 u53 53) u63 63) u117 117),(R (R Z1680 u41 41) u49 49),(R (R Z1680 u41 41) u49 49)⟩,⟨(R Z2556 u117 117),Z6811,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4227,(R Z7821 u116 116),(R u7 Z340 7)⟩,⟨Z1109,(R (R Z5413 u53 53) u117 117),Z1109,Z1109⟩,⟨Z1822,(R u61 Z6083 61),Z1822,Z1822⟩,⟨Z2878,Z6939,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z577 76),(R Z4467 u63 63),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1280 121),(R Z5616 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1993 7),Z6370,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,(R Z7134 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),(R Z4670 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,(R (R Z5770 u53 53) u117 117),Z1487,Z1487⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6682 u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3545,(R Z7356 u28 28),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,Z7380,(R u1 Z7 1)⟩,⟨(R u71 Z739 71),Z4686,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z5777,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2207,Z6714,Z2207,Z2207⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3799,(R Z7633 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z908,Z5206,Z908,Z908⟩,⟨(R u65 Z1698 65),(R (R (R Z5870 u53 53) u63 63) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6818,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4258 u29 29),(R Z7835 u116 116),(R u71 Z361 71)⟩,⟨Z1119,(R (R (R Z5427 u29 29) u53 53) u117 117),Z1119,Z1119⟩,⟨Z1831,Z6098,Z1831,Z1831⟩,⟨(R (R Z2899 u54 54) u64 64),Z6954,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4490,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5638,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u71 Z2010 71),Z6406,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3337,Z7149,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7447 u28 28),(R u65 Z27 65)⟩,⟨(R Z783 u12 12),(R Z4731 u63 63),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1580,(R (R Z5801 u63 63) u107 107),Z1580,Z1580⟩,⟨Z2334,Z6733,Z2334,Z2334⟩⟩,⟨⟨Z288,Z3862,(R Z7694 u28 28),Z288⟩,⟨Z958,Z5296,Z958,Z958⟩,⟨Z1739,Z5958,Z1739,Z1739⟩,⟨(R (R Z2635 u49 49) u59 59),(R (R Z6846 u28 28) u116 116),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨(R u65 Z421 65),Z4307,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R (R Z5503 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1871,Z6166,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6994 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,(R Z4554 u107 107),Z628,Z628⟩,⟨Z1373,Z5670,Z1373,Z1373⟩,⟨Z2044,(R u61 Z6475 61),Z2044,Z2044⟩,⟨Z3388,(R Z7200 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R Z7502 u28 28),(R u1 Z44 1)⟩,⟨(R u76 Z803 76),(R Z4993 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1600,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),Z1600,Z1600⟩,⟨Z2431,(R Z6762 u116 116),Z2431,Z2431⟩⟩,⟨⟨(R u7 Z309 7),Z3955,(R Z7749 u28 28),(R u7 Z309 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5349,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1760,Z6002,Z1760,Z1760⟩,⟨Z2683,Z6868,Z2683,Z2683⟩⟩,⟨⟨(R Z462 u12 12),(R Z4371 u29 29),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1205 u20 20),(R (R Z5560 u29 29) u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1937,(R u61 Z6247 61),Z1937,Z1937⟩,⟨(R u121 Z3059 121),(R Z7034 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,(R Z4594 u107 107),Z654,Z654⟩,⟨(R u84 Z1422 84),(R (R Z5702 u53 53) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2067,(R Z6550 u28 28),Z2067,Z2067⟩,⟨Z3446,Z7262,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R (R Z7595 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,(R (R Z5043 u53 53) u117 117),Z869,Z869⟩,⟨Z1643,Z5854,Z1643,Z1643⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6791 u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4106 u53 53) u117 117),(R Z7789 u116 116),(R u71 Z329 71)⟩,⟨Z1088,Z5400,Z1088,Z1088⟩,⟨Z1794,(R u61 Z6047 61),Z1794,Z1794⟩,⟨Z2858,(R Z6915 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z493,(R (R Z4420 u29 29) u63 63),Z493,Z493⟩,⟨(R u84 Z1227 84),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1972 u110 110),Z6322,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3257,(R Z7080 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4647 u45 45) u63 63),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 Z1438 84),Z5741,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2115 121),Z6618,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3503,Z7320,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R Z7409 u116 116),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R Z4706 u63 63),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1536 126),Z5781,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 Z2279 108),Z6718,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,(R Z7645 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,Z5245,Z917,Z917⟩,⟨(R u65 Z1704 65),(R u61 Z5883 61),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z6827 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z366 71),Z4274,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1126,(R (R Z5460 u53 53) u117 117),Z1126,Z1126⟩,⟨(R Z1840 u44 44),Z6118,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2907,Z6964,Z2907,Z2907⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4502,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1337,(R Z5642 u63 63),Z1337,Z1337⟩,⟨(R u71 Z2018 71),Z6422,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3353,Z7155,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7452 u28 28),(R u65 Z31 65)⟩,⟨Z788,Z4935,Z788,Z788⟩,⟨Z1584,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1584,Z1584⟩,⟨(R (R Z2344 u110 110) u125 125),Z6741,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z292,Z3868,(R Z7710 u116 116),Z292⟩,⟨(R u84 Z999 84),(R (R Z5303 u53 53) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1744,(R u61 Z5967 61),Z1744,Z1744⟩,⟨(R Z2662 u116 116),Z6851,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4321,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5517 u29 29) u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1898,Z6186,Z1898,Z1898⟩,⟨(R u121 Z2962 121),Z7002,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,Z4564,Z635,Z635⟩,⟨Z1379,(R (R Z5686 u45 45) u63 63),Z1379,Z1379⟩,⟨Z2049,Z6502,Z2049,Z2049⟩,⟨Z3415,Z7220,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R Z7526 u28 28),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),(R Z5001 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1604,(R (R Z5839 u53 53) u117 117),Z1604,Z1604⟩,⟨Z2443,Z6773,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z316 7),Z4058,(R (R Z7757 u28 28) u116 116),(R u7 Z316 7)⟩,⟨Z1051,Z5358,Z1051,Z1051⟩,⟨Z1764,Z6010,Z1764,Z1764⟩,⟨(R u126 Z2813 126),(R Z6876 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z473,(R (R Z4391 u29 29) u45 45),Z473,Z473⟩,⟨Z1212,(R Z5567 u29 29),Z1212,Z1212⟩,⟨(R (R Z1950 u46 46) u54 54),Z6266,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z7045,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4614 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u76 Z1426 76),(R Z5706 u63 63),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2071,(R (R Z6562 u28 28) u116 116),Z2071,Z2071⟩,⟨Z3456,Z7275,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7609,Z141⟩,⟨(R u84 Z891 84),(R (R Z5047 u53 53) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1656 u128 128),(R (R Z5858 u53 53) u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u108 Z2498 108),Z6798,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z333 71),Z4114,(R Z7801 u116 116),(R u71 Z333 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5406,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1814,(R u61 (R Z6063 u28 28) 61),Z1814,Z1814⟩,⟨Z2869,(R Z6922 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R Z518 u12 12),(R Z4434 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1268 121),(R (R Z5594 u53 53) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1977,Z6338,Z1977,Z1977⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7105 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4654,Z705,Z705⟩,⟨Z1475,(R (R Z5748 u53 53) u117 117),Z1475,Z1475⟩,⟨(R u121 Z2128 121),Z6634,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3519,Z7334,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7424 u28 28),(R u65 Z19 65)⟩,⟨Z754,(R (R Z4715 u53 53) u117 117),Z754,Z754⟩,⟨(R u126 Z1544 126),(R (R (R Z5785 u53 53) u63 63) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6723,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩⟩,⟨⟨Z247,Z3829,Z7667,Z247⟩,⟨(R Z938 u20 20),Z5266,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1718,(R u61 (R Z5915 u28 28) 61),Z1718,Z1718⟩,⟨Z2611,Z6834,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z370 71),Z4290,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R Z5472 u63 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z1846 108),Z6138,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6975,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4518 u107 107),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1341,(R (R Z5647 u53 53) u117 117),Z1341,Z1341⟩,⟨(R u71 Z2023 71),Z6446,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3372,(R Z7170 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,Z7471,(R u1 Z36 1)⟩,⟨(R u76 Z795 76),Z4954,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1589,(R Z5823 u45 45),Z1589,Z1589⟩,⟨Z2401,(R Z6746 u116 116),Z2401,Z2401⟩⟩,⟨⟨Z296,Z3911,(R Z7725 u116 116),Z296⟩,⟨(R u84 Z1008 84),(R (R (R Z5309 u53 53) u63 63) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1751,Z5978,Z1751,Z1751⟩,⟨Z2668,Z6857,Z2668,Z2668⟩⟩,⟨⟨Z440,(R Z4338 u45 45),Z440,Z440⟩,⟨(R u71 Z1174 71),(R (R (R Z5528 u29 29) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1920 u117 117),Z6198,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7014 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z644,(R (R Z4575 u53 53) u117 117),Z644,Z644⟩,⟨Z1386,(R (R Z5694 u53 53) u117 117),Z1386,Z1386⟩,⟨Z2054,(R u61 Z6515 61),Z2054,Z2054⟩,⟨Z3424,(R Z7246 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R Z7550 u116 116),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5843 u53 53) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),Z6782,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u71 Z320 71),Z4074,(R (R Z7766 u28 28) u116 116),(R u71 Z320 71)⟩,⟨(R Z1072 u117 117),(R Z5362 u63 63),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1770,(R (R u61 Z6023 61) u116 116),Z1770,Z1770⟩,⟨(R Z2821 u117 117),Z6894,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4402 u29 29),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1219 84),(R (R (R Z5573 u29 29) u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1956,(R Z6286 u116 116),Z1956,Z1956⟩,⟨(R (R Z3119 u116 116) u128 128),Z7060,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z680,(R Z4626 u45 45),Z680,Z680⟩,⟨(R u76 Z1430 76),(R (R (R Z5721 u53 53) u107 107) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2075,Z6570,Z2075,Z2075⟩,⟨Z3470,Z7295,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3764,Z7615,(R (R Z165 u12 12) u20 20)⟩,⟨Z899,(R (R Z5051 u53 53) u117 117),Z899,Z899⟩,⟨(R u1 Z1663 1),(R Z5862 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6807,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4191,(R Z7815 u116 116),(R u7 Z337 7)⟩,⟨Z1106,Z5410,Z1106,Z1106⟩,⟨Z1818,(R u61 Z6075 61),Z1818,Z1818⟩,⟨(R Z2875 u117 117),Z6935,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4455 u53 53) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1276 121),(R (R Z5613 u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1987 7),Z6358,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3319,(R Z7129 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4662,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1481,(R (R (R Z5757 u53 53) u107 107) u117 117),Z1481,Z1481⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z6654,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3531,Z7340,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7437,(R u65 Z23 65)⟩,⟨Z778,(R (R (R Z4719 u53 53) u63 63) u117 117),Z778,Z778⟩,⟨Z1553,(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),Z1553,Z1553⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6729 u116 116),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩⟩,⟨⟨Z270,Z3858,(R Z7680 u116 116),Z270⟩,⟨(R u84 Z947 84),(R Z5283 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1726,(R u61 Z5943 61),Z1726,Z1726⟩,⟨Z2620,(R Z6841 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4299 u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R Z5495 u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1857,(R u61 Z6151 61),Z1857,Z1857⟩,⟨(R u121 Z2949 121),Z6983,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4539 u53 53) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5659 u53 53) u117 117),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2035,Z6462,Z2035,Z2035⟩,⟨Z3382,Z7181,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R Z7481 u116 116),(R u1 Z40 1)⟩,⟨Z799,(R Z4977 u29 29),Z799,Z799⟩,⟨Z1594,(R (R (R Z5828 u45 45) u53 53) u117 117),Z1594,Z1594⟩,⟨(R (R Z2425 u45 45) u63 63),Z6756,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z3935,(R Z7741 u28 28),(R u7 Z304 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5323 u53 53) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1756,(R Z5990 u28 28),Z1756,Z1756⟩,⟨Z2674,Z6862,Z2674,Z2674⟩⟩,⟨⟨Z458,(R (R Z4356 u53 53) u117 117),Z458,Z458⟩,⟨Z1191,(R Z5539 u29 29),Z1191,Z1191⟩,⟨Z1924,Z6222,Z1924,Z1924⟩,⟨(R u121 Z3046 121),(R Z7020 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z650,Z4583,Z650,Z650⟩,⟨Z1391,(R (R Z5698 u53 53) u117 117),Z1391,Z1391⟩,⟨Z2059,(R Z6538 u28 28),Z2059,Z2059⟩,⟨Z3430,(R Z7252 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,(R Z7590 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5035 u45 45) u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1633,(R (R Z5848 u53 53) u117 117),Z1633,Z1633⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6786,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4091 u45 45),(R Z7774 u116 116),(R u71 Z325 71)⟩,⟨Z1076,(R (R (R Z5386 u53 53) u107 107) u117 117),Z1076,Z1076⟩,⟨Z1787,Z6034,Z1787,Z1787⟩,⟨(R Z2848 u53 53),Z6905,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z484,(R Z4414 u29 29),Z484,Z484⟩,⟨Z1223,(R (R (R Z5577 u29 29) u53 53) u117 117),Z1223,Z1223⟩,⟨Z1963,(R Z6310 u28 28),Z1963,Z1963⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7072 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z686,(R (R (R Z4636 u45 45) u53 53) u117 117),Z686,Z686⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5734 u53 53) u117 117),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2079,Z6602,Z2079,Z2079⟩,⟨Z3495,Z7301,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3782,(R Z7621 u116 116),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z904 84),(R Z5055 u63 63),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),Z5866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6812,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4237 u53 53) u117 117),(R Z7825 u116 116),(R u7 Z341 7)⟩,⟨Z1110,(R (R (R Z5414 u53 53) u63 63) u117 117),Z1110,Z1110⟩,⟨Z1824,Z6090,Z1824,Z1824⟩,⟨Z2884,Z6941,Z2884,Z2884⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4470,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1282,(R (R (R Z5621 u53 53) u107 107) u117 117),Z1282,Z1282⟩,⟨(R u7 Z1995 7),Z6374,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3327,(R (R Z7135 u28 28) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z723 7),Z4674,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1495 u125 125),Z5771,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2164 108),Z6686,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3546,(R Z7359 u28 28),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R Z7381 u116 116),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R (R Z4695 u53 53) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1530 126),(R Z5778 u63 63),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),Z6715,(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3800,Z7636,(R u7 (R u1 Z205 1) 7)⟩,⟨Z909,(R (R Z5218 u53 53) u117 117),Z909,Z909⟩,⟨(R u65 Z1700 65),(R (R (R Z5871 u53 53) u63 63) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6819 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z4262,(R Z7846 u116 116),(R u71 Z362 71)⟩,⟨Z1123,(R (R Z5439 u53 53) u117 117),Z1123,Z1123⟩,⟨Z1834,Z6102,Z1834,Z1834⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6957 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4494,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5639 u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2012 71),(R u61 (R Z6411 u28 28) 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3339,(R Z7150 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7448 u28 28),(R u65 Z28 65)⟩,⟨(R Z784 u12 12),Z4932,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1581,(R (R Z5806 u63 63) u107 107),Z1581,Z1581⟩,⟨Z2336,Z6735,Z2336,Z2336⟩⟩,⟨⟨Z289,Z3863,(R (R Z7695 u28 28) u116 116),Z289⟩,⟨Z969,Z5298,Z969,Z969⟩,⟨Z1740,(R u61 Z5959 61),Z1740,Z1740⟩,⟨Z2658,(R Z6847 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),(R Z4310 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R (R Z5504 u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1893 u45 45),Z6174,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2956 121),(R Z6996 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,(R Z4558 u45 45),Z629,Z629⟩,⟨Z1374,(R Z5671 u63 63),Z1374,Z1374⟩,⟨Z2045,(R Z6486 u116 116),Z2045,Z2045⟩,⟨Z3390,Z7203,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,Z7504,(R u1 Z45 1)⟩,⟨Z804,(R (R Z4998 u53 53) u117 117),Z804,Z804⟩,⟨Z1601,(R (R Z5836 u45 45) u63 63),Z1601,Z1601⟩,⟨Z2435,Z6764,Z2435,Z2435⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3959 u53 53) u117 117),(R Z7751 u28 28),(R u7 Z310 7)⟩,⟨Z1023,Z5350,Z1023,Z1023⟩,⟨Z1761,(R u61 Z6003 61),Z1761,Z1761⟩,⟨(R Z2691 u20 20),Z6869,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4374 u29 29),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1207 u20 20),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6254 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3069 u107 107),(R Z7036 u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z657,(R Z4602 u107 107),Z657,Z657⟩,⟨(R u76 Z1423 76),(R (R Z5703 u53 53) u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2068,(R u61 (R Z6551 u28 28) 61),Z2068,Z2068⟩,⟨Z3452,Z7265,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R Z7596 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,Z5044,Z873,Z873⟩,⟨Z1646,Z5855,Z1646,Z1646⟩,⟨(R u108 Z2485 108),Z6792,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4107 u53 53) u117 117),Z7797,(R u71 Z330 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5403,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1797,Z6050,Z1797,Z1797⟩,⟨Z2859,Z6916,Z2859,Z2859⟩⟩,⟨⟨Z512,Z4422,Z512,Z512⟩,⟨Z1228,(R Z5584 u29 29),Z1228,Z1228⟩,⟨(R Z1974 u110 110),(R u61 Z6323 61),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7083,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4648 u45 45) u63 63),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u76 Z1439 76),(R (R Z5743 u53 53) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2117 121),(R Z6622 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3505,Z7325,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R Z7413 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R (R Z4710 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1539 126),(R Z5782 u63 63),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2280 108),Z6719,(R u108 Z2280 108),(R u108 Z2280 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3825,(R Z7647 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z928,(R (R Z5254 u53 53) u117 117),Z928,Z928⟩,⟨Z1706,(R u61 Z5895 61),Z1706,Z1706⟩,⟨(R Z2607 u116 116),(R Z6829 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4278 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1127,(R Z5463 u63 63),Z1127,Z1127⟩,⟨(R Z1843 u44 44),Z6126,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2914,Z6966,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z589 76),Z4506,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1338,(R (R Z5643 u53 53) u117 117),Z1338,Z1338⟩,⟨(R u71 Z2019 71),Z6430,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3355,(R Z7156 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R Z7459 u116 116),(R u65 Z32 65)⟩,⟨(R u76 Z790 76),Z4947,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1585,(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),Z1585,Z1585⟩,⟨(R (R Z2345 u110 110) u125 125),Z6742,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z293,Z3875,Z7713,Z293⟩,⟨(R u84 Z1001 84),Z5305,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1746,Z5970,Z1746,Z1746⟩,⟨(R Z2663 u116 116),Z6853,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4322,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R Z5519 u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1899,Z6190,Z1899,Z1899⟩,⟨(R u121 Z2963 121),Z7004,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z637,Z4566,Z637,Z637⟩,⟨Z1381,(R (R Z5689 u53 53) u117 117),Z1381,Z1381⟩,⟨Z2050,Z6506,Z2050,Z2050⟩,⟨Z3417,Z7227,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R (R Z7529 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),(R (R Z5008 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1605,Z5840,Z1605,Z1605⟩,⟨(R Z2448 u107 107),Z6774,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u7 Z317 7),Z4062,(R Z7758 u28 28),(R u7 Z317 7)⟩,⟨Z1054,(R (R Z5359 u53 53) u117 117),Z1054,Z1054⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨(R u126 Z2815 126),(R Z6881 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z476,(R (R Z4392 u29 29) u45 45),Z476,Z476⟩,⟨(R u84 Z1213 84),(R (R (R Z5568 u29 29) u53 53) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1951,(R u61 Z6267 61),Z1951,Z1951⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z7046,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4615 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1427,Z5712,Z1427,Z1427⟩,⟨Z2072,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z2072,Z2072⟩,⟨Z3458,(R Z7276 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3761,(R Z7610 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z892 84),Z5048,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1657 u128 128),(R (R (R Z5859 u53 53) u63 63) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6800,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z334,Z4115,Z7802,Z334⟩,⟨Z1103,(R Z5407 u63 63),Z1103,Z1103⟩,⟨(R Z1815 u107 107),Z6066,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2872 u117 117),Z6924,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4438 u45 45),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1270 121),Z5595,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1981 7),(R Z6342 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3263 u125 125),Z7107,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4658 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1476,(R (R (R Z5749 u53 53) u63 63) u117 117),Z1476,Z1476⟩,⟨(R Z2131 u107 107),Z6642,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3521,Z7336,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7432 u116 116),(R u65 Z20 65)⟩,⟨Z758,(R (R Z4716 u53 53) u117 117),Z758,Z758⟩,⟨(R u126 Z1545 126),Z5786,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6725,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩⟩,⟨⟨Z267,Z3830,Z7668,Z267⟩,⟨(R Z940 u20 20),(R (R Z5273 u53 53) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1720,(R u61 Z5919 61),Z1720,Z1720⟩,⟨(R Z2612 u116 116),(R Z6837 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z386,Z4294,Z386,Z386⟩,⟨(R u7 Z1135 7),(R (R Z5480 u63 63) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z1849 108),Z6142,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2928 u128 128),Z6976,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4526,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1358,(R (R Z5648 u53 53) u117 117),Z1358,Z1358⟩,⟨Z2024,Z6450,Z2024,Z2024⟩,⟨Z3373,(R Z7172 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R Z7472 u116 116),(R u1 Z37 1)⟩,⟨(R u76 Z796 76),(R (R Z4962 u53 53) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1590,(R (R (R Z5824 u45 45) u53 53) u117 117),Z1590,Z1590⟩,⟨Z2406,Z6747,Z2406,Z2406⟩⟩,⟨⟨Z297,(R Z3919 u29 29),(R Z7734 u28 28),Z297⟩,⟨(R u84 Z1010 84),Z5310,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1752,Z5982,Z1752,Z1752⟩,⟨Z2669,Z6858,Z2669,Z2669⟩⟩,⟨⟨Z446,(R (R Z4353 u53 53) u117 117),Z446,Z446⟩,⟨(R u71 Z1175 71),(R Z5529 u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1921 u117 117),Z6202,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7015,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z646,(R (R Z4576 u53 53) u117 117),Z646,Z646⟩,⟨Z1388,Z5695,Z1388,Z1388⟩,⟨Z2055,Z6522,Z2055,Z2055⟩,⟨Z3425,(R Z7248 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R Z7559 u116 116),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R Z5027 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5844,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R Z6783 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u71 Z321 71),Z4078,(R Z7767 u28 28),(R u71 Z321 71)⟩,⟨(R Z1073 u117 117),(R (R Z5369 u53 53) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1773,Z6026,Z1773,Z1773⟩,⟨Z2825,(R Z6899 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z4406 u29 29) u53 53) u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1220 84),(R Z5574 u29 29),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1957,Z6298,Z1957,Z1957⟩,⟨(R u126 Z3204 126),Z7061,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z681,(R Z4630 u45 45),Z681,Z681⟩,⟨(R u84 Z1431 84),(R Z5723 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2076,Z6574,Z2076,Z2076⟩,⟨Z3471,(R Z7297 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3776,(R Z7616 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z901 84),(R (R Z5052 u53 53) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1666 1),(R (R Z5863 u53 53) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6808 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4215,Z7816,(R u7 Z338 7)⟩,⟨Z1107,(R Z5411 u63 63),Z1107,Z1107⟩,⟨Z1819,(R u61 Z6079 61),Z1819,Z1819⟩,⟨Z2876,(R Z6936 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z573 76),Z4462,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1277 121),Z5614,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1990 7),(R Z6362 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,(R Z7130 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4663,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,(R (R (R Z5764 u45 45) u53 53) u117 117),Z1484,Z1484⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),(R u61 Z6663 61),(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3533,Z7342,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7442 u116 116),(R u65 Z24 65)⟩,⟨(R Z779 u12 12),(R (R (R Z4720 u53 53) u63 63) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1558,(R Z5796 u107 107),Z1558,Z1558⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6730,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩⟩,⟨⟨Z272,Z3859,(R Z7689 u28 28),Z272⟩,⟨(R u84 Z948 84),(R (R (R Z5288 u45 45) u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1727,(R (R u61 Z5947 61) u116 116),Z1727,Z1727⟩,⟨Z2623,(R Z6842 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4300 u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5497,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z1859 108),Z6158,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2951 121),(R Z6990 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R (R Z4540 u53 53) u117 117),(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨(R (R Z1367 u25 25) u59 59),Z5661,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z2038,Z6466,Z2038,Z2038⟩,⟨Z3384,(R Z7192 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z7482,(R u1 Z41 1)⟩,⟨Z800,(R (R Z4987 u53 53) u117 117),Z800,Z800⟩,⟨Z1595,(R (R Z5831 u45 45) u63 63),Z1595,Z1595⟩,⟨(R Z2426 u63 63),Z6757,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3939 u107 107),(R Z7743 u28 28),(R u7 Z305 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5325,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1757,(R u61 (R Z5991 u28 28) 61),Z1757,Z1757⟩,⟨Z2677,Z6864,Z2677,Z2677⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨Z1196,(R (R (R Z5547 u29 29) u53 53) u117 117),Z1196,Z1196⟩,⟨Z1925,(R Z6226 u116 116),Z1925,Z1925⟩,⟨(R u121 Z3048 121),Z7028,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z651,(R Z4586 u63 63),Z651,Z651⟩,⟨Z1392,Z5699,Z1392,Z1392⟩,⟨Z2061,(R u61 (R Z6539 u28 28) 61),Z2061,Z2061⟩,⟨Z3441,(R Z7254 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R Z7591 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5038 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1634,(R (R (R Z5849 u53 53) u63 63) u117 117),Z1634,Z1634⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6787,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4094,Z7776,(R u71 Z326 71)⟩,⟨Z1077,(R (R (R Z5393 u45 45) u53 53) u117 117),Z1077,Z1077⟩,⟨Z1788,(R u61 Z6039 61),Z1788,Z1788⟩,⟨(R Z2850 u63 63),Z6906,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z485,(R Z4415 u29 29),Z485,Z485⟩,⟨Z1224,(R (R Z5580 u29 29) u63 63),Z1224,Z1224⟩,⟨Z1966,(R u61 (R Z6311 u28 28) 61),Z1966,Z1966⟩,⟨Z3254,Z7074,Z3254,Z3254⟩⟩,⟨⟨Z689,(R Z4642 u45 45),Z689,Z689⟩,⟨(R u84 Z1435 84),Z5735,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2080,(R u61 Z6603 61),Z2080,Z2080⟩,⟨Z3498,Z7302,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3783,(R Z7625 u116 116),(R u84 Z186 84)⟩,⟨(R u84 Z905 84),(R Z5056 u63 63),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),(R Z5867 u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6813,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4239 u53 53) u117 117),(R Z7830 u116 116),(R u7 Z342 7)⟩,⟨Z1112,Z5415,Z1112,Z1112⟩,⟨Z1825,(R u61 Z6091 61),Z1825,Z1825⟩,⟨Z2885,Z6943,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z580 76),Z4474,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1288,(R (R (R Z5628 u45 45) u53 53) u117 117),Z1288,Z1288⟩,⟨(R u7 Z1996 7),Z6382,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,Z7138,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4679 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1496 u125 125),Z5774,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2171,(R Z6702 u116 116),Z2171,Z2171⟩,⟨Z3548,Z7370,Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35630 ok35630)
