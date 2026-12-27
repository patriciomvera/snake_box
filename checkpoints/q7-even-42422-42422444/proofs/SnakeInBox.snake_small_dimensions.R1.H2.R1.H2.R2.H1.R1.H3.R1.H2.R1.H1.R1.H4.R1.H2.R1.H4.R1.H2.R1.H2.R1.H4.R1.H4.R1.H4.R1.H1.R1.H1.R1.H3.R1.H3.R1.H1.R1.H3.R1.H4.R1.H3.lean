import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s10622 : Store4 := (node (node (node (node (node (lf 155653) (lf 14027448523) (lf 828753600296828940) (lf 155653)) (node (lf 1204243) (lf 13208400242012121219142) (lf 1204243) (lf 1204243)) (node (lf 2617548835) (lf 3178761) (lf 2617548835) (lf 2617548835)) (node (lf 4228259873) (lf 3391851) (lf 4228259873) (lf 4228259873))) (node (node (lf 9463472261) (lf 1728707) (lf 7674593220167616217120) (lf 9463472261)) (node (lf 10201768068) (lf 1925227) (lf 10201768068) (lf 10201768068)) (node (lf 1450121) (lf 3227927) (lf 1450121) (lf 1450121)) (node (lf 125357748953282) (lf 3539327) (lf 125357748953282) (lf 125357748953282))) (node (node (lf 900803498022609028) (lf 9076798001593970114710) (lf 101166210547750) (lf 900803498022609028)) (node (lf 48930482233365) (lf 974899) (lf 48930482233365) (lf 48930482233365)) (node (lf 7449468967) (lf 3522869) (lf 7449468967) (lf 7449468967)) (node (lf 1646665) (lf 1884262) (lf 1646665) (lf 1646665))) (node (node (lf 5435957261) (lf 14966988961) (lf 999907981276201030) (lf 5435957261)) (node (lf 2080595991) (lf 16577650871) (lf 2080595991) (lf 2080595991)) (node (lf 105015642841239) (lf 3342673) (lf 105015642841239) (lf 105015642841239)) (node (lf 13490495625) (lf 9150639020528540401750) (lf 13490495625) (lf 13490495625)))) (node (node (node (lf 1204357) (lf 13893198023) (lf 828759098391920660) (lf 1204357)) (node (lf 10403094675) (lf 16040911047) (lf 10403094675) (lf 10403094675)) (node (lf 1351717) (lf 3326217) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 3482023) (lf 4765294659) (lf 4765294659))) (node (node (lf 10000375941) (lf 729109) (lf 882806693040783396) (lf 10000375941)) (node (lf 10256777044239291973655) (lf 1957999) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 128654538793122) (lf 3244321) (lf 128654538793122) (lf 128654538793122)) (node (lf 125357748953220) (lf 109961363914776) (lf 125357748953220) (lf 125357748953220))) (node (node (lf 1179789) (lf 8120901705) (lf 882798991359115306) (lf 1179789)) (node (lf 84122774184073) (lf 2023603) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452267) (lf 3547567) (lf 16040452267) (lf 16040452267)) (node (lf 48933703852103) (lf 131956697071716) (lf 48933703852103) (lf 48933703852103))) (node (node (lf 5436088337) (lf 1704096) (lf 7674737355146901635140) (lf 5436088337)) (node (lf 6375596055) (lf 206716307161176) (lf 6375596055) (lf 6375596055)) (node (lf 12416639129) (lf 3277151) (lf 12416639129) (lf 12416639129)) (node (lf 181424653688898) (lf 828750301493461000) (lf 181424653688898) (lf 181424653688898)))) (node (node (node (lf 106663500726404) (lf 16040845519) (lf 828753600967917590) (lf 106663500726404)) (node (lf 12013723795) (lf 1892581) (lf 12013723795) (lf 12013723795)) (node (lf 125355399856260) (lf 3260685) (lf 125355399856260) (lf 125355399856260)) (node (lf 13624713411) (lf 3424633) (lf 13624713411) (lf 13624713411))) (node (node (lf 13221798021) (lf 52232775721031) (lf 882795692824231972) (lf 13221798021)) (node (lf 963870386419859607) (lf 7449960551) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3288637453) (lf 3260711) (lf 3288637453) (lf 3288637453)) (node (lf 12027664488512367419458) (lf 131951596797976) (lf 12027664488512367419458) (lf 12027664488512367419458))) (node (node (lf 1433745) (lf 12691900403601495359512) (lf 882802289893998640) (lf 1433745)) (node (lf 828746454143238280) (lf 991351) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 450611) (lf 3260743) (lf 450611) (lf 450611)) (node (lf 44535120437257) (lf 8486529194683838267446) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 11879456909) (lf 15772459235) (lf 936857580050448454) (lf 11879456909)) (node (lf 14966595743) (lf 210014640652350) (lf 14966595743) (lf 14966595743)) (node (lf 12819259547) (lf 3375461) (lf 12819259547) (lf 12819259547)) (node (lf 5436465223) (lf 936849886690279432) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 1409392645) (lf 1513271052884099088) (lf 891813891356016662) (lf 1409392645)) (node (lf 83572884127876) (lf 2040037) (lf 83572884127876) (lf 83572884127876)) (node (lf 1368201) (lf 3260687) (lf 1368201) (lf 1368201)) (node (lf 14161633475) (lf 3219847) (lf 14161633475) (lf 14161633475))) (node (node (lf 1188989885655097348) (lf 122609976631495) (lf 882806693175001126) (lf 1188989885655097348)) (node (lf 18143619768329) (lf 1974385) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228259887) (lf 3375413) (lf 4228259887) (lf 4228259887)) (node (lf 1035941177416278210) (lf 1490998) (lf 1035941177416278210) (lf 1035941177416278210))) (node (node (lf 113261375897744) (lf 14899822746) (lf 891820490707484740) (lf 113261375897744)) (node (lf 2214846491) (lf 16712130775) (lf 2214846491) (lf 2214846491)) (node (lf 20669939748) (lf 3244363) (lf 20669939748) (lf 20669939748)) (node (lf 110514274869385) (lf 9150639012831959007304) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 14026940553) (lf 15369543845) (lf 14026940553) (lf 14026940553)) (node (lf 1318945) (lf 3293443) (lf 1318945) (lf 1318945)) (node (lf 516151) (lf 3506533) (lf 516151) (lf 516151)) (node (lf 6375989323) (lf 882780299661443080) (lf 6375989323) (lf 6375989323))))) (node (node (node (node (lf 548869) (lf 14027448519) (lf 936849886958714892) (lf 548869)) (node (lf 1543675923) (lf 13208400242012121219110) (lf 1543675923) (lf 1543675923)) (node (lf 11476967587) (lf 3211529) (lf 11476967587) (lf 11476967587)) (node (lf 21475344432) (lf 3285391) (lf 21475344432) (lf 21475344432))) (node (node (lf 10000343173) (lf 1728659) (lf 891813892027105312) (lf 10000343173)) (node (lf 1237015) (lf 1630363545429098570) (lf 1237015) (lf 1237015)) (node (lf 1515657) (lf 3277079) (lf 1515657) (lf 1515657)) (node (lf 109964384813188) (lf 109961363914776) (lf 109964384813188) (lf 109964384813188))) (node (node (lf 147335631970308) (lf 5973401673) (lf 999900283486847014) (lf 147335631970308)) (node (lf 48929945329673) (lf 811059) (lf 48929945329673) (lf 48929945329673)) (node (lf 11879702699) (lf 3350935) (lf 11879702699) (lf 11879702699)) (node (lf 44535120453701) (lf 1917034) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 2214731785) (lf 1818832) (lf 114361558040656) (lf 2214731785)) (node (lf 4228112411) (lf 2039929) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651925142) (lf 3490133) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027399305) (lf 8855473108646722584676) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 1597573) (lf 16040714443) (lf 891813891221798932) (lf 1597573)) (node (lf 12013707411) (lf 16577781959) (lf 12013707411) (lf 12013707411)) (node (lf 827429) (lf 3178765) (lf 827429) (lf 827429)) (node (lf 5033730115) (lf 3252619) (lf 5033730115) (lf 5033730115))) (node (node (lf 13221601413) (lf 5973254165) (lf 891813892295540772) (lf 13221601413)) (node (lf 118209782161559) (lf 7584211051) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288686629) (lf 3277089) (lf 3288686629) (lf 3288686629)) (node (lf 1630279) (lf 7896107267041817853976) (lf 1630279) (lf 1630279))) (node (node (lf 647199) (lf 5973286937) (lf 891813893100847152) (lf 647199)) (node (lf 88520954929289) (lf 1859763) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040583343) (lf 3162439) (lf 16040583343) (lf 16040583343)) (node (lf 44535120453641) (lf 125356540198966) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 5436219409) (lf 6913040483) (lf 891820484265033796) (lf 5436219409)) (node (lf 6375858207) (lf 25233924184) (lf 6375858207) (lf 6375858207)) (node (lf 16711622839) (lf 3318163) (lf 16711622839) (lf 16711622839)) (node (lf 1486246156383641666) (lf 828753600028393480) (lf 1486246156383641666) (lf 1486246156383641666)))) (node (node (node (lf 872488965) (lf 1712209) (lf 828759098526138390) (lf 872488965)) (node (lf 14161207443) (lf 2040039) (lf 14161207443) (lf 14161207443)) (node (lf 1368103) (lf 3326221) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 3449251) (lf 13624729795) (lf 13624729795))) (node (node (lf 1188963496839159812) (lf 52232775720983) (lf 828755801064947750) (lf 1188963496839159812)) (node (lf 963870386419851410) (lf 7449927727) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 164929965735972) (lf 3309863) (lf 164929965735972) (lf 164929965735972)) (node (lf 12027736546106405347394) (lf 8412679151501408124952) (lf 12027736546106405347394) (lf 12027736546106405347394))) (node (node (lf 1695889) (lf 14966939803) (lf 882809992917844030) (lf 1695889)) (node (lf 828750302635278472) (lf 8121147495) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1499315) (lf 3342663) (lf 1499315) (lf 1499315)) (node (lf 48933166948361) (lf 8634040106774604464200) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 14026940557) (lf 195719848542276) (lf 14026940557) (lf 14026940557)) (node (lf 10671579287) (lf 210014640521278) (lf 10671579287) (lf 10671579287)) (node (lf 12819194011) (lf 3391845) (lf 12819194011) (lf 12819194011)) (node (lf 6376005711) (lf 101164197281800) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 2483134469) (lf 12396716465226540187664) (lf 101165136805910) (lf 2483134469)) (node (lf 10201768082) (lf 1876169) (lf 10201768082) (lf 10201768082)) (node (lf 1515685) (lf 3326223) (lf 1515685) (lf 1515685)) (node (lf 15235375299) (lf 3416479) (lf 15235375299) (lf 15235375299))) (node (node (lf 1188989885655154697) (lf 122609976533143) (lf 891813892429758502) (lf 1188989885655154697)) (node (lf 48930482233367) (lf 62129856716849) (lf 48930482233367) (lf 48930482233367)) (node (lf 7449485359) (lf 3391797) (lf 7449485359) (lf 7449485359)) (node (lf 1035945575462789314) (lf 125356540198966) (lf 1035945575462789314) (lf 1035945575462789314))) (node (node (lf 1187857) (lf 1826911) (lf 936856486981271620) (lf 1187857)) (node (lf 2214846487) (lf 16712130743) (lf 2214846487) (lf 2214846487)) (node (lf 20669939732) (lf 3178833) (lf 20669939732) (lf 20669939732)) (node (lf 14027399367) (lf 126458199326806) (lf 14027399367) (lf 14027399367))) (node (node (lf 11879587985) (lf 125909249589412) (lf 11879587985) (lf 11879587985)) (node (lf 1297054836638023696) (lf 3350935) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819292335) (lf 3539301) (lf 12819292335) (lf 12819292335)) (node (lf 6375989319) (lf 7674737322161552801800) (lf 6375989319) (lf 6375989319))))) (node (node (node (node (lf 548883) (lf 14966989007) (lf 101164465717260) (lf 548883)) (node (lf 1812127763) (lf 15504007367) (lf 1812127763) (lf 1812127763)) (node (lf 12013838499) (lf 3227913) (lf 12013838499) (lf 12013838499)) (node (lf 21475344416) (lf 3441009) (lf 21475344416) (lf 21475344416))) (node (node (lf 11074084997) (lf 680005) (lf 101165807894560) (lf 11074084997)) (node (lf 10256632915856673923090) (lf 131407411765419) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 828759099600830600) (lf 3162395) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026930679425286276) (lf 136349643374616) (lf 1026930679425286276) (lf 1026930679425286276))) (node (node (lf 9664831620) (lf 8120901719) (lf 1071957877524906022) (lf 9664831620)) (node (lf 48930482233353) (lf 679987) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819243183) (lf 3408193) (lf 12819243183) (lf 12819243183)) (node (lf 48933166964805) (lf 1966192) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 3288473609) (lf 14899871904) (lf 122058139484248) (lf 3288473609)) (node (lf 6375596059) (lf 206716307161176) (lf 6375596059) (lf 6375596059)) (node (lf 9076626847213796245654) (lf 3277145) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 936859236700815496) (lf 5903633718300100444168) (lf 936859236700815496) (lf 936859236700815496)))) (node (node (node (lf 1597587) (lf 14966972615) (lf 101165002588180) (lf 1597587)) (node (lf 14161191059) (lf 131407143526599) (lf 14161191059) (lf 14161191059)) (node (lf 15369281699) (lf 3195149) (lf 15369281699) (lf 15369281699)) (node (lf 5033746499) (lf 3375481) (lf 5033746499) (lf 5033746499))) (node (node (lf 11074183301) (lf 1531272257321074708) (lf 936849888569327652) (lf 11074183301)) (node (lf 819742003801809042) (lf 7584211047) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3288686605) (lf 3326241) (lf 3288686605) (lf 3288686605)) (node (lf 56629748359235) (lf 9150485864056349065240) (lf 56629748359235) (lf 56629748359235))) (node (node (lf 1216014783430770704) (lf 8120901657) (lf 936849889374634032) (lf 1216014783430770704)) (node (lf 88520954912905) (lf 1728691) (lf 88520954912905) (lf 88520954912905)) (node (lf 925745) (lf 3211591) (lf 925745) (lf 925745)) (node (lf 48933166964745) (lf 126456051843126) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 9731940489) (lf 7181492323) (lf 936856480538820676) (lf 9731940489)) (node (lf 10805829787) (lf 16712122552) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 3342687) (lf 136901614297241) (lf 136901614297241)) (node (lf 128656686538946) (lf 882806691161735176) (lf 128656686538946) (lf 128656686538946)))) (node (node (node (lf 2483101701) (lf 1513254010252492816) (lf 855785094336987158) (lf 2483101701)) (node (lf 204821) (lf 16175112393) (lf 204821) (lf 204821)) (node (lf 1324087980348203042) (lf 3162383) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14161600707) (lf 3473785) (lf 14161600707) (lf 14161600707))) (node (node (lf 9740205143287027277828) (lf 48934106488855) (lf 828759099599880230) (lf 9740205143287027277828)) (node (lf 1253401) (lf 8855513644349823500462) (lf 1253401) (lf 1253401)) (node (lf 1433647) (lf 3326247) (lf 1433647) (lf 1433647)) (node (lf 12027736550504854519879) (lf 9150548914451132366872) (lf 12027736550504854519879) (lf 12027736550504854519879))) (node (node (lf 1695903) (lf 14899888330) (lf 891817192172601406) (lf 1695903)) (node (lf 828750302635262088) (lf 974951) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466531) (lf 3162443) (lf 1466531) (lf 1466531)) (node (lf 48933703852041) (lf 8855401035659521736776) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 10805715081) (lf 195719848542244) (lf 10805715081) (lf 10805715081)) (node (lf 12819095703) (lf 3195139) (lf 12819095703) (lf 12819095703)) (node (lf 12013887643) (lf 3424613) (lf 12013887643) (lf 12013887643)) (node (lf 7449747535) (lf 7305793433487435923464) (lf 7449747535) (lf 7449747535)))) (node (node (node (lf 4630618117) (lf 1080978823360086160) (lf 828753601236353050) (lf 4630618117)) (node (lf 83572884127876) (lf 2040049) (lf 83572884127876) (lf 83572884127876)) (node (lf 1351817) (lf 3162391) (lf 1351817) (lf 1351817)) (node (lf 55530236715075) (lf 3359103) (lf 55530236715075) (lf 55530236715075))) (node (node (lf 10268778629) (lf 1108007568553951430) (lf 909828290939273254) (lf 10268778629)) (node (lf 48929945346057) (lf 202317723713616) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228243499) (lf 3424565) (lf 4228243499) (lf 4228243499)) (node (lf 1035945575865450695) (lf 1638472) (lf 1035945575865450695) (lf 1035945575865450695))) (node (node (lf 1140957193) (lf 1576312102153994270) (lf 107764488273988) (lf 1140957193)) (node (lf 4228128799) (lf 16577781975) (lf 4228128799) (lf 4228128799)) (node (lf 20669825044) (lf 3211601) (lf 20669825044) (lf 20669825044)) (node (lf 13490512009) (lf 131955757547606) (lf 13490512009) (lf 13490512009))) (node (node (lf 14027071633) (lf 1892455) (lf 14027071633) (lf 14027071633)) (node (lf 10805829785) (lf 3482023) (lf 10805829785) (lf 10805829785)) (node (lf 12819292319) (lf 3359079) (lf 12819292319) (lf 12819292319)) (node (lf 7449731143) (lf 891787498916200456) (lf 7449731143) (lf 7449731143))))) (node (node (node (node (lf 1161964990027153412) (lf 16040730831) (lf 828753600833699860) (lf 1161964990027153412)) (node (lf 10134659219) (lf 16577847527) (lf 10134659219) (lf 10134659219)) (node (lf 15235063971) (lf 3260681) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 3457393) (lf 1597507) (lf 1597507))) (node (node (lf 13221568645) (lf 679957) (lf 828753601907441700) (lf 13221568645)) (node (lf 10256777031044749778962) (lf 130857656139946) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1400875) (lf 3211553) (lf 1400875) (lf 1400875)) (node (lf 1026930679425286276) (lf 8412535036313332006936) (lf 1026930679425286276) (lf 1026930679425286276))) (node (node (lf 9664831620) (lf 5973401625) (lf 101166478983210) (lf 9664831620)) (node (lf 88520954929301) (lf 2023635) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040468655) (lf 3522881) (lf 16040468655) (lf 16040468655)) (node (lf 40136939708425) (lf 2031736) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 5435957257) (lf 1818784) (lf 130854232637528) (lf 5435957257)) (node (lf 4228112407) (lf 25233924214) (lf 4228112407) (lf 4228112407)) (node (lf 9076653868811560468630) (lf 3342681) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663051) (lf 828744803935240200) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1597603) (lf 16040714439) (lf 828750302432985110) (lf 1597603)) (node (lf 10403111059) (lf 135805726941383) (lf 10403111059) (lf 10403111059)) (node (lf 15369281669) (lf 3244301) (lf 15369281669) (lf 15369281669)) (node (lf 13356277955) (lf 3408249) (lf 13356277955) (lf 13356277955))) (node (node (lf 13221666949) (lf 1761367) (lf 101166076330020) (lf 13221666949)) (node (lf 963857191877664914) (lf 7584210991) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2885984269) (lf 3162407) (lf 2885984269) (lf 2885984269)) (node (lf 56630687899719) (lf 125354526933016) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1302673) (lf 66526426767385) (lf 101166881636400) (lf 1302673)) (node (lf 720660063086346376) (lf 135255098540210) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 131953275027600) (lf 3227975) (lf 131953275027600) (lf 131953275027600)) (node (lf 48933703852101) (lf 131953610063926) (lf 48933703852101) (lf 48933703852101))) (node (node (lf 10805715085) (lf 15504023779) (lf 1071964470836396100) (lf 10805715085)) (node (lf 10805829783) (lf 210014640652382) (lf 10805829783) (lf 10805829783)) (node (lf 16711622809) (lf 3514795) (lf 16711622809) (lf 16711622809)) (node (lf 5436465227) (lf 891813890416492552) (lf 5436465227) (lf 5436465227)))) (node (node (node (lf 4630585349) (lf 12396716465226540187664) (lf 882806692101259286) (lf 4630585349)) (node (lf 83572884127876) (lf 1974501) (lf 83572884127876) (lf 83572884127876)) (node (lf 1324114368627269666) (lf 3244303) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 15235342531) (lf 3187075) (lf 15235342531) (lf 15235342531))) (node (node (lf 1188989885118226436) (lf 52232641372183) (lf 855785095410728998) (lf 1188989885118226436)) (node (lf 48929945346069) (lf 1080995317645164718) (lf 48929945346069) (lf 48929945346069)) (node (lf 3288719403) (lf 3440941) (lf 3288719403) (lf 3288719403)) (node (lf 963883583378350274) (lf 8486529178191163850776) (lf 963883583378350274) (lf 963883583378350274))) (node (node (lf 1695919) (lf 14899888282) (lf 104465953390654) (lf 1695919)) (node (lf 155033153003538) (lf 974903) (lf 155033153003538) (lf 155033153003538)) (node (lf 1466515) (lf 3195211) (lf 1466515) (lf 1466515)) (node (lf 13490512069) (lf 9150548940839411433544) (lf 13490512069) (lf 13490512069))) (node (node (lf 11879456905) (lf 195719848296484) (lf 11879456905) (lf 11879456905)) (node (lf 14966579351) (lf 3260675) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 3457381) (lf 1564735) (lf 1564735)) (node (lf 5302214727) (lf 7674728314962298044424) (lf 5302214727) (lf 5302214727)))) (node (node (node (lf 2483200005) (lf 1761491) (lf 828753601639006240) (lf 2483200005)) (node (lf 10000416900) (lf 2040009) (lf 10000416900) (lf 10000416900)) (node (lf 1515697) (lf 3211543) (lf 1515697) (lf 1515697)) (node (lf 6778593349) (lf 3383707) (lf 6778593349) (lf 6778593349))) (node (node (lf 13490135177) (lf 1108003719927611542) (lf 936849888703545382) (lf 13490135177)) (node (lf 18143619751945) (lf 202317723713584) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228243495) (lf 3473717) (lf 4228243495) (lf 4228243495)) (node (lf 1035945575865442498) (lf 1867876) (lf 1035945575865442498) (lf 1035945575865442498))) (node (node (lf 2214731789) (lf 1827031) (lf 108863999901766) (lf 2214731789)) (node (lf 6375612447) (lf 16577781943) (lf 6375612447) (lf 6375612447)) (node (lf 34638307581975) (lf 3244369) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027399365) (lf 8855464093750886432854) (lf 14027399365) (lf 14027399365))) (node (node (lf 14027202705) (lf 61029808136231) (lf 14027202705) (lf 14027202705)) (node (lf 88521290481808) (lf 3383707) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015575691422) (lf 3457383) (lf 105015575691422) (lf 105015575691422)) (node (lf 7449862223) (lf 936823495189987336) (lf 7449862223) (lf 7449862223))))))
set_option maxRecDepth 524288 in
private def p10622 : Prog := (q (q (ReplayFast.packedGroup 6 0xe8623681f107410d1e1fc81d107f909ce135827285530d1c1f442a785520a9a075c1f301d60d52026c08302be01321cfc069073d00de00b81d1006d11b60e5803684f709c413d437b831e0dea08ac15f02290dae06f836a884b018c06280348387070c1cc440f86c208520f5c237036903d607a80b2831707bc0c581ea81270244049436b83e60daa1ffc0f7015d00de033803686f7075c1bd43f987fe0fe40e5846c87ff070c0e383fe87d310941f480bd081d00be017809e876b03f4133439380f20ed2067c0d50726033a052c13d01490eb6240847e868301841a0847e86eb019c1ba421182d20eb20a3c211028d120e0fa8482893b017401b4495840606f21a3c347018a02e420d4085810a029a1b6c01300690bbe0f38254834b00240d240b181ee02c20d2c00d034903ce03480fa811f023c07942d38392085215ec2d305620bba139c2bd06da09ca241c06b0905124e0f88235092511fe0fb818d03610c3e0e9830e88eb037c19942a784e20a9a1ebc44102be115a0f6c2a503d90136080804d09390f4e0f88494818f021c063416d85b605b21bac1d1002e00d2000c0b9092a072c1428375000a000423a4105804a04121dac0230081068e01781a2828f051c24643ad81560342120c25b04cd05960a981648143097c050421f843e09020a1c143028e0a9a079c0f3015d0e8e00e849e873703cc04780ac859f020c053409381260b3a1b9c0f701a500ee062803a82cb0b840b2436f88ae113c0c0842485e3022c04682ce848f0bc4125824707ad0d96124824507a50bc61d68243076908f611f839b047905fe028804f02fd060e0a6818285bf0d5c1ae4047808e0d9412e415182a202540ad42578216095a0b6c16d05d9095e0a88256857f053415f426f84de0b7a0abc25b06dd05560aa81568307060c17842c382160b441c38373071e0b0c23f436f85620b5417742c1843e0dba0cdc095074505660a88158833306640cd42a384da0ac4151415d858208a40ae4209832608240f644a380aa05fa1cbc39701a5128607680588713019c1c4403b80ce00ea24ac06709290cce0318332832f083c0cb449f80c2010a1bec06906f912660f7849885f7006417d40c781de031a16bc17905ad003e02880530252003c0f6439781620e5c06a42b58416052415282b4864700b404f40a9864602a224ec101027e045224dc023010e032404c4499831607a21bdc28906f511de0e7806103e2091c23b8492892f0d7c10a41e1804e0784020411784fe045a17dc05f0085086617d8218891f0ab40bc848e84ef0cfc13b447f85fe05621f3c26b04e50e86180834b03610d0623f804284af0d0412b434787e602ec1f3418383060d1c1d04495860e0d440e581b1000600d2249c189038a06c20a0c101022f050408b4389842a0e241af437b841e06e20cdc19b059d031e06380ae84830b84167416b85b605ac17641a9843e09540d4824086df0b8411e436d86de0e121a0c34106f50cfe1b6833e892305bc16cc2d905d9123e16a82f0891b01ec07880588917083c0de4489857e0bf41ca447588ea06c21b3c25106ce0c2206bc08501ad055e0ab801085bf0b7c1674275841a06f20d4c2090351095e13582748143087c12b409b8142002404d41a9832606e20d0c1a1001606a21a0c34102b1058e17080ab02c5121e0818128890b01bc02c404580e600ac022447f861a0d3223ac48100690e4e0b480b2851f087c12f8254837f063c11d8392832f0034045808d037e0a3414782ce832b065c0ca82ce873f07cc1aa430f806a0c3c021439b81ee02b2019c05d002600ca1ccc18903610e5e04380b28077075401d8381870203ea1c9c20d036d001e0538285000d052e0a582b687130c1401b4217831e06e2032c06503aa085a1c1c35b042903960728354842f0aec0fa8216813b008c04e437f80ce11fa1bec1f304350dd606d8474836707c40d9436f87260dd21aac39707350d261cb8354868f0d241a3434186920d021b1c36f06c50dde1c4837e86db0e241bb4369873e0df21a1c34306d90d9e1a1836686c30d0c1b0436587060da2195c38306c90bde1c1832a85eb0e6417a400785ee001a17ac2f5000d0cce06280fa866303bc0638330864b00a4022431980fa087217cc3970649013600382f90665011e18c804c80430084036804689070aec10b448186960c021abc39906ad11fe0e8821488f707bc0c681b3839606ca18ac04d062a0e5c180803688eb02e4053439d860a0d7a1cdc31500990e46031803a86a70d0c1a9436b809a086c23a8314861f0c1418742fb85f60d8217cc36b05f10e2e1c98390870f0b44173438186520c161c583048637008c23d430d87320c3217dc04d05f60c6a18bc31700990d3e1c5834e814b0294026432187160c82052c319050a029218ec39706390cbe1cb832e86970e5c1a54331810e02b2191c32307060cc219dc39b07010bf617e838685d30b4417882e907390596055816485ff0e6c19d42e985fe0e3417442f385a20ba2082c10500210b5e16b82f2867b0e4c19e447d801200340d142dd83720b740db447b80ea0334020428587060c8a083c1b9050a0a2c1674105820a041c167447980ea03bc06580fe829f01ec0a74477842a0d2c23ac39706b50dce1738275071e0e6c1b94473873e0e72160c2e905820562099c14d0265) (q (ReplayFast.packedGroup 6 0x4ec15d8068802b01b41f58033087e110c03e802b002a10e2015c1f3002e0e2200ac43d031a01bc20f80df00e210d4019843f03e601f402d8015086609fc1a781b10462110200ac02b087a01b41f58033087e01cc00a811184f2044200ac3eb002a109a039c033087e07cc03e805b06020c241a5836108f6086c13e82b9056d003e037841f01be01c421a8033087e07cc03e805b001e0c04184830506960d8413f8073090610cc0c381150889003e037841f01be01c421a8033087e07cc03e805b001e086c24182b9088a05f4219827f02ca0d3c039417d822a0ad4143819882cb01bc20f806d07d601f4001803680e701f4019843f00e210d4241844503e6016c10d82b900da0fac0d9827d056d003e037841f006610fc1ad82c100e210d409d8137088a10cc152800e8023110c0df8011087a064c0b2840100e201ca0b2c443037e004421e819302ca0fac03b8073886a04ec09b807308890596019843f03e605f421a807b02c905f603e817d06be0506182814082cb107c0b2830705ee06e623a844082cb107c009807d006d0046019843f03e601f4104835f06ba0c141ab830d002210d4038807b00ee100420f83eb002600de2128440802301f4019843f027604dc2228433006e100409884270206126421c803102820fac03a801102ca107a008c053031e076400881b905ba0a34178403780da0fac2228033087e0dec01b8438841301f4019843f00b608520dfc033087e110c0f981bf080201c4037843502fa107c019843f05820d6a0bec07d006610fc02d821b09060ae40be844483f708cc22041bf806610fc22181f300fa06fc20f807507d6004c1c441e787d6004c019843f03e601f41c441bf806610fc22181f3058201f4019843f00b60e0a03ec033087e11040ea81cf03920fac21c843b00ee01d41bd8435083e111415d813b037e110c06f807c837f00cc21f844103aa0fac03b8435039210ec0e7843906f6111409d81f5038201d420f82bb00b606fc20880db043105de0c7815480fb00cc21f81f300b60862039c115086500ce039807908020fac0bb807d006506a61bd843a80fb01cc200807d083e01fc21a81a901ba03640b4c43702d210720d4c07907d6110418382f700fa0ccc20f4195826204b421383e9086505f614482b682ef01e41f5807d083e05ce062844082d304b40b9843282cf082c203416585f6101a0b1c25f0579055e06e8354829f06e4145810704720652088c1030221018e03182df09310536144848a80c707bc1bf4035802e00d41ba80630841051613a81bd092a08220a1c43b03f6110a092c2db05d9044e1f3837906c608b2067c2c3019d03560cf83a8819f023c1df404d803e0132034c06906d5023e148808e81570b4c134408f819e050c047829b01a9023e0a180ab05c6023c14a8124811f050c05580cf05ce0f0c1e082eb071e0e541c6833b06ee11cc0a982b1049a0a8c15e82e90226079c12d817702ae0964163808e8287033c0b382e681570a6c06782e7052e035417080ab0351035617182d105ca0c3c12282ab0441033e14d82e3019e0a5c0a782e702a609c410f40cf81aa09ec23e824105ce05f414b8169028605340a28121019d050e0b481650232084206ac2e701aa0a5c13882e30286053e09282e48287054c10f40d584f6090413882e702c6050c090829702d2053c06a416385ce054c13d8241052e05a40b1814d85ca09140a6822908110b9616882e5072a0bf41e28353057d0b9e148829705cd092606a80d101de02ca0abc2f3071a11cc1e181570781005600a846c848b091412483d486a70f0415683c485cf0b44173838d08e60f041e2848f07710d1e14c81a0866b0dcc1cb405780ae128a15bc05100a60ada197c205043902f622080bd08210c3e1b283e104860f62169c20504cd06260c482d285df017417742a780d20a9a000c063000105160a2814e81eb058407a42ef803a0c3a169c1cb07410b0606f839e854f07c4169428f82f20e9a132c1a108b9098e04383fe8413088c1324167851e08240b3425f8546096c177417b82f605f402c416784be0b02047c08f02cd055e0ab82548447014c02a80fe844305341a34127824e0a9a076c0ed01fd082e04380ae8127024c05741a984be06a20fec3d7083506d60fe81b4814b020c05241ed882a0604209415f8446088400840a581ce0292078c26901e2098a08ac20b03d902a6073815f0152045218bc233010909fe09b8316822f119c217846308be045c220400b801a002c04f426d86520c84042424188fa00ba07cc0f9048104fe04a83a4827b04fc09e843281eb024407a405f81b2017a126c2d504d9045609f811483d707ec0f541c383e2070a123c05d06d90506009849c824b0934123405f80be03ea042c0e10109045e08b81250809045e0808117065e0c0400d846d07e604c4090844e824b04240898141004204920a0c27f02820cbc1808335000611b41fa433584fe050419a835303660fd609083f287d30524152848685070a0c1fc81cd039207141fb428385060fa40e981cf07f50fa623481d507e90a0e141846a82db02bc0b680b2868f12241734283868e11c2136c26d05620a0a1d5c149056d09ce1568272849b09241268245075502e620f841101720faa000c1f1000107e606d80fa832b06540db404980de01220f4c1f903d1) (ReplayFast.packedGroup 6 0xd6000801d031e075c00cc0870822022420e80e1011a022c0408441000600640538321050a0ca4183805f083e0c6c1f5824703aa00ce21f8203020d00c60018375073a0dfa015c02b00060bba015c49b07d5009e1f58003007100161a5831d03620014053402580020c9200ec3250801006e1b38424803308bc11981b7041a110a008c231046a110c1318410801307341d682468007000c20f800907d602f422080c3080e031c00080b501da0282004c011087e078c2208011087e000c20f80b500020e4c0208407001202dc0cd8411049e03bc05782d9027d00560a48432802300440018049083d004600a8011087202d400080bd03c20faa00ac003083e02d400080ef01fd0046200801103a2004e1f5811d002500462008011002a0fac00e8003083e003c1c4401580220fac21a840102820d641af8131090604b421384450866040c1f48149025210f4150818a8023100400880250027109c09081310869004620080b5000201040ee844108ee10ea007c1f503e611140a38442800701a4001840701821102001c17307d602d4043809c8003000c20f800f080200040158442800700cc21f8001088607cc001805b009e037c00984370022104400a825d06860cb407d80bb0881005600081fb0885004e00084430026060421a807703720faa009c001088600cc21f81f300fa016c207832c801f00cc21f8001088607cc001805b009e01c40378435083e003c01880118122037c07a8161045e02b412e80b506860cb407d400f80de107c036805b082202e40fc8329060a010a000c00300fa00cc02d80270022107c00d80010872004c0008439006610fc03684010006009c008841f00360e8c18582f9001e03d40b8841101ae1072007c0770022003a009c3eb00260e0401a400180021102007c4350062107a000c00f00020fac00180270022107c00d8033087e03cc1968361002a00640c782a708750056019843f001e004420f8003004e006c0798327061a000400a83ea8037037406d843701ea104200cc06d0802000c16482cd00360064213840701160412007c011083e009c00182cb0592013c05a80bb01261042000c011083e009c019843f00a600dc20884410002003c21d4001846a000201bc003004e03d421b8011083e110406e8033007610fa009c011004e000c16582c9009e02d404980b88023009c00182cb0592013c03a83eb006e014c028804f090a100403a83eb00fa091c181830d0026004201bc0b5012602f2013c033087e08bc0138439009600dc1f5837506020d2c18e8349038610ec11d8411010a10741298499087900de02580270872016c036807500ca100420f843b0476104401b831105ee07e2025c04b00ea107c032843b047601a622080bb08210196013843900da100400e8033087e08bc0e1834d061a0052025c22f004e10e4019843f07d6012c21d80170311012e11d80bc804f00cc21f802703ea07c40d4844480870fac03e8390804f11040218003004e0fac02580c5017a030c20f81610662101a013c00305920b34013806502ee08fa032c06d0802009c117800305920b3403e8033087e0584048823b047a10ec064840700320d0421e819102a9012e021822f000600cc21f83eb0096107c0348411047610ec1e982f701e6036403240698096107c03e8069050a0c1c1c84069845e01a4001404b845e000c03e8053009e01442428401048e0c0418e804b082201a6042806582e21072025c00302c205fa021c22f000601f40298051086e010c200804b083e01d424683eb086a04e403280e301ce1074208823b087601a41238301069611fc129843c80d302d40a9839a80cb0fac009807d00b60c52025c43700960fac03b81810869012e06e80430802000c03e805b00261104062842506020c1c1aa82f7027a017c0ba841c808701c403784350302107a001c0330006100403782688063060421b400f831e075c0db400380060fac220800f006610fc02780310872010c05a80bd018611dc203843b0476082a021c0310872014c00780510086107c246843500060fac220807d006610fc1238301061204c4096834906c2109c2198065090e111415082a5031610f2018c053001e0144021841f091a10d4098812d084e10cc01881108087000c1f58013088201f42128303061a004201bc033074610fa001c06d080200cc21f80370872000c21d844100ea107c03b8435001e01f402d83a306220c4c17b8361042a120c025844501e602ec0ee814d0476104201bc0030876003c029818f03b2053a001c033087e07c403a841f00da1004220807d009e0a9c1af835d069e0c3417d8407002a000c0d8822f046a1044064820a802b01b4200801180b6010a007c443002210ec0078401002a107c015c07503cd0056019843f03e601f402d801505820e0a00ac015006610fc0f9802b07d601dc21a8137086608241ae8357006e10f40c681e8806f01441528131090e109a015c033087e07cc03e805b092e004c03e8305006d00562228015086a01dc1f5807b083e01f4019843f00560abc1be835f056601f4027834f060a06d40f58247045e104405a80bf02cd00ae1f58013083e00cc21f807d05820c0401b4015806610fc0f9807d00b604ec241835b01d603940b4400f802210ec221807d006610fc038806f086a107c0078015088a))) (q (ReplayFast.packedGroup 6 0x89c112800902b5003612b8043055a00ec1e4400182460002005c11f0001001e08d80008007013c000c045000600ec000817f000e008402b821c800301240038021001601e401d832f0002099a005c00100160cd41da805a80170004006800b001e02c4133400f80020dbc0038021007e1254007802d0082010c1548013046a07b41f2401387b609cc1d9400d800e0084000803b00fe02ac10e400b807600fc005804307c601241ed8019002a0992005c0490076002c00d83dc801700ec0248007004200fc24a804308be00641ef80150055001e10982690003000c0068223001a015c0228043003a002c068801f023a0464000800708ae103420d842f03fa013401383ba800f00340228023002600841018006801701240068055008a010c01f80cb0166002c0d280310065007e00e80b5001a015c02280d1023a0464000801f08ba105c214845302020064054401f808a012a00ec043008a00bc18d8051058e003401f800b002e09841008254801b011401d83190019001e0218045003a00c413080b50832118411980e90052047401e80cd023210ac20580010202007c0418007030e069c11584588053010c06883ef005200bc22c403181fa012423c8053034a00c41f7802908b100c6011802d07d9007607e8049008a0984021846508be00c400e847900a60694019401d808a00fc20d80e9046e0f6c01b801c80630114021831b006600be0d2802e803b106c05a80d1081a047408c8083059e10bc000831f0202007c17a400d801a02d4022803f0042007406580cd0242047408c8031089e1034035805d00b206f202ec41b004200fc01d811708be052c1d581f108ae07f40528446806300fc02280210086004c01a8049037a00ae0d08458803b00741f9802b0062117410b845e803b004c00e803507da085c1f7400d80920034078803f008a06f4006804301fe01d40d08016801b011401d831880170124001814503760034005824880b7013c1cb4003824a000a02cc4910005014e0b6800280a30bb4001404f82de000a010c003053e118c01083f10052116c025c3470005008608e80210859012616c80028043048422680210262100a023c16b0005011614f800280870a640014041801e008c1b7403f8526000a01dc29d000500ce1f9845d0066117a01cc0d5075d00de0d683bc806b07241de4033838e0ef2018c1cb077900b60e683bc805707441de402983a60ef2013c19d0779009612583bc804707141de401d83aa0ef200dc1af0779000e1e380230036000c00e402380360a5c1e2401d80360b9c1c3838d08e60e3c19d801b02a6033c086810f02be09bc1e181630781006e16183be8033090c1de4017850607941de401182a205e419c82ff08e60d1400882d6802b067c1de4013839e0ef2008c0f90309000e047810900220cdc1c2800280230cf41c5815c801f112c22a81810845002619f83e6800b0da414040038266049c15f4001888200041148406800300040088411000610fc24d800e8007000c0088411000a10e4220849b07d6074c00d4003801210ec10180110822001421c844100060c1c1958013001606dc117849b07d6074c12880110822021c19180ce802700240ed843a8023001421c8441000600040088089083a004c00a83eb002e006421f802706020c1c18e82f7062e110c1308325083e017c2004019802a0fac0088089083a002421d80050872000c018837503ea0c04222831d032e08bc04240158022026c01f80090876000400680190039004e046808b001a002421d8005087211040e081cf006500460028439088200440e980128023005420e80230022004e01a83ea8023107c00284390882000c00080110025008e00080250886098421f8023001f0fac007801c8047008c0668096804b005420e844100060c5c142830700360fac066809a8037000c0124015800a10e4220802b088608cc074801b013603341f58015087e07cc0184015813603341f580090876000410184a1013e04d4014802d0802109c02e804703fe04bc00a8444803700ac22184410466028c00284390006107c01a83eb01a6005c00d8099005a033a015c0a304a610f404d802b01a600d6011809e8057001421c8261019a10fc03183ea8027005c2124011860e0bdc02f801c8013110400284390006000419284010012104424d82ef07d50026004843d03ee0042004c001064a1004004843f035611040018013082208d4008814304c2107c0158253083900ae136805e80271104002802b08710046220800508720714001823507320d44142832b010a094420e80cf01120c8a004c441000a10e40e281f100c200c410a83eb06be126c1a78493082100162208003000200d421d8005087e01142008037087a07dc009803907d6091c02e8009060208bc11882350022110c208820504c203dc20f833500b205ec09a8157086d004e01a843b000a10fc0228401088207340094037800a10fc0c881df0345001601a843b0882000c00081f1039200dc1af835b060a0c94200824707d6126c04d80cd0822107c11a80db000900de01a843b088207240f88039006e0faa01cc00b013600fc0d1403780ce0852012c247004a100201ac035005d003e001844103aa091c1848361060e0bdc02e821503e607d40f78443088a10f41298195083a10d402f800f083d) (q (ReplayFast.packedGroup 2 0x3400480430006068401c8451086211bc09584490756081c10780168013001404a80450086011c00480110795002600a8113058a0022002c03b008a00940078045004a010c023800305aa0034002828f0305001600682d5002a09ac1f3827306e200d4002400f80060ec2006c047001a0ab401d83ce8013) (ReplayFast.packedGroup 1 0x8a010c01f80470006000400283b700220f42002c001079a0054085827702b1000600280070016000401d804504fa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10622 : (runProg 5 (evenMask 217) (s10622,get4 s10622 0) p10622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h84 h93 h94 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u3 := (R (R (R (R Z4077 u14 14) u38 38) u78 78) u102 102)
  have u67 := (R (R (R (R Z4078 u14 14) u38 38) u78 78) u102 102)
  have u5 := (R (R (R (R Z4079 u14 14) u38 38) u78 78) u102 102)
  have u69 := (R (R (R (R Z4080 u14 14) u38 38) u78 78) u102 102)
  have u22 := (R (R (R (R (R Z4926 u14 14) u38 38) u78 78) u86 86) u102 102)
  have u26 := (R (R (R (R (R Z4941 u14 14) u38 38) u78 78) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z4980 u14 14) u38 38) u78 78) u96 96) u102 102)
  have u109 := (R (R (R (R (R Z5004 u14 14) u38 38) u45 45) u78 78) u102 102)
  have u112 := (R (R (R (R (R Z5005 u14 14) u38 38) u48 48) u78 78) u102 102)
  have u63 := (R (R (R (R (R Z5011 u14 14) u38 38) u78 78) u102 102) u127 127)
  have good : Claims4 f s10622 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z2007 71),(R Z6961 u28 28),(R u1 Z5 1)⟩,⟨Z387,(R Z2634 u52 52),Z387,Z387⟩,⟨(R u1 Z814 1),Z3351,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1614 32),Z3803,(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩,⟨⟨(R u65 Z62 65),(R u121 (R u109 Z2126 109) 121),Z7418,(R u65 Z62 65)⟩,⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z2719,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z3425,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1759 u102 102) u106 106),Z3886,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩⟩,⟨⟨(R Z189 u67 67),Z2241,(R (R Z7593 u28 28) u108 108),(R Z189 u67 67)⟩,⟨Z559,(R u57 Z2941 57),Z559,Z559⟩,⟨(R u7 Z1148 7),Z3570,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1818,(R (R (R (R Z5007 u14 14) u38 38) u78 78) u102 102),Z1818,Z1818⟩⟩,⟨⟨(R u7 Z338 7),(R u112 Z2489 112),(R Z7751 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z716 7),(R u121 Z3060 121),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1379,Z3696,Z1379,Z1379⟩,⟨(R u116 Z1860 116),Z5812,(R u116 Z1860 116),(R u116 Z1860 116)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z2016 71),(R Z7118 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z418 65),(R u116 Z2645 116),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z864,Z3359,Z864,Z864⟩,⟨(R u1 Z1663 1),Z3830,(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨(R u65 Z66 65),(R u46 (R u42 Z2149 42) 46),(R Z7523 u28 28),(R u65 Z66 65)⟩,⟨(R Z518 u3 3),Z2825,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R Z1072 u69 69) u86 86),Z3471,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z4838 u38 38) u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩⟩,⟨⟨(R (R (R (R Z297 u69 69) u78 78) u86 86) u102 102),(R u42 Z2256 42),(R Z7663 u108 108),(R (R (R (R Z297 u69 69) u78 78) u86 86) u102 102)⟩,⟨Z574,(R u121 Z2957 121),Z574,Z574⟩,⟨(R u71 Z1171 71),Z3620,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1823,(R (R Z5044 u14 14) u78 78),Z1823,Z1823⟩⟩,⟨⟨(R u7 Z343 7),(R (R u112 (R (R Z2506 u108 108) u110 110) 112) u128 128),Z7798,(R u7 Z343 7)⟩,⟨(R u7 Z723 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1428 84),Z3754,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z1893 u5 5) u38 38) u45 45),(R Z6783 u28 28),(R (R (R Z1893 u5 5) u38 38) u45 45),(R (R (R Z1893 u5 5) u38 38) u45 45)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u71 Z2023 71),(R Z7217 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z427 65),(R u116 (R u84 Z2696 84) 116),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z3376,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u65 Z1692 65),Z3860,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u65 Z71 65),Z2194,(R Z7542 u108 108),(R u65 Z71 65)⟩,⟨(R Z544 u67 67),(R u63 Z2836 63),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u22 Z1088 22),Z3503,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z1787 u3 3),(R (R Z4856 u38 38) u102 102),(R Z1787 u3 3),(R Z1787 u3 3)⟩⟩,⟨⟨(R u71 Z321 71),(R Z2267 u48 48),(R Z7708 u108 108),(R u71 Z321 71)⟩,⟨(R Z596 u108 108),(R u63 (R u57 Z3019 57) 63),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3647,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z1831,Z5494,Z1831,Z1831⟩⟩,⟨⟨(R u71 Z363 71),(R u121 Z2538 121),(R Z7823 u108 108),(R u71 Z363 71)⟩,⟨(R u71 Z740 71),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1485 93),Z3775,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u7 Z1984 7),(R Z6843 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z2054 u38 38) u48 48),(R Z7250 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z488 u78 78) u106 106),(R u116 (R u84 Z2707 84) 116),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z3386,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u65 Z1703 65),Z3868,(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R (R Z165 u3 3) u20 20),Z2226,(R Z7589 u28 28),(R (R Z165 u3 3) u20 20)⟩,⟨Z551,Z2878,Z551,Z551⟩,⟨(R u7 Z1137 7),Z3563,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1814 u67 67),(R (R (R (R Z4955 u14 14) u38 38) u78 78) u102 102),(R Z1814 u67 67),(R Z1814 u67 67)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7741 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z707 7),(R u121 Z3047 121),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z3665,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z1848,Z5703,Z1848,Z1848⟩⟩,⟨⟨(R u71 Z367 71),(R u116 Z2602 116),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z758,Z3325,Z758,Z758⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3782,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u7 Z1992 7),(R Z6859 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z2010 71),(R Z6996 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z389 1),(R Z2635 u52 52),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z843 65),Z3352,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z3823,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u65 Z63 65),(R u121 (R u109 Z2128 109) 121),(R Z7446 u28 28),(R u65 Z63 65)⟩,⟨Z493,(R (R Z2740 u54 54) u61 61),Z493,Z493⟩,⟨(R u116 (R u84 Z1016 84) 116),Z3427,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z4739 u14 14) u78 78),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),(R u42 Z2244 42),(R Z7594 u28 28),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,⟨Z561,(R u57 Z2946 57),Z561,Z561⟩,⟨(R u71 Z1158 71),Z3613,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1819,(R (R (R (R Z5008 u14 14) u38 38) u78 78) u102 102),Z1819,Z1819⟩⟩,⟨⟨(R u7 Z339 7),(R (R u112 (R (R Z2501 u108 108) u110 110) 112) u128 128),(R (R Z7759 u28 28) u108 108),(R u7 Z339 7)⟩,⟨(R u7 Z719 7),Z3071,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1390,Z3713,Z1390,Z1390⟩,⟨(R u116 Z1863 116),Z5854,(R u116 Z1863 116),(R u116 Z1863 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z2019 71),(R Z7130 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z421 65),(R u116 Z2647 116),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u26 (R u22 Z882 22) 26),Z3372,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨(R u1 Z1666 1),Z3854,(R u1 Z1666 1),(R u1 Z1666 1)⟩⟩,⟨⟨(R u65 Z68 65),(R u42 Z2151 42),(R Z7524 u28 28),(R u65 Z68 65)⟩,⟨Z529,(R u63 Z2827 63),Z529,Z529⟩,⟨(R u22 Z1077 22),Z3472,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1765,Z4840,Z1765,Z1765⟩⟩,⟨⟨(R u7 Z315 7),(R u42 Z2257 42),(R Z7690 u28 28),(R u7 Z315 7)⟩,⟨Z577,(R u121 Z2962 121),Z577,Z577⟩,⟨(R u71 Z1175 71),Z3642,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1825,(R (R Z5458 u38 38) u102 102),Z1825,Z1825⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z2509 57),(R Z7799 u108 108),(R u7 Z344 7)⟩,⟨(R u7 Z725 7),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1429 84),Z3756,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z1897 u5 5) u45 45),(R Z6808 u28 28),(R (R Z1897 u5 5) u45 45),(R (R Z1897 u5 5) u45 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2030,(R Z7238 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z428 65),(R u116 (R u84 Z2701 84) 116),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z917,Z3380,Z917,Z917⟩,⟨(R u65 Z1698 65),Z3861,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z2196,(R Z7568 u28 28),(R (R Z162 u3 3) u20 20)⟩,⟨(R Z545 u67 67),(R u63 Z2843 63),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),Z3505,(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R Z1788 u3 3),Z4870,(R Z1788 u3 3),(R Z1788 u3 3)⟩⟩,⟨⟨(R u71 Z322 71),(R u109 Z2336 109),(R Z7733 u28 28),(R u71 Z322 71)⟩,⟨(R Z597 u108 108),(R u57 Z3020 57),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z3651,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z1833,Z5676,Z1833,Z1833⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z2581 u52 52) u54 54) u58 58),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z742 71),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1487 93),Z3776,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u7 Z1986 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2055 u48 48),(R (R Z7253 u28 28) u108 108),(R u1 Z41 1)⟩,⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R u116 (R u84 Z2708 84) 116),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z3390,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u65 Z1704 65),Z3875,(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R (R Z166 u3 3) u20 20),Z2233,(R Z7590 u28 28),(R (R Z166 u3 3) u20 20)⟩,⟨Z553,Z2888,Z553,Z553⟩,⟨(R u7 Z1139 7),Z3564,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1815 u67 67),(R (R Z4960 u14 14) u78 78),(R Z1815 u67 67),(R Z1815 u67 67)⟩⟩,⟨⟨Z334,Z2401,(R Z7743 u28 28),Z334⟩,⟨(R u7 Z710 7),(R u121 Z3048 121),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z3689,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u116 Z1850 116),(R (R Z5720 u38 38) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2611 u118 118) u122 122),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z780 u14 14) u48 48),Z3328,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u93 Z1590 93),Z3783,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u7 Z1995 7),Z6864,(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z2012 71),(R (R Z6997 u28 28) u108 108),(R u1 Z16 1)⟩,⟨(R u1 Z398 1),(R u116 Z2642 116),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z845 65),Z3353,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z3828,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u65 Z64 65),(R u46 (R u42 Z2141 42) 46),(R (R Z7449 u28 28) u108 108),(R u65 Z64 65)⟩,⟨(R Z514 u3 3),Z2761,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u84 Z1017 84),Z3441,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1761 u102 102),(R (R Z4749 u14 14) u78 78),(R Z1761 u102 102),(R Z1761 u102 102)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R u42 Z2245 42),(R Z7596 u28 28),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨Z564,(R u57 Z2947 57),Z564,Z564⟩,⟨(R u71 Z1163 71),Z3615,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1820,(R (R (R (R Z5009 u14 14) u38 38) u78 78) u102 102),Z1820,Z1820⟩⟩,⟨⟨(R u7 Z340 7),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R (R Z7763 u28 28) u108 108),(R u7 Z340 7)⟩,⟨(R u7 Z720 7),(R (R (R Z3092 u52 52) u58 58) u64 64),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1391,Z3729,Z1391,Z1391⟩,⟨(R Z1866 u108 108),Z6749,(R Z1866 u108 108),(R Z1866 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z2021 71),(R (R Z7133 u28 28) u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z422 65),Z2651,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z894 84),Z3373,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1672 1),Z3858,(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u65 Z69 65),(R (R u42 Z2160 42) u58 58),(R Z7526 u28 28),(R u65 Z69 65)⟩,⟨(R Z540 u67 67),(R u63 Z2830 63),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u22 Z1079 22),Z3475,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1768,Z4847,Z1768,Z1768⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u42 Z2258 42),(R Z7692 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z583,(R u121 Z2963 121),Z583,Z583⟩,⟨(R u32 (R u22 Z1197 22) 32),Z3644,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z1827,(R (R Z5459 u38 38) u102 102),Z1827,Z1827⟩⟩,⟨⟨(R u71 Z361 71),(R u57 Z2518 57),(R Z7808 u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z733 71),(R (R (R Z3120 u108 108) u122 122) u128 128),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1430,Z3757,Z1430,Z1430⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z6840 u28 28),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2052 u38 38) u48 48),(R Z7248 u28 28),(R u1 Z38 1)⟩,⟨(R u42 (R u26 Z456 26) 42),(R u116 Z2704 116),(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨(R (R Z938 u3 3) u20 20),Z3382,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u65 Z1700 65),Z3862,(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R Z163 u3 3),Z2198,(R Z7578 u28 28),(R Z163 u3 3)⟩,⟨Z546,Z2874,Z546,Z546⟩,⟨Z1129,Z3506,Z1129,Z1129⟩,⟨(R Z1790 u3 3),Z4874,(R Z1790 u3 3),(R Z1790 u3 3)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z7734 u28 28),(R u71 Z331 71)⟩,⟨(R Z598 u108 108),(R u63 (R u57 Z3029 57) 63),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z3661,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z1836,Z5677,Z1836,Z1836⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z2582 u52 52) u54 54) u58 58),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z748 71),Z3319,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1490 93),Z3778,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u7 Z1987 7),Z6856,(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2079 u102 102),(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z490 u90 90) u106 106),(R u116 (R u84 Z2710 84) 116),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z3422,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1715,Z3880,Z1715,Z1715⟩⟩,⟨⟨(R u84 Z181 84),(R Z2236 u108 108),(R Z7591 u28 28),(R u84 Z181 84)⟩,⟨Z555,(R (R (R Z2899 u52 52) u54 54) u64 64),Z555,Z555⟩,⟨(R u7 Z1143 7),Z3566,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1816 u67 67),(R (R (R (R Z4991 u14 14) u38 38) u78 78) u102 102),(R Z1816 u67 67),(R Z1816 u67 67)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z2423 u45 45) u48 48),(R (R Z7744 u28 28) u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z713 7),(R u121 Z3058 121),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3690,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u116 Z1854 116),(R (R Z5722 u38 38) u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩⟩,⟨⟨(R u71 Z369 71),Z2613,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u112 Z791 112),Z3335,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u93 Z1591 93),Z3784,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u7 Z1996 7),(R Z6865 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u71 Z2013 71),(R Z7097 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u65 Z415 65),(R u116 Z2644 116),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z847 65),Z3355,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z3829,Z1659,Z1659⟩⟩,⟨⟨(R u65 Z65 65),(R u46 (R u42 Z2143 42) 46),(R Z7491 u28 28),(R u65 Z65 65)⟩,⟨(R Z515 u3 3),(R (R Z2767 u118 118) u125 125),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1023,Z3470,Z1023,Z1023⟩,⟨(R Z1762 u106 106),Z4807,(R Z1762 u106 106),(R Z1762 u106 106)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u42 Z2246 42),(R (R Z7648 u28 28) u108 108),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨Z573,(R u121 Z2956 121),Z573,Z573⟩,⟨(R u71 Z1165 71),Z3619,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1822,(R (R (R (R Z5010 u14 14) u38 38) u78 78) u102 102),Z1822,Z1822⟩⟩,⟨⟨(R u7 Z341 7),(R (R u112 (R (R Z2503 u108 108) u110 110) 112) u128 128),(R (R Z7765 u28 28) u108 108),(R u7 Z341 7)⟩,⟨(R u7 Z722 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1393,Z3732,Z1393,Z1393⟩,⟨Z1871,(R Z6754 u28 28),Z1871,Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z2022 71),(R Z7192 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z424 65),Z2656,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z906 84),Z3375,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1689 65),Z3859,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u65 Z70 65),Z2189,(R (R Z7527 u28 28) u108 108),(R u65 Z70 65)⟩,⟨(R Z541 u67 67),(R u63 Z2834 63),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u22 Z1082 22),Z3498,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1773,(R (R Z4853 u38 38) u102 102),Z1773,Z1773⟩⟩,⟨⟨(R u71 Z320 71),Z2262,(R (R Z7693 u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R Z594 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1232 u86 86) u96 96),Z3645,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z1829,(R (R Z5461 u38 38) u102 102),Z1829,Z1829⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z2535 121),(R Z7814 u108 108),(R u71 Z362 71)⟩,⟨(R u71 Z736 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1440 84),Z3763,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u7 Z1981 7),(R Z6841 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2053 u38 38),(R Z7249 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z487 u78 78) u90 90),(R u116 (R u84 Z2705 84) 116),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z940 u3 3) u20 20),Z3385,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u65 Z1701 65),Z3866,(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z2207,(R Z7588 u28 28),(R (R Z164 u3 3) u20 20)⟩,⟨Z550,(R Z2876 u127 127),Z550,Z550⟩,⟨(R u7 Z1132 7),Z3530,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1813 u67 67),Z4889,(R Z1813 u67 67),(R Z1813 u67 67)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z7737 u28 28) u108 108),(R u71 Z332 71)⟩,⟨(R (R (R Z625 u5 5) u29 29) u45 45),(R u63 (R u57 Z3031 57) 63),(R (R (R Z625 u5 5) u29 29) u45 45),(R (R (R Z625 u5 5) u29 29) u45 45)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z3663,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u116 Z1847 116),Z5678,(R u116 Z1847 116),(R u116 Z1847 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z2586 u52 52) u54 54) u58 58),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z749 71),Z3323,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,Z3780,Z1553,Z1553⟩,⟨(R u7 Z1990 7),Z6858,(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 (R u109 Z2121 109) 121),(R Z7413 u28 28),(R u1 Z43 1)⟩,⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R u116 (R u84 Z2712 84) 116),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z3424,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u42 Z1726 42),Z3881,(R u42 Z1726 42),(R u42 Z1726 42)⟩⟩,⟨⟨(R u84 Z187 84),(R Z2239 u108 108),(R Z7592 u28 28),(R u84 Z187 84)⟩,⟨Z557,(R (R (R Z2900 u52 52) u54 54) u64 64),Z557,Z557⟩,⟨(R u7 Z1146 7),Z3568,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1817 u67 67),(R (R (R (R Z5006 u14 14) u38 38) u78 78) u102 102),(R Z1817 u67 67),(R Z1817 u67 67)⟩⟩,⟨⟨(R u7 Z336 7),(R u112 (R u109 Z2428 109) 112),(R (R Z7750 u28 28) u108 108),(R u7 Z336 7)⟩,⟨(R u7 Z714 7),(R u121 Z3059 121),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1358,Z3691,Z1358,Z1358⟩,⟨(R u116 Z1856 116),Z5804,(R u116 Z1856 116),(R u116 Z1856 116)⟩⟩,⟨⟨(R u71 Z370 71),Z2632,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z805 u78 78) u96 96),Z3341,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1604 u96 96) u127 127),Z3789,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u7 Z1997 7),(R Z6874 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10622 ok10622)
