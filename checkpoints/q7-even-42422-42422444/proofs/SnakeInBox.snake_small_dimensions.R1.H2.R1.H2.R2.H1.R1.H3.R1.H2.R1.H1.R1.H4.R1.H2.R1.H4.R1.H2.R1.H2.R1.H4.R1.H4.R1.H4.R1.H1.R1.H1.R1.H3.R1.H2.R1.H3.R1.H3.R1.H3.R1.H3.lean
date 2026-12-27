import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s13166 : Store4 := (node (node (node (node (node (lf 155653) (lf 46734412161093) (lf 3244303) (lf 918844280247222316)) (node (lf 2214731785) (lf 1728595) (lf 3252619) (lf 1026943867054456896)) (node (lf 2214846491) (lf 14967070935) (lf 1026919680147488820) (lf 74774173515784)) (node (lf 6863008549520194945170) (lf 2007219) (lf 1008922873824018516) (lf 1507432))) (node (node (lf 7158066364012550996100) (lf 8412670170696942895236) (lf 3309863) (lf 1117009263874179116)) (node (lf 14295408787) (lf 121510330671253) (lf 810731505138958360) (lf 8412697194487219961932)) (node (lf 1318945) (lf 6913024067) (lf 1026920779927552054) (lf 7453376395475658784780)) (node (lf 11437512780695877238806) (lf 7986798679) (lf 1117012562409111563) (lf 11437512780695877238806))) (node (node (lf 188423) (lf 110514207752328) (lf 3408193) (lf 8412697181293080428596)) (node (lf 7896026205551489900678) (lf 1108003719927611542) (lf 1116976279532273688) (lf 8412724223781565628506)) (node (lf 29140078338053) (lf 134155788370084) (lf 109960223064128) (lf 12349259798)) (node (lf 1414164371814629402) (lf 25233924214) (lf 7527082313574408159256) (lf 1414164371814629402))) (node (node (lf 1155211) (lf 6375989319) (lf 3440987) (lf 9150566945342316298294)) (node (lf 12550627475) (lf 14832853205) (lf 126450682658827) (lf 7305658325498614562824)) (node (lf 3020201997) (lf 66527500738633) (lf 1008916276754251848) (lf 108862389141536)) (node (lf 12819325111) (lf 3227907) (lf 918833285130780716) (lf 12819325111)))) (node (node (node (lf 1106053) (lf 125907571876035) (lf 3162391) (lf 1008916274136809516)) (node (lf 10134659219) (lf 5839151171) (lf 3449251) (lf 9150503904843137646664)) (node (lf 2080595991) (lf 8265145767599913156766) (lf 1116991672695062580) (lf 7305604284502109274124)) (node (lf 169328347856916) (lf 1859795) (lf 1035944469373550603) (lf 122058944790596))) (node (node (lf 1409392645) (lf 56630151028807) (lf 3424565) (lf 1026943867054456876)) (node (lf 117110136316053) (lf 9003002017000365523092) (lf 83567178874891) (lf 9150611993433217990732)) (node (lf 10805829785) (lf 15369789603) (lf 102263641604154) (lf 82473304375316)) (node (lf 9076653869361651826838) (lf 16712130791) (lf 1035953265466703883) (lf 9076653869361651826838))) (node (node (lf 1368199) (lf 13893198019) (lf 3547567) (lf 963870381587300406)) (node (lf 18143619768329) (lf 52232909840411) (lf 9060220972) (lf 9150621013826612281444)) (node (lf 12148056197) (lf 61029942616103) (lf 116553870213131) (lf 8191246163922941165590)) (node (lf 105016045559963) (lf 136905708437688) (lf 8412535036313332006936) (lf 105016045559963))) (node (node (lf 9887652990688889487364) (lf 1695943) (lf 3408225) (lf 8043681238323460374586)) (node (lf 12684894363) (lf 1843421) (lf 819754091852234763) (lf 93467615510536)) (node (lf 7449468967) (lf 15168258218) (lf 1117002667811340360) (lf 108862657576996)) (node (lf 21475369022) (lf 3514795) (lf 900819985864507436) (lf 21475369022)))) (node (node (node (lf 1597573) (lf 125908377215173) (lf 3293463) (lf 954875276826345516)) (node (lf 14161240211) (lf 14295916691) (lf 3187075) (lf 8412697192288196706376)) (node (lf 12819112095) (lf 193520556818464) (lf 100059853537291) (lf 7305658327697637818380)) (node (lf 9002857885867424759972) (lf 2040053) (lf 1008923973335646294) (lf 13288407110))) (node (node (lf 10000375941) (lf 8486466157489772093574) (lf 3424567) (lf 8412553066105004310580)) (node (lf 117110136283269) (lf 12618104422856248672326) (lf 954846692946640920) (lf 8412697198885266473044)) (node (lf 2885984291) (lf 1876069) (lf 954865381221548043) (lf 108861583835156)) (node (lf 12416639129) (lf 2023639) (lf 1117019160485757030) (lf 12416639129))) (node (node (lf 9740205143286557491204) (lf 13758980293) (lf 3424597) (lf 8412634131997808754742)) (node (lf 720660063086346376) (lf 122610379350219) (lf 112159246352428) (lf 16443293766)) (node (lf 30239724199971) (lf 61029808136231) (lf 119852807749643) (lf 93468823470106)) (node (lf 855787295844155546) (lf 16376365244) (lf 9150422813661565763608) (lf 855787295844155546))) (node (node (lf 647179) (lf 14966972615) (lf 3539297) (lf 8412697184591615311930)) (node (lf 12684894357) (lf 1826911) (lf 98960341893131) (lf 107761266884616)) (node (lf 3959873587) (lf 201218077605934) (lf 1008918475777507404) (lf 108862791794726)) (node (lf 5033746499) (lf 3211529) (lf 900822184887795756) (lf 5033746499)))) (node (node (node (lf 1204363) (lf 125907840311429) (lf 3277083) (lf 1035940071326973996)) (node (lf 46732801122309) (lf 1744981) (lf 83571943604235) (lf 8412670172889455689804)) (node (lf 14966579355) (lf 15101304993) (lf 963870384875814966) (lf 765688909849247756)) (node (lf 1499191) (lf 2023543) (lf 1008926169741606923) (lf 901224))) (node (node (lf 13221666949) (lf 40136939708425) (lf 3440955) (lf 9150485879449511854132)) (node (lf 84023517438318590189256710) (lf 122609976533143) (lf 981868287690473483) (lf 8412697199984778100822)) (node (lf 12013887651) (lf 7047258181) (lf 1026922976333217803) (lf 87970996813846)) (node (lf 16711622809) (lf 16577650871) (lf 900803493190008856) (lf 16711622809))) (node (node (lf 106507) (lf 14832738445) (lf 3424599) (lf 8412679167994082541622)) (node (lf 10404224882845061103626) (lf 999920078253867162) (lf 119852807585803) (lf 82472499068936)) (node (lf 1515685) (lf 135255433986214) (lf 136347495432203) (lf 91270202834976)) (node (lf 1548469) (lf 16510599358) (lf 8412634115505134338072) (lf 1548469))) (node (node (lf 1695879) (lf 1679561) (lf 3359091) (lf 1026932871938015296)) (node (lf 990895282853200020) (lf 15101321435) (lf 954862086109429812) (lf 111059801817096)) (node (lf 12148170899) (lf 1666396739890462770) (lf 1117004865827602443) (lf 12752191550)) (node (lf 13624729795) (lf 3178765) (lf 109955995140140) (lf 13624729795))))) (node (node (node (node (lf 286725) (lf 55530505183301) (lf 3260687) (lf 954873077803057196)) (node (lf 1543675923) (lf 5839167571) (lf 3375481) (lf 1035953265466703936)) (node (lf 2214846487) (lf 14967070927) (lf 1026919677798285323) (lf 81373255860236)) (node (lf 1482805) (lf 2023651) (lf 1026937272333533268) (lf 108864402407486))) (node (node (lf 872488965) (lf 8412670172896167501956) (lf 3391789) (lf 1026940568519524396)) (node (lf 117110136283283) (lf 1098999269653364932) (lf 819738704125280280) (lf 9150566957436944203852)) (node (lf 53330676293657) (lf 6913024035) (lf 1035927978913873974) (lf 108861046964236)) (node (lf 7010591510958326464662) (lf 7986798647) (lf 1035951068658057312) (lf 7010591510958326464662))) (node (node (lf 319495) (lf 1663051) (lf 3440961) (lf 8486484157588052852788)) (node (lf 1253401) (lf 1108007568553853078) (lf 98959536521227) (lf 8486529214475047567450)) (node (lf 55528894341157) (lf 1099004218327990436) (lf 112159246352448) (lf 7305766419586253045782)) (node (lf 1414164371814563866) (lf 25233924200) (lf 8412526029114077249560) (lf 1414164371814563866))) (node (node (lf 1269899) (lf 7449731143) (lf 3490139) (lf 9150593966940080570422)) (node (lf 14698111123) (lf 1810651) (lf 136348502523948) (lf 91268592222216)) (node (lf 1351104630041640972) (lf 1851594) (lf 1026930675263766600) (lf 122056528871456)) (node (lf 12819325087) (lf 3260675) (lf 954862082686615596) (lf 12819325087)))) (node (node (node (lf 1138821) (lf 117111747289283) (lf 3211543) (lf 1026930672914726956)) (node (lf 10403094675) (lf 14430150867) (lf 3473785) (lf 8412670170690432434248)) (node (lf 4228112407) (lf 1843297) (lf 1116991671687872523) (lf 7453178237092054122508)) (node (lf 169328347742228) (lf 1859763) (lf 1117009264881107028) (lf 13154189380))) (node (node (lf 4630683653) (lf 56630687899719) (lf 3506485) (lf 1117018059967332396)) (node (lf 12147925125) (lf 1098999269653250196) (lf 900803497418096664) (lf 9150621000632472748108)) (node (lf 15100813465) (lf 1892579) (lf 102258876825611) (lf 87970862596116)) (node (lf 9076653868811560468630) (lf 16712130775) (lf 1117018059967332359) (lf 9076653868811560468630))) (node (node (lf 1630343) (lf 14698537163) (lf 3457353) (lf 1026920777310011446)) (node (lf 18143619751945) (lf 1558297154224275530) (lf 4295327755) (lf 16442785800)) (node (lf 15369412773) (lf 57731273252903) (lf 117656804573248) (lf 891795196571336726)) (node (lf 103916399583387) (lf 2007261) (lf 837753097870065688) (lf 103916399583387))) (node (node (lf 9887797105876965343236) (lf 1827023) (lf 3440993) (lf 8412616119798322495546)) (node (lf 12684845197) (lf 14832804045) (lf 837768495797583924) (lf 891813890416492552)) (node (lf 1466419) (lf 827469) (lf 954875280248963148) (lf 11006705700)) (node (lf 175926223028256) (lf 3547567) (lf 918834384642424876) (lf 175926223028256)))) (node (node (node (lf 1204359) (lf 125907571875973) (lf 3326231) (lf 963882476215304236)) (node (lf 1220629) (lf 14698602707) (lf 3219847) (lf 8412724213885960978504)) (node (lf 14966595743) (lf 23623114784) (lf 900819990092513334) (lf 828755799320117260)) (node (lf 9002857885867424759956) (lf 2007269) (lf 1026938371845161046) (lf 13288456262))) (node (node (lf 11074117765) (lf 8486466157489704943750) (lf 3522871) (lf 1026919677798383668)) (node (lf 7822230218758660702340) (lf 12618104422856248672278) (lf 954846689523597323) (lf 9150566961834990714964)) (node (lf 2886000675) (lf 7047258211) (lf 963872583899070522) (lf 9932963860)) (node (lf 16711622839) (lf 2023607) (lf 1117019160754192486) (lf 16711622839))) (node (node (lf 13490135177) (lf 13758980237) (lf 3490133) (lf 9150503894947532996662)) (node (lf 828746454143238280) (lf 122610245066955) (lf 112155286667275) (lf 2007144)) (node (lf 10846928735012479320070) (lf 135255434215590) (lf 125353386082368) (lf 108861986488346)) (node (lf 846779546229620890) (lf 16577716415) (lf 1026904284635594776) (lf 846779546229620890))) (node (node (lf 81605370723245044590002182) (lf 1695949) (lf 3285391) (lf 8486529196882861523002)) (node (lf 14832378005) (lf 53332690034775) (lf 900818890580885556) (lf 108860778528776)) (node (lf 12282405043) (lf 974931) (lf 1026932871938015243) (lf 122056931524646)) (node (lf 6644392003) (lf 3227913) (lf 918836583665713196) (lf 6644392003)))) (node (node (node (lf 1335443) (lf 8412670172896167502018) (lf 3244321) (lf 1117004865827602476)) (node (lf 10182981044251920580612) (lf 186922681647172) (lf 102263641554955) (lf 9150539935839179931724)) (node (lf 12819095703) (lf 123709958095008) (lf 963870381587218443) (lf 909828289194442764)) (node (lf 30239992635415) (lf 8121147495) (lf 1026940568519524363) (lf 30239992635415))) (node (node (lf 13221798021) (lf 57729259986953) (lf 3506491) (lf 9150503893848021368884)) (node (lf 6715326495144419672198) (lf 1108007568553951430) (lf 1026904286984699928) (lf 9150566962934502342742)) (node (lf 15235113123) (lf 7047258149) (lf 1035930175722176523) (lf 91269531746326)) (node (lf 1116994424628740248) (lf 2039929) (lf 918817891967926296) (lf 1116994424628740248))) (node (node (lf 221195) (lf 990904631520952460) (lf 3490135) (lf 8486466144289054965814)) (node (lf 10404368998033136959498) (lf 999920078253801626) (lf 123154362794028) (lf 84671522357256)) (node (lf 1400875) (lf 1108012517094375590) (lf 918844284206678088) (lf 891813892027105312)) (node (lf 1564735) (lf 1818814) (lf 9150503878454858579992) (lf 1564735))) (node (node (lf 113260301992070) (lf 1843405) (lf 3391859) (lf 1026937269984591936)) (node (lf 990895282853200012) (lf 15101321431) (lf 963869285364187188) (lf 122054918258696)) (node (lf 12550856883) (lf 2023669) (lf 963886877550231636) (lf 13154844740)) (node (lf 14161633475) (lf 3195149) (lf 112155286831148) (lf 14161633475))))) (node (node (node (node (lf 286739) (lf 55531042054213) (lf 3293455) (lf 963880277192015916)) (node (lf 1812111379) (lf 6107603027) (lf 3408249) (lf 8043699260418551283784)) (node (lf 4228128799) (lf 14967070879) (lf 1035926879402246196) (lf 6272568601973985820684)) (node (lf 29140480991253) (lf 2023635) (lf 1026937269984591883) (lf 108864805060676))) (node (node (lf 1409359877) (lf 47833655337027) (lf 3375413) (lf 1035947767908483116)) (node (lf 12147957909) (lf 1098999269653364884) (lf 837753102634795032) (lf 8412724216084984234060)) (node (lf 53330676293649) (lf 1876195) (lf 1116992772206690358) (lf 891789699013197836)) (node (lf 9076653869361651925158) (lf 7986667575) (lf 1117015861950873696) (lf 9076653869361651925158))) (node (node (lf 1122439) (lf 13758980291) (lf 3506497) (lf 9150611980239078457396)) (node (lf 18143619768341) (lf 9076798001593970114710) (lf 100059182366731) (lf 9150612001129799385178)) (node (lf 12148056227) (lf 134155788124324) (lf 112155286831115) (lf 7305793441184017317910)) (node (lf 1414162721943142426) (lf 16712122612) (lf 9150395792063801491480) (lf 1414162721943142426))) (node (node (lf 1400971) (lf 7449862223) (lf 3318163) (lf 8486529194683838267446)) (node (lf 14698373275) (lf 15101305045) (lf 136347495268363) (lf 747672311913824264)) (node (lf 3154468903) (lf 1851562) (lf 1026930675532202056) (lf 10738270240)) (node (lf 12819292319) (lf 3318163) (lf 981883680853491756) (lf 12819292319)))) (node (node (node (lf 1204357) (lf 125907840311491) (lf 3227927) (lf 1035937872303685676)) (node (lf 10403111059) (lf 14698586323) (lf 3506553) (lf 9150539933640156676168)) (node (lf 6375596055) (lf 23623114846) (lf 837769595309211702) (lf 6272613637970259607564)) (node (lf 103916265447573) (lf 1728691) (lf 1117009263874179083) (lf 111063962566726))) (node (node (lf 10000343173) (lf 7896134315035445444742) (lf 3522869) (lf 1117019159478976556)) (node (lf 14295408773) (lf 1761367) (lf 918817895927611416) (lf 8412679184486756958292)) (node (lf 123156108132504) (lf 1859779) (lf 900822184887795723) (lf 7453250299084138692628)) (node (lf 12416639157) (lf 16712130743) (lf 1117018060974129252) (lf 12416639157))) (node (node (lf 9739988966106397196292) (lf 8043708269824413548682) (lf 3375445) (lf 8412616117599299239990)) (node (lf 101715631349909) (lf 1558297154224275482) (lf 109960223064108) (lf 1103490770423824406)) (node (lf 15369281669) (lf 61029808365607) (lf 117653516058635) (lf 122055857782806)) (node (lf 105015911211163) (lf 2007229) (lf 7896044216647034552344) (lf 105015911211163))) (node (node (lf 112159649513604) (lf 13893198023) (lf 3490145) (lf 8412670162993851039802)) (node (lf 14832328845) (lf 1810645) (lf 837768490630152203) (lf 12349145096)) (node (lf 3691421747) (lf 827437) (lf 954875276826345483) (lf 12349390886)) (node (lf 175926223028256) (lf 3383707) (lf 981884780365135916) (lf 175926223028256)))) (node (node (node (lf 1335431) (lf 125908377247941) (lf 3162395) (lf 981896874993221676)) (node (lf 46732801122323) (lf 14430134467) (lf 3416479) (lf 9150611991234194735176)) (node (lf 10671579287) (lf 15101321437) (lf 954863185621057590) (lf 7305676342096147333132)) (node (lf 9002857884217955877012) (lf 2007253) (lf 1035945571099918422) (lf 13556842570))) (node (node (lf 13221601413) (lf 1646665) (lf 3359035) (lf 8043681235024925491252)) (node (lf 47832447000599) (lf 12618104419007622332438) (lf 963853892201398296) (lf 8412724220483030745172)) (node (lf 11476967587) (lf 6778806341) (lf 963872580610506763) (lf 7305604289999667413014)) (node (lf 12416622745) (lf 16577781975) (lf 810731499300421656) (lf 12416622745))) (node (node (lf 900803497552822404) (lf 112713566560397) (lf 3539285) (lf 8412670160794827784246)) (node (lf 828750302635278472) (lf 122610245066907) (lf 116557292929068) (lf 76974940848136)) (node (lf 10847144907794593103878) (lf 127008761233574) (lf 125351036977163) (lf 111061009776666)) (node (lf 12685107381) (lf 2015454) (lf 7527172385566955733016) (lf 12685107381))) (node (node (lf 1302667) (lf 1695945) (lf 3309935) (lf 9150620990736868098106)) (node (lf 846764701211852940) (lf 53332690001999) (lf 918833289090400308) (lf 891787499989942280)) (node (lf 12550840499) (lf 974899) (lf 1035940071326973963) (lf 11140923430)) (node (lf 13356277955) (lf 3260681) (lf 954865381221548076) (lf 13356277955)))) (node (node (node (lf 1597587) (lf 7822338331541218279556) (lf 3277089) (lf 1008922871206674476)) (node (lf 99516071190675) (lf 186922681647124) (lf 83565836697611) (lf 8043744298613848326220)) (node (lf 14966579351) (lf 1859683) (lf 981884783385329718) (lf 12349177868)) (node (lf 34638307581975) (lf 8121147479) (lf 1035947767908483083) (lf 34638307581975))) (node (node (lf 1105927) (lf 57729259970569) (lf 3350935) (lf 9150539922645040398388)) (node (lf 7895918115861830975622) (lf 999917328870719638) (lf 1026904284635267083) (lf 8412724221582542372950)) (node (lf 1351717) (lf 6778560549) (lf 1116994971229945914) (lf 855785094336987158)) (node (lf 1531963) (lf 206716307161192) (lf 1026904284635430936) (lf 1531963))) (node (node (lf 352267) (lf 5302214727) (lf 3359067) (lf 9150548930943806783542)) (node (lf 12550660251) (lf 990912328639266970) (lf 125351036813323) (lf 87970057289736)) (node (lf 12550758563) (lf 66527500755045) (lf 954873081225707592) (lf 12349341728)) (node (lf 35738356244535) (lf 3162371) (lf 9150611964845915668504) (lf 35738356244535))) (node (node (lf 1140957193) (lf 1843401) (lf 3424627) (lf 1026938369496236096)) (node (lf 990895282450497676) (lf 15101321423) (lf 981883683873701940) (lf 9127657480)) (node (lf 12550824099) (lf 2007267) (lf 963886874261880843) (lf 13289062470)) (node (lf 15235375299) (lf 3244301) (lf 116553870213164) (lf 15235375299))))) (node (node (node (node (lf 77978150488493595035746308) (lf 55531042086981) (lf 3227925) (lf 981894675969933356)) (node (lf 1812127763) (lf 6107619411) (lf 3424633) (lf 8412634141893413404744)) (node (lf 6375612447) (lf 14967038159) (lf 1035926877187244043) (lf 7305586270103599759372)) (node (lf 169328347856932) (lf 2023603) (lf 1035944471588290644) (lf 891820485741428804))) (node (node (lf 2483101701) (lf 47834058006599) (lf 3391797) (lf 1117012562409111596)) (node (lf 14295441557) (lf 1098995421161226388) (lf 83571943931928) (lf 9150593979034708475980)) (node (lf 10625756950164884619280) (lf 15369789635) (lf 1116992771199516683) (lf 9396092940)) (node (lf 9076626847213796245654) (lf 2040055) (lf 1035953267681312868) (lf 9076626847213796245654))) (node (node (lf 1237127) (lf 14698520779) (lf 3522881) (lf 8412553067204515938358)) (node (lf 13745439023113) (lf 1794139) (lf 102258474057739) (lf 9150612004428334268512)) (node (lf 15369281699) (lf 61029942616135) (lf 116557292929088) (lf 108861718052886)) (node (lf 105016045559979) (lf 136905708437688) (lf 6863008534118911098904) (lf 105016045559979))) (node (node (lf 1663115) (lf 1695947) (lf 3342687) (lf 9150611981338590085174)) (node (lf 8043618172539877081226) (lf 15101305037) (lf 819754097288069172) (lf 747672312316477448)) (node (lf 4228243495) (lf 1654954) (lf 1035937874518523976) (lf 7453250307880231714852)) (node (lf 105015844192414) (lf 3449251) (lf 1116991671687872556) (lf 105015844192414)))) (node (node (node (lf 1335429) (lf 117111747322053) (lf 3277079) (lf 1117002666804314156)) (node (lf 12013756563) (lf 14295916739) (lf 3539321) (lf 8412679177889687191624)) (node (lf 10805829783) (lf 193520556818464) (lf 100064618348598) (lf 6272631652368769122316)) (node (lf 103915996881045) (lf 1108019663920054450) (lf 981902375571374166) (lf 122059079008326))) (node (node (lf 11074084997) (lf 8486430125394151096454) (lf 3359031) (lf 8412535051706494795828)) (node (lf 14295670933) (lf 52232641372183) (lf 918817891967762443) (lf 9150548947436481200212)) (node (lf 2617548835) (lf 1859747) (lf 918836583665713163) (lf 12349243412)) (node (lf 101717107974297) (lf 2023655) (lf 1117018059967332363) (lf 101717107974297))) (node (node (lf 79791760533807327459983364) (lf 1679437) (lf 3391829) (lf 9150485880549023481910)) (node (lf 6789122479188201341064) (lf 1558295504352788506) (lf 109960491499564) (lf 16443277380)) (node (lf 1026919682161262724) (lf 56631493189671) (lf 119855827861568) (lf 10067181590)) (node (lf 855787295844221082) (lf 1810621) (lf 8412553050711841521688) (lf 855787295844221082))) (node (node (lf 385035) (lf 14966972619) (lf 3514795) (lf 8412679170193105797178)) (node (lf 10805747853) (lf 1810637) (lf 98965106720820) (lf 104462731952136)) (node (lf 3959857203) (lf 630829) (lf 963882479503720524) (lf 7305793449980110340134)) (node (lf 21475368992) (lf 3178761) (lf 1026920777309929516) (lf 21475368992)))) (node (node (node (lf 1597575) (lf 117111747289221) (lf 3244315) (lf 1008918473160097836)) (node (lf 46732801155093) (lf 14698569875) (lf 3383707) (lf 8265096220299510841420)) (node (lf 12819095707) (lf 15101321377) (lf 954863182198259723) (lf 7453250294686092181516)) (node (lf 9002857885867424645268) (lf 2007221) (lf 1117010364392734806) (lf 14899019870))) (node (node (lf 11074183301) (lf 57729259987013) (lf 3391803) (lf 8412616116499787612212)) (node (lf 84022336846697872777953286) (lf 122609976631495) (lf 981868290710913048) (lf 9150611997831264501844)) (node (lf 11476983971) (lf 6778806309) (lf 981886979388424203) (lf 828750302432985110)) (node (lf 16711622837) (lf 16577781943) (lf 837753097467297816) (lf 16711622837))) (node (node (lf 1138699) (lf 13758931085) (lf 3359063) (lf 9150539923744552026166)) (node (lf 1269787) (lf 122610245001371) (lf 116553870049291) (lf 81372987424776)) (node (lf 1035927981061849222) (lf 1108012517094375590) (lf 136348502523968) (lf 828753601639006240)) (node (lf 1548475) (lf 2015422) (lf 8412616101106624823320) (lf 1548475))) (node (node (lf 1302663) (lf 1843407) (lf 3482023) (lf 1026930672914726976)) (node (lf 990879889287708812) (lf 12913153249393488019486) (lf 918833285130780683) (lf 891787500392595464)) (node (lf 12148170915) (lf 679987) (lf 1117004866834595916) (lf 891817192172601406)) (node (lf 13624713411) (lf 3293449) (lf 981886979388424236) (lf 13624713411)))) (node (node (node (lf 1597603) (lf 8412634141899923931268) (lf 3162407) (lf 1026937269984591916)) (node (lf 12147925139) (lf 186922681532436) (lf 810731504870522904) (lf 9150548943038434689100)) (node (lf 14966841503) (lf 6913040483) (lf 1026920777309929483) (lf 7305793435686459179020)) (node (lf 11437512784544503578646) (lf 8121147447) (lf 1117012563415990362) (lf 11437512784544503578646))) (node (node (lf 73735) (lf 1477237857281687620) (lf 3375425) (lf 8412679166894570913844)) (node (lf 7896026202252887867526) (lf 1108007568553951382) (lf 1035911486239457304) (lf 9150611998930776129622)) (node (lf 29140078338083) (lf 134155788370116) (lf 1116994970222805003) (lf 891813891356016662)) (node (lf 1414164371814629418) (lf 206716307161192) (lf 1116976278525018136) (lf 1414164371814629418))) (node (node (lf 614411) (lf 6375989323) (lf 3391835) (lf 8412697182392592056374)) (node (lf 14698143899) (lf 15101305051) (lf 126452897726508) (lf 90169080578056)) (node (lf 102266058326154) (lf 66527500755017) (lf 963880280480464968) (lf 101165808025632)) (node (lf 35738356244527) (lf 3195139) (lf 900818886352863276) (lf 35738356244527))) (node (node (lf 2214731789) (lf 123159128408264) (lf 3506547) (lf 1026940568519524416)) (node (lf 990895282853150860) (lf 15101321375) (lf 981883680853491723) (lf 9127706632)) (node (lf 12550824083) (lf 2007251) (lf 981901273039798283) (lf 14899675230)) (node (lf 1613893) (lf 3162383) (lf 119852807749676) (lf 1613893))))))
set_option maxRecDepth 524288 in
private def p13166 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20ce09c813b071d097e02f825f00e504463b087830222079a418c02f00a920be1b6862c905b0d7c3cc877506a21e42413c047104d20ae1ff807b00c6074a414c4970f41209e02582bc90070fcc1fe411d823a00fa047c08f0865036608480d910060102111c26d044520960b9882383b2064a410c117039a079a1dec30d08d211ac2278487053e0a7411b83730779207e2148442903b0a0c14e481b814a064a40cc2e507a1205e17282a2844707e4117421b84360044111481587220f42409c1f70439204609e8490901f0b8414682a4901b05d40e9480b851a0aa2404c1ff08f5201e07280fc87730ee4162480585160a923ffc439085210fa3fec32506c51fae17187ea8fef11a418647eb81ca0b623ecc2ed054516a602d805f08fe0a143ec84608b3b11a4235844f090e0a741b983c08b13048c189432786520c9c010457582420c4a29dc39307a1141e1c283d489c30e741e084978ffa07aa24ac0a7054907160e282ef0aea0dbc270446383b607aa21dc37d06c507160e2853b03ae0f441c9843a838b071421dc5a906da13820e2c4950b12016c02f805d07260f440ec850709c205bc1b781c50aea10ec192846306c611fc123859c892b0e541e881d709c20dbc1b685750b520854192834309271ed41b24491864a0d02244c16f03890f4e1e981ce89030b8c1e8447f850a0b3a23ec32b06c50ae617480fe845b07d415c822c81ef0cbc07b419183b20642202c45908c20b2a17ec2fd07a9036e14282ca800704bc001840501b504763ff806a8177047405d447b864a0cfa23cc11f03cd11de17583d088eb047c135447386560da2237c32506d108b6138822c837f05bc0df446585d60a9220ec01f043d0fd61fa841d024d0dc6232837088db0ec41ea411b8236022405d445b88b60de21f9c3f3007d06a612b806c83470ec417d83d481cf068c1c381a88087010c073441f873e1fda1fbc103083d01a602c806882a7040c23d404d82060fda01fc03f0099014601f8050809f00fc02740d980b6036206dc04302a502e602d80da8083010405c40b7808202da035c05900d50f161c883c488b3122423e444989121162218c4890861108e24a842287c312041f044078902101a039c49100e50f7624883dc888f1124223442d889210b2233c46f08d9118e237846288b711bc22d445388de114a225c47708950f8e24b83e2887b10f4233446588ca11d220ec47308390f7e24983de86f311fc1bc43e388f20de2003c3e3000d0f861f0800687bf0f7c00343dd87ba001a210c10108411f360ea87cc8f6b01943da424d80ce0932036c06100d90d061c98340832b0e5c0ca415f80ca057a09bc065026d0a961ca82a4845f012c11740bb808e02ea060c047018101560228054817f011c05f40bd808e02f21a2c39306890d0e1c9834285570e5415542a7872a0a9a151c39505450aa61ca82a883270e5c0c94197872e065a0c8c397032108c60258230845b012c11643a987521f023d8c3970f61055e02481568843016c21040f7865a008207ac0f7079e03d21e2c3ab0789044e18b81128467012c11944158922105223dc083018a02da0aac04302a9108604280d884d709ac03d43ff80ca01ea000c19d00010fde01f80c9017101ce1ff807281cf039c0aa4005892a11ec1bc4003807e009c0264001807e0004232842102a6001400187ea800300fc1fb84110001200e206841690031ff40f74069807e01f4034804f0fff0fcc1fe4437892a10da3fec48708851f9e14287e68f731ee4187445f892a117a243c489090d113e24a844e8ff703140c4443f82de062221ac1e9087e10d23f1c7e3030d1fe60b781868fef05bc0e08435092e1fd624183be8fe7106c1f9c48107e51fc624b84348fdf1f8c1df47e58fca0efa1fdc49307f51fa602187e88803100403947e982660552000c04d000202da207c06704ce01ea201c40300e51036240840c8807100c20780b688131244204441f8082009c04080c9009a01cc3f483ee883311cc20c4405880a107a3f6c491083d1fae05b804d0812101624883ee87cb0f9421040e7884201cc1f28404811b018c04680e68fd312441ff443380c6039a107c395041e0bac15143eb87d610ca3e9c7d308691f9e14e83e988a60f041f4848c8f871f0c21a47e583121f8e2428427892a109a22bc48507810f9e24383e7088607a21f6c45707da120c1e047e1874208ac15843ad875a1f023efc09303111f761f4846d061d0f1e1c883c68fb70ddc0c4443f87da10fa3ecc45105391f5e09181ea885f125c21747d5872a0a2c17680a705491f4e24b84248fa30bb41e847cf82da06223e6c39502ea02a40c947cb84561e4a3e4c0b5033d11f623e837888a3122422847c7874e0f5a3e2c44d08bb125c22e47c3892e120a3e0c39107891efe22687bd892e115a214c48908510ace1d280b505651eee18687b9890e1224235433f87260cfa3dbc28305351ed609a815e8f6709c408e82b90611103e239840e8f6307540ba819087930e0c1c482be822709ac089830885870e441d383c8857b0b0c1c282bc8f5f0c641e847ad862a0f423d5c39702960d123d4c06703ee0944133824c8f4f0bbc1e84137826e057a3d2c2e707a11e8e1ce83c08f430e7c1e0479f851e0a44010479d82e207740df4157826e055a3cdc2f3050e0b2a11fc22b047d) (ReplayFast.packedGroup 6 0x12d2021c0450d960004013809300ee030c06286dd00861bc40968319062e0aac41386fb055e15ec10080970ade1d6c27d4043846a000402280270126030c06286dd008a1b2c03e86f910b204fc18b87af104e1bec15780e900861b6a039c02900b2020c081806b00fe0ff41fc840d07c201cc0a880b68223011443986ec821700240d4403f821a0abc020400190d6012c3c0803f10d60004013407d802e002412887a9101e0872000c10b0096024c11a8079002e0024000878504fe087410f8319054a0e240ac834080030bbc0b2812107a209ec42c81d7018606c40258049008e1d1c39181110ee201f4000416580960ed443b410b80961b4201fc03f00961d82000c10b000104161ce83ed0561033603b81c903cd0136081808104c500fe0258047002a01340818101020a041c39a87430e9200fc06681c905ae057c1b3403f809a040c023804b020e1d24366886b004e1eb4023804b01960204012823500f209fc127874b047a1d1401f825707e21c1c1fd806a809b009c11a807906b209fc02681650f4e024c1e580fe82cb01e411a827f0096096436883d082a7012c0248770809b0f7c11a807906b209fc127886b004e032c04080250096013411e81530e4901361ef823500f20d6413f824f10d6009c0658081004a012c024804d0e22054e401806a809b0f7c11a807906b209fc127886b004e032c0408025009600fc1f783f1082a0fec03581530e3e094402641538096054c0de81cb08421c220a9c01502bd01360658081004a012c023803d007e0fbc1f884090fda0fec03587070e421c54041804d02a605941aa87e90336097c14481f305650f7e03c823506b209fc435804b076b095c3c2435990d6009c0658081004a0d641f9841a86b30c2c435802701960204093435580ba04cc1ef406b80fe01aa18ac8270b2d0b9e176880485b7101c20b413f802e0024172813e8593012c0248265876a0d5a131c0c907ea00fa0b3c04b008e0e241c182c4819b01dc00981d70865010e16d82c90b1d009e01382e9004e08d403c82ef04fd009e02280270dae1ccc013c0270086012c066878105e2209c11a807900960124023815901e20c6c13f835502ce08ec3ba874f0f320abc1a8859482cf012c02480470f0a09443b487610e8e1dc43c9878d04ca05a40b340cd80960114379804900960d541788827008e011436c86e310c60abc2ca4043846a012c1e8884110ea21c4368402786b2033402182e7046a08e413184df0476012c1e880f10f02012402381590ed61d943ba874f004e0204064803f07de1fb43cc8351025d098e13183150f11137e42086ce85cf033402182e70096011c18b877d0e8e1d8404080c90f22012c0ac8769004e012c0248771007e0fbc3f68793069204ba173c04b0f1d098e00b8009054204fe173821c8087011437680cd06b22174434804510ee1b5437e831510f2063402480450dc6012c379834b062e1b7403f8059008e1b6408183550dfe056426f850502d2098c36f813f008521e602286cb07a121de004806c90eb0114365486984f60332420c01700120e541c9822082f703940bd81ce8e7f0ecc39f4581908210fa066c869019a160443a87bf0b4521d611588670b211cc637882370df91606066858110d2012402286e30dfa1efc1a585a28b03033442d85a510d208e411d85810e620f0a438c23b04721e2a3c2c785047a1e42434c0cd10b6169402587910f7e0d7c2d14731890a113c14f435986b21cc402286d68b4f0f8c24143bd808a011c09080d0819b0c2c066804b008a1bcc066823510b601e402480450dc621a413f823706961bc43df85b1077a169c10a858690d3033443445a786be0d842d3486d87120e0c16043f7872e1d6a0b3c05f07ed00060b38000819b1efc066411d876a217a066c73310e601dc025887110da04740668760823b020411e823500f2012c02387470f0a032413f824f04ae1c8c011811c819b0334096487190b608ec024877510e20d443cc487190e216c2399c3590e6308ec399435980961cc21aac35907060d52439c04b0f031df411d878090e31eec1e1472981921ca2437c24706c521b6025879090d7011402586f290d3011437e47bf875e1efa433c3b110bd211642283c290af075c42b486585061f82431c04b008a1bfc1a886f290c3012402380450dc61cec064875890bf012c023828b0581217602286fa90b70e9c3e0485980ee04b242bc2e301ca03e242ac5610956048c2a047bf809601241ac475b83b21e9a39fc049008e07840bd81aa8dd7012c02380450e7e1bac064875a82e701240238173034d116e0dc82c285670e8422d87e082ab0a0c0aa87bf0565055604b881c825f04bc0b4815490a707dc1264851810a02e2427c3b307ad0b5616a8432909b075c3d341fd83fa0e3a412c123092e0f0a1f5c0d703810dd61d783d486e70dcc1ba83ea835f06bc412481386820cfc01d881290970824109802088e7019c0328472909308441204847875e0f5a1bcc37908a60a6a237c06700ca11ba422c485084e10fa421c189108310b424783c0907f1674187483d850a0a723e4c3a50f911156142809707d70a740c4842d08a9067e0cf83eb077d20ee033806506cd20e61cf819f07820fae1f5848e906f114c24687a0906b0bec18d40fb80c2018c174812b01f5058621381610315)) (q (ReplayFast.packedGroup 6 0x13cc3fc81df09120a0c04a8099080204c4002832107c115c61d9856f8096011c15e85188ac31fac299455f875e148a27ec39908c60f04275c48d08ce0c4a1f5c50105e2118c1c283b309ce1e842428437076213ec17984fd07d607743f584ea87d71fac17184eb05b205c41f5455d8096011c39e82af0eed15062468467024a0c42282c3c1090a113c40e884302da1452280c46307320e8a27ac3b10969137e3cd824306c5126e03987eb09350b56000855f041e15bc26f82d5054d137e000855f0422137a279c16f0381137e1b58592809f1fcc02744db855e16c402480470e760d2c3a744ad85d60a8a255c21109ea0dac28044958762012c023829306020b12231c4db0002158413c836f0ae10ede024804707160e0c0d3438d808e011405380d286b70b841e841ab8096012402383b702fa0e2c0d54041818a010215dc1d905750b7617182dc80330b8c00c432983aa118a020c103008105860b08328805b00b402a4357892e0efa063c72f0dda031c3a0423786ca04dc1ad4087810e1bc411b86fc843308641c6421d85da125200bc009002e08720bec3b706ad038601080e102f91266053812b063603d402182a488e3029c40743cb82420f2a0e9c06300ca074a09fc13f02bd038e08f81ce8033038c00c446382ea064a22cc40d0e561ca436b404181060102206c40d0db2032c39c440d818a031c36e41fb83f60932138c0a501a508be138822e846f08dc37942b9881a0ae435940df81be0b6222ac09f004105e60bb8179004106a601a81a88253037c09480f888930ba41e842bb814a065a14bc2e91029006614b82d88017006400540bb858202ec15d44458002133216ec0e505b910f6174842183ae0f4220dc0b50e81105e135837480c3081c20b400b801602cc030441983ae078c06e81ce882f0814344441585e20f52209c36d0bcd103614282870d5d102e1b586148813076c41c4407824602d439b430d88d60c32201c47506e90d76242835c87fb048c36e80c70e710fee0b683a508b10fe606b80f8878f06e41e343f5840a009a1f9c7d7103e06221f8c26f061106de0db82c2852b05b422a41c9852a07221f6c1b501210fa6091830e87270e4c01a80fc87cb0b8c40a43e384021eda1efc2f107b10ed61cf83b48797035c07a43b587d2009a1d1c7bb07810e4e03680fc871b05341a2437f85de14ea1b9c0010955094e022804701a90746137824e82ff0bb4129417d839e0744032817d02fe0082030c06300c203f21aec3c1073e0e74324435585020ddc1aa4359872621321aac7df05510ca622081ee85630ac422484608633050c31243178f720f0217bc039043d0b5604987ce828f0ca40a38340858f0a3417082a285730a0c35d4289812e0a72131c097016d0986090846284bf05b41d183e284bb076c0f442598cf60db42fe425383ae20520e5c1cb0f4108a60eb80e50451093e1d383d4848b08f431041f3873607ca11ec143047705b40c341fd83f607f2114c2d9044f0dfc1e8422582da089205bc373016d089609e818683e70d741df41f1850a0a0c35c41cb82da1f8a0e4c3b1071d06be0ee882882d300042b44165800215020a8c16503dd04fe00d8432826720041e0412f812e1f9a08ec12900f502de1e08485084e113c05b41138f361f1440e41118fc60f0a086c7cf103e07ba085c4890fa61fe2084c00109e50366000855c819b0e9c1ec40b78fb60a72043c8710f0901a604380d88047008c034403f85c200fa048c1d91035010e08c804280ff02940d7407d8a7201ce02d805d091100fe072803e80d70e340d3404d85ca0a92021c09105a900fe14682d880570cb41228362800f0c7c1ae85a7077d00060238001000e00ac11d874e8057011c02286d880530bac1544027850a0a6a012c1c70f69001e0008029004e001c015823b0eca0c2c012804c8057009c01483170616000400380c7010600ac0868261055e00fc209843d05ed00ae000823b0f2d00a60138007018e0004088802b00860bc41578827005212d2021c0010056010c0038027018e04440498047008a216c26080d102420c44238844700d608d411c84df00f21e9c13f406b8242155c0f581d70a7a07740d885248087216c2d2402b8056012c02487bf105a168a015c23500f209fc1278001000e009c063823b0126012401e83c3091a119c438877500fa042c3ca872704ba07c40398312805306e42cb4007804e020c0008093046a011c0228043000e1b740688103005208a4113825d097e12d402086f9023a102c03e84b107f61bc4100802b095a01ac12986d48053010c02280270126011c00380d10dba01243718001046a01e401e80290332067437786fd046e1bc403e810b0df21b540f88073049e09fc15c80cd01e900a624c8103008a020c01e8029080601fc09f86d48053012402286e302d21bfa003c23500f2009c0008043016e09fc02480450dc6020c08882ef000e0ab4014841107ca1bfc4318159025e1b7a014c0450d96010408486db01d20f42003c0450002009c02180b7046a01e413f82ef02a21b5402c802902421b2c02486e3010600f400a81c90df6044c16383d101d2075c36d815f021221443748417083204cc2068007044a01020e4c001055e16442a5819b83de0c4c0b2c46708890546022813f82161cc205bc045062e209c37d82af0256) (q (ReplayFast.packedGroup 6 0x162c1ca8047008a122406380f301e20f42059c0b3018d077e023804503be12221dcc04b0092011c03583b883bf01dc06183ea82fb07641cb83d082d3077c161816902ca0484000817d0a0a144a0bec049008e039c1db81db0002012c02481eb0886121c0be83c10736159a0efc047008a077a0b9c3b302e5077e06a848906e50676247819d03bd14161cf813289931de4024819d0ed909c6023804504e10596264816504f20dbc2a14501873a0e7c28c44fd808a011c06944f586da17c2169c05900be1c2a0fdc2d304de07ea24cc79f055111de1ca8476879312641e4441d883a1aa41b7862a883b0db420e431d863a0c22159c28705e60aca234c36b0d450c3e18f820506f1054e234844102461f5c0a9830e87cf07741f387a0893308bc436440383ba02fa1f8c03d10bd0c1e1f8884685eb0cac17a411587620c1a046c115011903860eb80e0800f0e6c00343f985d212621f8c7bf080504a6171812884530b8c11443e585ae0fc210fc1d702bd07de01a81f704aa087a035c38500d50b360ee82cc878f1ee43d142cd82e21f220d3c285107a0b3404983f8834b0e5440c40bd8766069405e81a68177075c1f240898582022405d43ab87560f1a0a8c2f102a113ce133824c81fb00dc01980fc89df0ec41eb44db86de0dac31144ab8d0a0dbc30344a7848e0d9a0e6c1cd0085126e08f884687e304641f84433823210ca17ec2fd00f51226064875c88db082c15341ab83ae06aa0a5c175029511661ea838306c510d60e3815e83c30ecc0f083d6885710ac2de836f0bb110ae1b6836b0b7510761b5861a81bf0b8c06f440782b21242200c36d06d618020a8c12302a10ff6409821a87e71e843e1879c87d704b41f4c1d9072e11221f0c34b0ded018e032806303aa2032180c30108d90f7e1cf87ef04750c1e18383d487a701940338368877b0dac344435b86d6194a1a9c36b0c750d0e08f8308817b079405e400f801e107218ec26f08f9038e08c80e285eb0ebc1a942d5872a0d6a01cc039054509b61958364846709a411841c18f3a077421a40c98dda03243a0401d9066057a006c00d003902fe0b881c0803b007410f4055817e003402a41f984da07e411942ab85be0be416c420f811202fa0f6c2ed055500ee01d814e83bf111c0f6414b83aa065209dc1dd03d104060a58490817309bc1264085810a040405c412582be04ec1b1403f864a0d92001c003096a118c03b8049024a152c09681230dd61d7c01f875683570e543e8412588c6000c25a885b0b2e13ec2a581bb0e7e14cc0b781ab012616041f9839b024906ae25a8077025a011c0228458824b076c0d58594807f0d2c3df85948007216c1078003016a13040ef816d074a066403c8077025a06ec092877f0612210c01f809310ad083e0018199008e06ec3a041df80060664023849f016a1d0442d81ba82a7076c1ef400388c601e403b800305e20c2442d812d02a6128c39f803e82a7011c02280130012103422c80b3058e0a340a9873f03be042410784aa83bf077c2ab853d024610fc0f7c7dd0855077e3d182d5091a119c1f4852882a706ec28781230eb900fe24f84c102a61292001c00303be118c03b803f03de13bc096812305e900fe23182f300ee011c0228013001204b422c80b305ea048c294803f0a9d0bd6025804705e907be231812500ee012c023804503de04b420682d50aae048c17ac739055e1d8216ac39d0b0107be06681db03de06cc28741ef82de118c03b8047008a0fcc09683fc83bf118c00182f3093e128c25b873f094a054c42d84c082a705bc1ce87a30b0212140498427089e203c3fc84b1027a0a0c3db8005067a07fc18e8107868612ea001c46310b6041c260849f09461e8c39f8485091e129c2528427088e15043fc804910ba1dcc00181df03d1041e03b804710ba1d34064812d0ec500f601e810702a6216c28482d5076607bc42d838508c60ecc292821d0b160e0c17a87f6862b0e1c1c280e50fd6075c1e942f5884e113c11d87b703fe04f419e83430b5905460a8830e83df14942318077008e07ba16ac03d10b60ec42cb4153807a0bc40a983a7062907be260812d0376101a0a9c3a7007a118c1d983af05e6167c17884db0096011c0a98747007a14940ce838500ee012c3c187eb03cd049602580470efa0abc3a0410790b6155a01ec03d09de140417883990706041c413854b0766143c0e5813d07821214227816d0396210c0498125101e151a092c7b703fe0cf41a18552820f0bc4231804b008e153c17982bd0a9500f628082f108c60e641c1838507d60f042428427089e0ecc098803d05e615bc11d82d5027a15ec01381ff067a0d0c2c9403d807a140423183eb020e04941d98399078212342338047008a14740b68843012603442ba846282630bc44134125896e0bcc27a41078732118c1e0848f088e048c0f7403d85c60e6423183eb0782121421b850105e20e14025804705b2035c27e81070246049401e813105ea0af42b042f583ba13ca098c50107d60e1417882d901ae13f408384630246049401e8199077601dc09881bb0fd6079c25281dd0ab904c6231850107d60e641c282f105b2035c27e81070246049401e816d1086024c1de403d88c60e1417883990782121421b849b084e00f42b882f50766128c2af87eb043a143428a850502de) (ReplayFast.packedGroup 6 0x106403d400b801601e403680b7017202f41b68604817b0a0c42681e101aa18e4327816d074a02f436940d5909a0df41b68609014a21bc30340b987ee01b205bc00100da002c03c85650d2a1a4c34780b90bae0fdc31b80b7014a075c0498691045204a4181807a81a70bcc1d140b98246098c1e3863705e605f417186908017216c005800100f2075c07d80d70879002e03c80d305d20fa40eb800b01b2035406980b90779036600081d70f4a035e1c0837b08320bf205cc263017103561b585d481a71a5403c81d705d2034c2eb812b106a1a3c0be8637016e1e8c049848510ae1124227845f0d220dec20a81a681a70fa4131863681a30cb40e4407980f201b4067c247024a129a064c3db07aa0e141c183b305b220841b240c787b60f540ed83b310521932022c2f9008a01341ed838507660d9441082aa817b0ccc19c837880f3216c03c40b986da177a059c38b02ee02a60af836480f301e4040c68b06da180a03cc0790d220db4303407980da01e403f80a9050a0fdc177836d0c1e133c30485df014a05bc13180b70c0a16e404983b101020f541e680070c1a09b41958237056e0072057c33d06720442054c0010aca1a5434980a50d1e0ec408a84ef07aa047c03d40a58f460bcc3dd408180020f441bd837d07ae0f541b28363023e09bc08e813f01f101fe13d806c80f313d43354061824a018400e402386ce008c1b2406d80da1a1c1b6860080db0dac0364077800220ec22c836308ea0e0c1eb406d86de182a035c0010766213c23a83d480c30e140fd83d4809f1a340308694809b0e0c022404b85be0be41ed8365008a071c1bd83d08093075c4034047800203da022c2f907a900f61f2836280470cb405c4017841612b200ac00101561152009c2e1101500263e083850099000e0eb817a80030024001800102ca01dc02380450f7e216c2b384bf0b6209f4231812d02461034189846b0b3a121c2c387a310ce1652004c85b001200042b4827d00ee000c096846302ca012c02484c10246008a004c39b08ae00240018001084e113c00a801306e6158c19f8345007a1eac1c4813d0212205c0c5809701b1005600481ff0736000c00a8373097609f4108846309621edc1d1813109690056001816500ee012c00a804f04fa118c0968123002e2182027c0010ac6036410a855b06de111201ec003000201dc025804910aa04b4011c759002f1d841a58764802b07fc14c801504fa09ec00b4015800601dc0238045025a103414f401380960114120400986d60db400084cd04f21342002c06d01e9000e00181b10006001420380010ac60db426640058012000c0da8005002a004c0a7802309aa09e41b7856a8047012c0228848800b01e403b827d000a11c43ea821d0612141a002c01309220012009c16500260484095819b08c5004e01180130096011c02280d10482024c13c81ff007a15dc1b784e2807b20dc14f40238372000a009c27d0026011c02280d10126008c05385148047008c001881d08a612343d181b90a49008e0098047008a1464068885b012614940118515016e0294273402381520fc2009c4630096011c09080130a3215bc43682f110b6149418b839b0592148a009c12108c6008c42d8524800b13541b68582800705a413e8013000a00f4258886700ee00f40968013000a12c416184c102ca12d400187a303061214040843709460bb405781d901f20ca406b8403094900f602780b308c600141c6803d0af61e8c24684670096011c02280d50efa1d0409082af062100f6059838d08c600140258049008e0af412984fd05e2048404980a509f200f4160806b0a2a07bc3e7404f800a0b0c1c6858a800b0b0c02780050a12004c13884c0809f0014009804f00fe127c1f4846280ff013c0598462809f0014009804f00fe0484129808182e6127a03fc30b00ee01fc096875c80ff011c024804f01ce076c0028165018e01fc27084fa809f0594002804f010202f406384fb0a0214641e0848f088e0294194853303ba07aa063c04b008e0af427e82f1012620fa05ec0810616059400980770092011c09684a30e6e1d5c0ce87a08103013c0b28005002604840408253093e128c3d08485089e02f4049832907ce129205ec013107a125425b4081808e011425a84fb014a033a027c005002601dc02380450f460a0c242844f053a024c0118121019e127c25183290e82079c264402389d61e8a002c01302d20b0c0b28047008a008c049804f01a6060c01e8463009601242608003000a0bc41d1839f0736128c25f83b704c90016025804707720b140b384a305020a4c1cf816d03961e8425b813d090a0ed400281ff066a041a027c09901260c2c11a84fd0982013c25a82fb104d013e0238045073a1d043768133020602040278126804702dc01140b3808e0114059402382ca0b0c0b48013046a011c02284c101aa034c09080ef0dda1c740b08022816704ac06a4013808e011400980090186077c05e8299016502f60ef80c3008e01140098009016603c40ef8165008e011406388670192024c05e80f3083613ea079c10d02c902f60238045018e024c06480bd0e7e140409940bd8092011c05e84e709f6039c3d181db092d02f60618049002603cc21f81890a1a05ac05e40f38092011c2168427091e11043d181eb0a32076c07340f18586)))) (q (q (ReplayFast.packedGroup 6 0xb1c3d9406d87222132032c0650cea20bc364835900da1aaa032c62d00ca18b409281bd0b6602f400d815f007d0246176853a80db0dbc316406586da1b22024c09702a6109c227818906ee0a2201bc019092100ce2da836f0b81007e1ed826f08f6214c18280ee803300bc13c80118032007c01b80330f6a012400884f300ed0066017813500ca11ec10480d70f6a0244052811f003213cc3fe402f805e0ba43da81d70a76007c00880370066012413d83d109e610ea017c13502be075c05b802f0a760c9403b82ed102500ee0a680a2805f04d400f802f016e005401d827f04d201b205bc1d7026a019417780f7016e037407e801e816f087c29d401f826a00540a7400b907601dc133800b003e0d941c1802d816e0f5a00fc0d5060a0b8c064400b80ee099c279802d003e03540af81e303ae002a068c1fd04990276108809d067d02f60a3821901f102e614183a106f102ce19683c8815f0ecc1eb81e501ed02b613c8331015a0d8400340ad84e609ec05681d7109a002c1c080bc815b027c02780cf0f5200541988279000e1f641e1848506da113c05680b302de02bc3c5402b85de075c11380b8804300ac1b2815d004102e612382dc816717d41fa85f6815b178c1fa85e4815709e4003405187de0142054c36d06d6178200bc28f002d010e09b836d081500160218004813b0e2405682a68123084c10480e08103076c0df407b86e2104203cc36b06da17aa033c5ef06de1942031c39f02e2067a027c3630706021a00ac3f7036e0052023c12b009d005600a8101083900b61b28367065a0932014c30501bd00560808015004711cc1834015805a019c01181d500c60ca400a81a304fa069413b80070462011a011c07b0292051441d802d072e024404e8079004611dc040818f076200a400e87a906cd0276016806700f6052404e802b04f2088400380b91062043a04ec091072e008e0118383092502461cb8091031e0f443da836506ce0e0c16883d4812302cc411407b805a1ec4059819080cf00b415d802d072e052403d81d50652005404e87ad04ee019c1ed81e301a901ee0a2807b0121020613d82730f6a0d941c183d706860f5203dc38b015100b6016807b072e011417283d104fa09ec0ea818d00460e141c182a906ca003c0af407b805a005403d81ad072e020423b82eb031a0a9404fc385010f0f5c23c83d48103008c1c1836506c6057c03fc01f09e501ee16a818d101d018e1cb81d50f4a0052016c1ad072e00b40ac883b060e0fdc03180ff0782121422781d90902008c1c381950126021a031c3b10602008a025c17103ba20e2016c39703aa00543d28063009602040ac81a30296024c07f812d078100560ba81d500c60e5c00583d1060e078c00a87b1065205140a480a5000e01ec3e6807f054200b40688233021d01ee0ea800b03c6018c052800706520e5c07b830702ea0fb408180d10466011e10d8126802b05640a5806303aa002c0f1809f0156011c033836302ba0054124807a829b0dac1b68616827f0db41b58618826f136c350413186d60db42fd412d890a113c043c0c7107a207426d869c80db021c03640c7818e0dac1b68610825704ac35b8201040a1aa2095c203040a1a6a094c5dd06da16fa05cc2230171049e016810e824b0dbc35540d986da1b1203fc0d900fd048e175825a823b047437083470dcd019e1b2836700ce011a08ec34907c101fe03f8192821f1dec37682390ef903c61d883d881970a1c12f40ad815a028407840c18182015420d40c188360136060820f021e032a025c04d009501261718048822b016c1694111851e11b2077c46f01dd009e10083e3004e1ae205ec1e3017904361ce839f0cb102de05b83d482130e7c1cd8664820f19c4179866e81ff0e6c07f4103820e05240a28102820f07640c8819701560362081c1d9002a03640c940ff873a0e7c32d40a3814618a207dc147029a0082065c6ed0e5e032c3ae40f9804203c4106833e81ef09cc03d40c78c3e0dbc34c40038126000a035c83b00d5028e1b786a48007028c00140b9824a0d9a058c395051a0e3a01cc0390041029613a807a80ff02c403f403980720a92051c26110ad01fe051802080c30284010403d85ea04dc136400790b6001a005c4ef07ae0f6c1c38383007a073a003c0070d2a0db43074007800e06ac005404383ae010a003c0b9001601fc052836d00c210042ef85f1019e05bc30387d50c0a031c14380070c19031e1ba849b0639018603080a580fe002c305836f0d0e09ec06786930d221f54052868e80ff01fc2dc836d0bad01fe03f80b90016031c0d580f906da17e4307860901ee17c207cc6770d2a1a4c33580f7824606ba063c00b0356031c1b685f90bd2183c2ef86090be20ecc0a9884f084e076c3fc833b1049031e33b86950d26048c0a880c680c309ec200402387aa018401140e780f20a92021c0a705da04ac07f81a903d900d6123847c800b0bb41fc821d014e04ac0f6831b006a095c021800481030dd417f80e680170204005867706da17e2005c85b00150006000849881e7000420740f180020c9a077c00104d5038600080e081cf000420b40d9800205e206bc0011095035600083fe817b000441540b7800211d203dc00100f50086000802080f300043cf400b80f2002c0368001022a075c426838103a6) (ReplayFast.packedGroup 6 0x435b8019068100061d38001005e1b12000c03f00420e9c1d882b9075e01941d9838305e60554001802f0b560104191832106ca0d8c0ab824303f20074089800701320254029800100a20022020c2f307f60c3201fc02100620e9c1d882b9075e01941cc80a50d4e00fc18f802f0d8d00fe0b6837903fe081c23d86c6806300bc01883a707620ae401083af00ca0ecc1cc838304f20d94003836302ae090c0fc8049045601043b887930cc600fc36340498cba1afc0b6830e808308ac00e87cb0ee21b14330803f869a08140b68378806300841d383af00ca0ecc1d880a50d5e195c35986b702da09e418f82b3000d00ae1c1886e80430e9c00a8021005e1912010c015074e104a004c11d0011007e01782588033006401f400180020f7200dc3190c85005e1b685fe801f005c00d8015001618d40038669092205bc09e8187084a1fc4007401b8156020400bc01701560d6400bc00b0955002637286f506a21c02001c0030bb60dbc2df4003825202040eb837f0251000603580030002121400487a30a36005c0ed84ee802f0004024844103d1002e13e800a8007000424287a1001100060008015002e000c1b7804100f6124200bc13d09220004020836b0115000e21384c30476006a000c00305da0e540008437002e108403e4017801207cc01181c48007015c00f84908003005401080010006130c1b680170a0500860388001886e060c0398001098e0db4037806d0921005e0eb8090800300040108491002e0db41b584d2804304f401080170022002a010c42704760db400dc06b0989005e26e836f0ae500060018427000204f411d8017042a01ac01040178006109c000813d0316024c088818706ee015c17582a900260a4407d80168003000c17584270002085c1a283550036091c00bc45f00b6017c00b401b85d6109c10b835508be016c02f81230062004c00bc02b06da0b3c26c40018006005c001808d00360bac02b800102ba039a00dc0570002057403040018002015c00d806080430174004400185d6015c010805904aa006c000405d815a147a02cc05f00ba1d9c0c2872c8043016402e870f030a1c0a00dc05700360cbc010408d8006015c046838905220082046c003084e062404984648057016c02f82cf0b35000e001802a80e3005421b804900b601742768403038613a40ed884e80570104248813d00e200ac03dc0590846017409e816280e3108c02c805d02c6135a020c07b00e201ec1b6802b89a6010402f805b08be11fc26c843700e600ac263407b88be016c02f85850ae611fc04e859a8007123c223836b00f6000c248808b86de1372001c05f00b6117c23f8437084e012409e836f09b20054261823b00e6062c2628003098d01f600a806e80f70dbc26b407186da135a037c07d0a0501b6263845f084e016c02f813d030e0dbc1bb852f059e1ff4123853680930124408855506da132a024c0970012016c02e810b0a56072c0f0851080830054261401d85e61e6c14383a104560ac2004c00909ca002406b8009003a149c02081e10a7d010602d805d021604f40a184910b5d007600480d700121394004855900ba00740e0853e803b075c004805b00be007401582ef0b420104212845d06da11fc2d780910b19010611e853b0b5d0076004836f0af10026004801d008201bc00a82c3074e01b42cc84ff035615fc02481b9097101b600e806d002a01ec00e82c300da06ac04580df037201c2045c4d706de15b203dc4c306de13da038c49d00da0dbc257406f81760072020c01d099601042a8802b06de1512020c4cb003a005402d805f09e205fc2a480df08fe12a4230845106da15541d580b70a99007612780dd003a010402d805d0ea101060e887c7023e035200ec3a70722010412787c7039a0072020c0dd01ca07441d3839100e201bc02c805d019a0b5c1f28119011a10cc04780d1055a1c1404582ef07a21c0c07487190e1a01ec02040cd80b20174066811703ce06cc38940dd87220374070805f00b61d52072c39101c303ac07683d081bb1f1c02c805f00ba1c5c08a882103661c6a04bc01509e1002600a827d0012130c1b7827b09ed002614b845b03ae03bc04b83c503ae039400483a903ae14b429a805b00b20714119822b0e4603ac3a9400981ba024c0044097812e0374263801101c103be24e836d002212f2072c549096615f42988073087210c416683ad0a2d038604b836d01ba14e206fc0970b5103763ff807281af005428540cf815a04c2025c0b5009502f6056800a816302c400940b983ea0bda044c28b0111026e42d809a816700540dd409b813602cc2e7409b802a00cc05c809b00d6171a05cc44301720ec401b85ca813710a404d40b98b9a17443d18485084e02cc2e78015092204f403580330476171a059c36d0b6d02c60eb82ed01ca00ac1c940af865602ca04ec02b019d02060578490806f09741eb402f806e00fa00fc09d005e00fa007c03f0ffa056c040801e801b02c4006800f0301026e11284908067026c01940b790121eda012c16d0171004613d827d00220c94248833f003e0ff40d28025007d0046192836900221242057c7b5007d00e600b8038813702bc04d885b0b89026e056809b0b8502be25080ae814b18741b6836f0d6a1a5c04dc3250ffa094419f408581360b6c04240a3845a)) (q (ReplayFast.packedGroup 5 0x6e017883b004a006c18386c2803700940108015001e0d84011801b07be190a012c0210332003c017835f004a02b40214025803a008400482ed07a2075c1cf8299005e0054320867f0c4619c40b783df03ba018c3f28141083e0d5c062808301090086313802f01b100761ca8008800f00bc003401981860132004c003107600b2001c00100220e0c1b2815b0002000c00c801500120ecc1bd843d015218cc31783f30c6100660008015074e000c00c80110c8900660018015074e0d4c004c27b0001000e000827b001200641d98003003a072c033401d8766006400181cb00f1000e1c1836306ca002400c800300020ecc1d783b107320dec17483d1048601141e08485089e117c00e802101b60bc41ed807f086900761e0848302860dac03c8337027e184c065861480330004008800104f6000413e83a7000201141d883af07060d8c0fc83b306ca055c00e82b900ca000c0038047043608ac3b787b70f0e0d34226825f06b6006200fc7bd085e05b406580b503420d3c15a401d874e0ec400086bf06d609ec34f40198cce009435f400980220002001c00100220e9c1d7800300ca000402286b30766195c1d886af002a18f435b831f019610941224003818e00041d980ad06f61e9432a801f07320f0424784470276075c33640018002000c1cc83c1090a0ecc00f80bd005e19541d886ad08be02941c1836506c6056c12183f30f3619b418a86b0800700041d980bd000600241d88399003a0f04242844f005e008418a801880431a84013800e80330ecc1c1836502b60e641e084830f7a0ebc1d882e301920bc401086730cde219400c402187e6019a00ec3b307620d741d8844f005e19e433e83e30033002c0034009805e0ec41cc83c1090a117c01d801907620e0c00a800909be18fa004c285073204bc004401981a619f2004c3b307620e0c1b18243059e0b2c3cd82f10cb20f9c03483db02da1022001c3b3000202f400a83b107320e0c0018285005e0f04242848f08be111c1b18243059e0b2c17883db03b600240f4868080131e6c31f86590cfa0f9c14a816d00d220e2001c02f076600ac00783af07620e0c1bd81f10d821b0c35c867f0cbe08ac1b28105109a056c1f98106800300041c1836304960d941c2802901a9000601083a7075e01941d983b107320e0c15c803100021abc32e816d00060de418f802f0d7d000e34f81ff040e0cfc35f400180620e9c1d882b90766000432b86630cc2194c004829b089a1174001879a801307fc103847b0ccd000601883a7000211a41cc83a7075e019401083b1057200fc000831f02da0bcc2028003848601da000c3a70706) (q (ReplayFast.packedGroup 4 0xab41dd80c30166030200cc0170c960054319816d0012001c02281a3000a003c33e85d3016a00643418409108d0066143839f06be007c3fa4017802a00240038017003200740d18659021a00142e4843d0c5e1e8c24187bd090a109c022800f050e191c0b7803d0cca08ac15a87fb0265006600b8009003206ac3234019800e005c0de801906be00f4332401980120bb400a80170c5e06f404f804f0a420f0c422848f0126111c154830703ee04240f4813303b6048427783db07ca03d200bc39f0012001c00b87d5014e0f04242848b086e112c0d5803d009e027c3ec81ff03ee0064337867300370d7c11f401983ba06bc1e580be802f007400482ed073e0f042478447002e04ec210809a802f005c00482ed00320ec400d88050112046c05180f0803700741d8828b05da20143ec8089015e0afc05081f501720f4c1c7822f007204e41364019873e0eec00b83c1091a119c05980190836162435e401980aa006200bc0150012068c00280170c7e00cc025801b0c61005e00481a3000a0e7c1e0848f088e120c022800f0276005c00d866f007a0a1c00f86728037007421e4017803a10f404d400f90b6006c0178025002e008c007802107360d7c1df848f088e006c1b685ed076600da011c02700460db43124027803600bc012c06b0cbd) (ReplayFast.packedGroup 3 0x100d6000a000c00503c60f6c03a802d070e038c1e78007060a01dc3d4838505460002002c0f300ed000e42d8081000602740024003809e1ea404f87d90006021a003c27b10b60044002c41d000e01ac002400784f2002a002c02f0012001c05e8005000e003405e81a3015a0db41b58079085606ac2f9804b0c25003606780078012005400b864b0c660e7c0b680070cfa210c04982e6800f005c325839f000e006434080150782120c3de848b0896121422f8009003a174c053801f001e02c400981ff001a006c341400d865600d41d7800c803f0bcc143879b0fc2090c23e8682803b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13166 : (runProg 6 (evenMask 217) (s13166,get4 s13166 0) p13166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u119 := (R u127 (R u120 (R u117 Z2853 117) 120) 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u104 := (R (R u120 (R (R (R Z2925 u116 116) u118 118) u119 119) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2926 u116 116) u118 118) u119 119) 120) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1221 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1226 84) 88) 120)
  have u40 := (R u104 Z2030 104)
  have good : Claims4 f s13166 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1723,Z3385,(R Z5247 u86 86)⟩,⟨(R u7 Z339 7),Z2083,Z3854,(R Z5632 u96 96)⟩,⟨(R u7 Z707 7),(R u127 Z2439 127),Z4290,(R (R Z6883 u116 116) u119 119)⟩,⟨Z1282,(R u121 Z2953 121),Z4562,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z34 65),Z1762,Z3505,(R Z5275 u86 86)⟩,⟨(R u78 Z473 78),Z2180,Z3988,Z5726⟩,⟨Z758,(R u57 Z2521 57),Z4348,Z7016⟩,⟨(R Z1365 u28 28),(R u57 Z3032 57),Z4643,(R Z1365 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1868 u108 108) u116 116),Z3615,Z5391⟩,⟨Z544,(R Z2239 u108 108),Z4042,Z5817⟩,⟨Z881,(R (R Z2608 u116 116) u118 118),(R Z4422 u96 96),(R (R (R Z7253 u28 28) u44 44) u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4788,(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u7 Z1995 7),Z3737,Z5486⟩,⟨(R u78 Z631 78),(R u126 Z2380 126),(R Z4235 u86 86),Z6811⟩,⟨(R u54 Z1095 54),Z2680,Z4486,(R (R Z7470 u44 44) u108 108)⟩,⟨(R u127 Z1592 127),Z3321,(R Z5197 u86 86),(R u127 Z1592 127)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1741,Z3422,(R Z5251 u86 86)⟩,⟨(R u65 Z415 65),(R u57 Z2097 57),Z3861,Z5661⟩,⟨(R u7 Z716 7),Z2449,Z4306,Z6925⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2961 121),Z4571,(R (R Z7812 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z40 1),Z1771,Z3566,(R Z5292 u86 86)⟩,⟨Z482,Z2187,(R Z3999 u96 96),Z5741⟩,⟨(R u78 Z785 78),(R u121 Z2542 121),(R Z4370 u96 96),(R (R Z7049 u44 44) u108 108)⟩,⟨Z1392,(R u121 Z3046 121),Z4675,Z1392⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u117 Z1909 117),Z3620,(R Z5434 u96 96)⟩,⟨Z551,Z2310,(R (R Z4202 u86 86) u96 96),Z5855⟩,⟨(R u84 Z904 84),Z2620,(R Z4431 u96 96),Z7275⟩,⟨Z1476,(R (R Z3120 u108 108) u128 128),Z4807,Z1476⟩⟩,⟨⟨(R Z268 u14 14),(R u104 (R u71 Z2010 71) 104),Z3759,Z5524⟩,⟨(R u78 Z681 78),(R u126 (R u78 Z2390 78) 126),Z4255,(R (R Z6825 u44 44) u108 108)⟩,⟨(R u7 Z1148 7),(R (R (R u117 Z2770 117) u118 118) u125 125),Z4506,(R (R Z7548 u44 44) u108 108)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3337,(R Z5210 u86 86),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1752,Z3428,(R Z5258 u86 86)⟩,⟨(R u65 Z431 65),(R u121 Z2119 121),Z3866,Z5681⟩,⟨(R u71 Z739 71),(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z4319 u96 96),Z6964⟩,⟨Z1336,(R u126 (R u121 Z2992 121) 126),Z4594,(R (R (R Z7828 u44 44) u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z66 65),Z1816,Z3575,Z5334⟩,⟨Z486,(R Z2210 u44 44),Z4010,Z5762⟩,⟨(R u1 Z817 1),Z2560,Z4383,(R (R Z7154 u44 44) u108 108)⟩,⟨(R u84 Z1428 84),(R u127 (R u121 Z3056 121) 127),Z4702,(R u84 Z1428 84)⟩⟩,⟨⟨(R Z165 u20 20),(R u104 Z1951 104),Z3710,Z5458⟩,⟨(R Z594 u108 108),Z2323,(R Z4210 u86 86),(R (R Z6638 u44 44) u108 108)⟩,⟨Z928,Z2632,(R Z4439 u96 96),(R (R Z7339 u44 44) u108 108)⟩,⟨(R Z1497 u125 125),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z4824,(R Z1497 u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R u71 Z2021 71),Z3764,Z5560⟩,⟨(R u78 Z690 78),Z2401,(R Z4263 u96 96),(R (R Z6859 u44 44) u108 108)⟩,⟨(R u57 Z1248 57),(R (R (R Z2849 u53 53) u56 56) u63 63),Z4526,(R (R Z7614 u44 44) u108 108)⟩,⟨(R u1 Z1672 1),Z3352,(R Z5223 u86 86),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1757,Z3446,(R Z5263 u86 86)⟩,⟨Z460,Z2136,Z3895,Z5711⟩,⟨(R u71 Z746 71),(R u104 Z2495 104),Z4334,(R Z6981 u119 119)⟩,⟨Z1341,Z3018,Z4623,(R (R (R (R Z7851 u44 44) u108 108) u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z70 65),Z1822,Z3593,Z5361⟩,⟨Z515,Z2233,Z4019,Z5790⟩,⟨(R u65 Z854 65),(R u54 Z2572 54),Z4399,(R (R Z7198 u44 44) u108 108)⟩,⟨(R u84 Z1440 84),(R u121 Z3060 121),(R Z4772 u86 86),(R u84 Z1440 84)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u104 Z1965 104),Z3719,Z5475⟩,⟨(R Z620 u14 14),(R Z2344 u125 125),(R Z4223 u86 86),(R (R Z6760 u44 44) u108 108)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z2664 u116 116) u119 119),(R Z4463 u96 96),(R (R Z7419 u44 44) u108 108)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4853,(R u126 (R u78 Z1545 78) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R u120 (R u104 Z2068 104) 120),Z3833,(R Z5602 u96 96)⟩,⟨(R u78 Z701 78),(R u127 Z2430 127),Z4274,(R (R Z6870 u44 44) u108 108)⟩,⟨(R u121 Z1271 121),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4547,(R (R (R Z7737 u28 28) u44 44) u108 108)⟩,⟨(R u65 Z1698 65),Z3372,(R (R Z5235 u86 86) u96 96),(R u65 Z1698 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1724,Z3386,(R Z5248 u86 86)⟩,⟨(R u1 Z389 1),(R u57 Z2086 57),Z3858,(R Z5638 u96 96)⟩,⟨(R u7 Z710 7),(R u127 Z2441 127),Z4291,(R (R Z6897 u44 44) u108 108)⟩,⟨Z1288,(R u121 Z2955 121),Z4566,(R (R Z7778 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z36 1),Z1764,Z3528,(R Z5286 u86 86)⟩,⟨Z476,(R Z2183 u108 108),Z3990,Z5730⟩,⟨Z777,(R u57 Z2522 57),Z4350,(R (R Z7018 u44 44) u108 108)⟩,⟨Z1388,(R u57 Z3033 57),Z4654,Z1388⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1871,Z3616,Z5392⟩,⟨Z546,(R Z2240 u108 108),(R Z4191 u86 86),Z5823⟩,⟨Z882,(R Z2611 u118 118),(R Z4426 u96 96),Z7258⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4793,(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u7 Z1996 7),Z3739,Z5492⟩,⟨(R u78 Z632 78),(R u126 (R u78 Z2384 78) 126),(R Z4246 u86 86),(R (R Z6814 u44 44) u108 108)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z4490,(R (R Z7483 u44 44) u108 108)⟩,⟨(R u127 Z1595 127),Z3323,(R Z5198 u86 86),(R u127 Z1595 127)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1743,Z3424,(R Z5252 u86 86)⟩,⟨(R u65 Z418 65),(R u121 Z2112 121),Z3862,Z5666⟩,⟨(R u7 Z722 7),Z2454,Z4307,Z6926⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2962 121),Z4582,(R (R (R Z7813 u44 44) u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z44 1),Z1773,Z3569,(R Z5301 u86 86)⟩,⟨(R u78 Z483 78),(R Z2188 u108 108),Z4002,Z5745⟩,⟨(R u78 Z797 78),(R u121 (R u117 Z2544 117) 121),(R Z4371 u96 96),(R (R Z7078 u44 44) u108 108)⟩,⟨Z1393,(R u121 Z3047 121),Z4685,Z1393⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u117 Z1911 117),Z3656,(R Z5437 u96 96)⟩,⟨Z557,(R (R Z2316 u46 46) u61 61),(R (R Z4203 u86 86) u96 96),(R (R Z6014 u44 44) u108 108)⟩,⟨(R u84 Z905 84),Z2623,(R Z4434 u96 96),(R Z7276 u116 116)⟩,⟨Z1481,(R u126 Z3205 126),(R Z4813 u96 96),Z1481⟩⟩,⟨⟨(R Z269 u14 14),(R u104 (R u71 Z2012 71) 104),Z3760,Z5526⟩,⟨(R u78 Z686 78),(R u126 Z2391 126),Z4258,(R Z6841 u28 28)⟩,⟨Z1235,(R u62 (R u54 Z2789 54) 62),Z4514,(R (R (R Z7562 u44 44) u108 108) u116 116)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3339,(R Z5211 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1754,Z3430,(R Z5259 u86 86)⟩,⟨Z440,(R u121 Z2121 121),Z3868,Z5687⟩,⟨(R u71 Z740 71),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z4322,(R Z6972 u28 28)⟩,⟨Z1337,(R u126 (R u121 Z2996 121) 126),Z4598,(R (R (R Z7829 u44 44) u108 108) u119 119)⟩⟩,⟨⟨(R u65 Z67 65),Z1817,Z3579,(R Z5346 u96 96)⟩,⟨Z490,(R Z2212 u44 44),Z4011,Z5766⟩,⟨(R u1 Z823 1),(R u54 Z2561 54),Z4386,(R (R (R Z7168 u44 44) u108 108) u116 116)⟩,⟨(R u84 Z1429 84),(R u127 (R u121 Z3057 121) 127),Z4704,(R u84 Z1429 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u104 Z1954 104),Z3713,Z5462⟩,⟨(R Z596 u108 108),Z2332,(R Z4211 u86 86),(R (R (R Z6694 u44 44) u108 108) u116 116)⟩,⟨(R Z938 u20 20),(R (R Z2661 u116 116) u119 119),(R Z4446 u96 96),(R (R Z7379 u44 44) u108 108)⟩,⟨(R Z1498 u125 125),(R u127 Z3256 127),(R Z4832 u96 96),(R Z1498 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R u120 (R u104 Z2059 104) 120),Z3823,Z5572⟩,⟨(R u78 Z691 78),Z2402,Z4266,(R (R Z6865 u44 44) u108 108)⟩,⟨(R u121 Z1265 121),(R u57 Z2940 57),Z4531,(R (R Z7627 u44 44) u108 108)⟩,⟨(R u1 Z1678 1),Z3353,(R Z5224 u86 86),(R u1 Z1678 1)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1759,Z3471,(R Z5266 u86 86)⟩,⟨(R Z462 u14 14),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3919,Z5715⟩,⟨(R u71 Z748 71),(R (R Z2503 u108 108) u128 128),Z4335,(R Z6995 u28 28)⟩,⟨Z1355,(R u57 Z3020 57),Z4627,Z1355⟩⟩,⟨⟨(R u65 Z71 65),Z1828,Z3595,Z5371⟩,⟨Z540,(R Z2236 u108 108),Z4026,Z5794⟩,⟨(R u65 Z856 65),(R u54 Z2573 54),Z4403,(R (R Z7223 u44 44) u108 108)⟩,⟨(R Z1443 u96 96),Z3071,(R Z4773 u86 86),(R Z1443 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1975 u118 118),Z3722,Z5476⟩,⟨(R Z621 u14 14),(R Z2345 u125 125),(R Z4226 u86 86),(R (R Z6775 u44 44) u108 108)⟩,⟨Z1023,(R Z2665 u119 119),Z4470,(R Z7446 u28 28)⟩,⟨Z1553,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z4857,Z1553⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R u120 (R u104 Z2070 104) 120),Z3835,(R Z5611 u96 96)⟩,⟨(R u78 Z702 78),(R u127 Z2433 127),Z4278,(R (R Z6878 u44 44) u108 108)⟩,⟨(R u121 Z1274 121),(R u121 Z2949 121),Z4554,(R (R (R Z7744 u28 28) u44 44) u108 108)⟩,⟨(R u65 Z1703 65),Z3373,(R (R Z5236 u86 86) u96 96),(R u65 Z1703 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1726,Z3388,(R Z5249 u86 86)⟩,⟨(R u1 Z392 1),(R u57 Z2089 57),Z3859,Z5655⟩,⟨(R u7 Z713 7),(R u127 Z2443 127),Z4294,Z6905⟩,⟨Z1296,(R u121 Z2956 121),Z4567,(R (R Z7799 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z37 1),Z1767,Z3563,(R Z5287 u86 86)⟩,⟨(R u78 Z478 78),(R Z2185 u108 108),Z3994,Z5732⟩,⟨Z778,(R u121 (R u117 Z2538 117) 121),Z4362,(R Z7020 u116 116)⟩,⟨Z1389,(R u57 Z3034 57),Z4666,Z1389⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z1903 117),Z3618,Z5406⟩,⟨Z547,Z2241,(R Z4195 u86 86),Z5826⟩,⟨(R u84 Z892 84),(R (R Z2612 u116 116) u118 118),(R Z4427 u96 96),Z7265⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z3118 u108 108) u116 116) u128 128),Z4797,(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u7 Z1997 7),Z3756,Z5494⟩,⟨(R u78 Z635 78),(R u126 Z2386 126),(R Z4247 u86 86),(R Z6816 u116 116)⟩,⟨(R u7 Z1141 7),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z4492,(R (R (R Z7484 u44 44) u108 108) u116 116)⟩,⟨(R u127 Z1598 127),Z3326,(R Z5200 u86 86),(R u127 Z1598 127)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1744,Z3425,(R Z5253 u86 86)⟩,⟨(R u65 Z424 65),(R u121 Z2115 121),Z3863,Z5670⟩,⟨(R u7 Z723 7),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z4314,Z6934⟩,⟨Z1326,(R u121 Z2963 121),Z4583,(R (R Z7819 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z63 65),Z1813,Z3570,(R Z5305 u86 86)⟩,⟨(R u78 Z484 78),Z2189,Z4006,Z5755⟩,⟨(R (R Z809 u72 72) u96 96),(R u121 (R u117 Z2550 117) 121),Z4375,Z7112⟩,⟨(R u84 Z1422 84),(R u121 Z3048 121),Z4686,(R u84 Z1422 84)⟩⟩,⟨⟨(R Z162 u20 20),Z1919,Z3707,Z5448⟩,⟨Z584,(R (R Z2318 u46 46) u61 61),(R Z4206 u86 86),Z6206⟩,⟨(R u84 Z906 84),Z2626,(R Z4435 u96 96),(R (R Z7287 u44 44) u108 108)⟩,⟨Z1487,(R u126 Z3206 126),Z4817,Z1487⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R u71 Z2016 71),Z3762,Z5545⟩,⟨(R u78 Z687 78),(R u126 (R u78 Z2393 78) 126),Z4259,(R (R (R Z6844 u28 28) u44 44) u108 108)⟩,⟨(R u57 Z1239 57),(R u62 (R u54 Z2790 54) 62),Z4515,(R (R (R Z7593 u28 28) u44 44) u108 108)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z3341,(R Z5214 u86 86),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1755,Z3441,(R Z5260 u86 86)⟩,⟨Z450,(R u121 Z2123 121),Z3875,Z5696⟩,⟨(R u71 Z742 71),(R u104 Z2482 104),Z4330,Z6975⟩,⟨Z1339,(R u126 (R u121 Z2997 121) 126),Z4602,(R (R (R Z7838 u44 44) u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z68 65),Z1818,Z3589,Z5355⟩,⟨Z503,(R Z2213 u44 44),Z4014,Z5768⟩,⟨(R u65 Z843 65),(R u54 Z2566 54),Z4387,Z7181⟩,⟨(R u84 Z1434 84),(R u121 Z3058 121),(R Z4768 u86 86),(R u84 Z1434 84)⟩⟩,⟨⟨(R Z189 u72 72),Z1957,Z3715,Z5467⟩,⟨(R Z597 u108 108),Z2334,(R Z4214 u86 86),(R (R Z6727 u44 44) u108 108)⟩,⟨(R Z940 u20 20),(R (R Z2662 u116 116) u119 119),(R Z4447 u96 96),(R (R Z7384 u44 44) u108 108)⟩,⟨(R u126 Z1533 126),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z4838,(R u126 Z1533 126)⟩⟩,⟨⟨(R u71 Z324 71),(R u120 (R u104 Z2062 104) 120),Z3824,Z5579⟩,⟨(R u78 Z699 78),Z2406,Z4270,(R Z6867 u116 116)⟩,⟨(R u121 Z1268 121),(R u57 Z2941 57),Z4535,(R (R (R Z7628 u44 44) u108 108) u116 116)⟩,⟨(R u65 Z1689 65),Z3355,(R Z5225 u86 86),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1760,Z3472,(R Z5270 u86 86)⟩,⟨Z469,(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z3983 u86 86),Z5717⟩,⟨(R u71 Z749 71),Z2507,Z4338,(R (R (R Z6997 u28 28) u44 44) u108 108)⟩,⟨Z1358,(R u57 Z3021 57),Z4631,Z1358⟩⟩,⟨⟨Z88,Z1834,Z3613,Z5380⟩,⟨Z541,(R Z2237 u108 108),Z4027,Z5796⟩,⟨Z864,(R u54 Z2579 54),Z4414,(R Z7248 u28 28)⟩,⟨Z1447,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4778 u86 86),Z1447⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u7 Z1990 7),Z3733,Z5479⟩,⟨(R u78 Z628 78),(R Z2346 u125 125),(R Z4231 u86 86),(R (R Z6789 u44 44) u108 108)⟩,⟨(R u117 Z1067 117),Z2668,Z4474,(R (R (R Z7449 u28 28) u44 44) u108 108)⟩,⟨Z1554,Z3317,Z4892,Z1554⟩⟩,⟨⟨(R u7 Z335 7),(R u120 (R u104 Z2073 104) 120),Z3837,(R Z5619 u96 96)⟩,⟨(R u78 Z703 78),(R u127 Z2435 127),Z4282,(R (R (R Z6879 u44 44) u108 108) u116 116)⟩,⟨(R u121 Z1279 121),(R u121 Z2951 121),Z4555,(R (R (R Z7750 u28 28) u44 44) u108 108)⟩,⟨(R u65 Z1704 65),Z3375,(R (R Z5237 u86 86) u96 96),(R u65 Z1704 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1729,Z3415,(R Z5250 u86 86)⟩,⟨(R u1 Z398 1),(R u57 Z2095 57),Z3860,Z5657⟩,⟨(R u7 Z714 7),(R u127 Z2444 127),Z4295,Z6910⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2957 121),Z4570,(R Z7802 u119 119)⟩⟩,⟨⟨(R u1 Z38 1),Z1770,Z3564,(R Z5290 u86 86)⟩,⟨(R u78 Z479 78),(R Z2186 u108 108),(R Z3998 u96 96),Z5736⟩,⟨(R Z780 u14 14),(R u121 Z2541 121),Z4363,(R (R (R Z7032 u44 44) u108 108) u116 116)⟩,⟨Z1391,(R u127 (R u121 Z3045 121) 127),Z4674,Z1391⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u117 Z1905 117),Z3619,Z5425⟩,⟨Z548,Z2295,(R Z4199 u86 86),Z5841⟩,⟨(R u84 Z894 84),Z2619,(R Z4430 u96 96),(R (R Z7274 u44 44) u108 108)⟩,⟨Z1475,(R (R Z3119 u116 116) u128 128),Z4799,Z1475⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u104 (R u71 Z2007 71) 104),Z3757,Z5497⟩,⟨Z651,(R u126 Z2388 126),Z4254,(R Z6817 u119 119)⟩,⟨(R u7 Z1146 7),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z4494,Z7506⟩,⟨(R (R Z1600 u87 87) u96 96),Z3333,(R Z5206 u86 86),(R (R Z1600 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1749,Z3427,(R Z5256 u86 86)⟩,⟨(R u65 Z430 65),(R u121 Z2117 121),Z3864,Z5674⟩,⟨(R u71 Z736 71),(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4318 u96 96),Z6947⟩,⟨Z1331,(R (R u121 Z2964 121) u125 125),Z4590,(R (R Z7827 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z64 65),Z1814,Z3572,Z5321⟩,⟨(R u78 Z485 78),Z2207,Z4007,Z5759⟩,⟨(R u1 Z814 1),(R u121 (R u117 Z2551 117) 121),Z4379,(R (R (R Z7133 u28 28) u44 44) u108 108)⟩,⟨Z1423,(R u127 (R u121 Z3055 121) 127),Z4687,Z1423⟩⟩,⟨⟨Z163,Z1924,Z3708,Z5452⟩,⟨Z593,(R (R Z2320 u46 46) u61 61),(R Z4208 u86 86),(R (R Z6614 u44 44) u108 108)⟩,⟨(R Z915 u86 86),Z2629,(R Z4438 u96 96),(R (R (R Z7288 u44 44) u108 108) u116 116)⟩,⟨(R Z1496 u125 125),(R u126 Z3209 126),Z4820,(R Z1496 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R u71 Z2018 71),Z3763,Z5553⟩,⟨(R u78 Z689 78),(R u126 (R u78 Z2394 78) 126),(R Z4262 u96 96),(R (R Z6852 u44 44) u108 108)⟩,⟨(R u57 Z1242 57),(R u62 (R u54 Z2792 54) 62),Z4518,Z7605⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3351,(R Z5216 u86 86),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1756,Z3445,(R Z5261 u86 86)⟩,⟨Z456,(R u121 Z2128 121),Z3881,Z5710⟩,⟨(R u71 Z745 71),(R u104 Z2489 104),Z4331,Z6976⟩,⟨Z1340,(R u126 (R u121 Z2998 121) 126),Z4614,(R (R (R Z7849 u44 44) u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z69 65),Z1821,Z3591,Z5357⟩,⟨Z514,Z2226,Z4018,Z5777⟩,⟨(R u65 Z849 65),(R u54 Z2567 54),Z4391,(R Z7192 u28 28)⟩,⟨(R u84 Z1435 84),(R u121 Z3059 121),(R Z4770 u86 86),(R u84 Z1435 84)⟩⟩,⟨⟨Z194,(R u104 Z1963 104),Z3716,Z5471⟩,⟨Z599,Z2336,(R Z4215 u86 86),(R (R Z6744 u44 44) u108 108)⟩,⟨(R Z969 u87 87),(R Z2663 u116 116),(R Z4462 u96 96),(R Z7413 u28 28)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z4843,(R u126 (R u78 Z1536 78) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R u120 (R u104 Z2064 104) 120),Z3830,(R Z5592 u96 96)⟩,⟨(R u78 Z700 78),(R Z2426 u63 63),Z4271,(R Z6868 u119 119)⟩,⟨(R u121 Z1270 121),(R u57 Z2947 57),Z4546,(R Z7734 u28 28)⟩,⟨(R u65 Z1692 65),Z3357,(R Z5227 u86 86),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1761,Z3498,(R Z5271 u86 86)⟩,⟨(R u78 Z472 78),(R (R (R Z2162 u44 44) u46 46) u58 58),Z3986,Z5723⟩,⟨(R u71 Z751 71),(R u57 Z2509 57),Z4347,Z7009⟩,⟨(R Z1364 u28 28),(R u57 Z3022 57),Z4642,(R Z1364 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1839 u40 40) u44 44),Z3614,Z5384⟩,⟨Z543,(R Z2238 u108 108),Z4030,Z5805⟩,⟨Z869,(R (R Z2607 u116 116) u118 118),Z4415,(R Z7250 u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4782 u86 86),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u7 Z1992 7),Z3735,Z5482⟩,⟨(R u78 Z629 78),(R u126 Z2377 126),(R Z4234 u86 86),(R (R Z6802 u44 44) u108 108)⟩,⟨(R (R Z1070 u86 86) u87 87),Z2674,Z4478,(R (R Z7451 u28 28) u116 116)⟩,⟨Z1555,Z3319,(R Z5196 u86 86),Z1555⟩⟩,⟨⟨(R u7 Z336 7),(R u104 (R Z2078 u72 72) 104),Z3840,(R Z5626 u96 96)⟩,⟨(R u78 Z704 78),(R u127 Z2437 127),Z4283,(R (R (R Z6880 u44 44) u108 108) u119 119)⟩,⟨(R u121 Z1280 121),(R u121 Z2952 121),Z4559,(R (R (R Z7763 u28 28) u44 44) u108 108)⟩,⟨Z1712,Z3382,(R (R Z5239 u86 86) u96 96),Z1712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13166 ok13166)
