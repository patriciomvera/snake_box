import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s24938 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117660629778496) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 134701180829732) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510338135) (lf 999895880608448560) (lf 6510338135) (lf 6510338135)) (lf 3359103)) (node (node (lf 7527046280383705464964) (lf 8486367065097252634678) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 134703731114058) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 925775) (lf 1080969471201902603)) (node (node (lf 963857191810515078) (lf 9150621006130030886998) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953567416) (lf 6272559594774731063308) (lf 12953567416) (lf 12953567416)) (lf 137455329968348) (lf 1026937269984591896)) (node (node (lf 2617548835) (lf 134702523645972) (lf 2617548835) (lf 2617548835)) (node (lf 1843345) (lf 82467935748118) (lf 1843345) (lf 1843345)) (lf 3244351) (lf 16107044904))) (node (node (node (lf 1204359) (lf 136353133035596) (lf 1204359) (lf 1204359)) (node (lf 401455) (lf 1130514568285077542) (lf 401455) (lf 401455)) (lf 15101313244) (lf 136348502523928)) (node (node (lf 1433759) (lf 9150449853951027707962) (lf 1433759) (lf 1433759)) (node (lf 136352328261814) (lf 81369766199304) (lf 136352328261814) (lf 136352328261814)) (lf 1666396739890462770) (lf 126453166162010)) (node (node (lf 32437539397651) (lf 137998641561608) (lf 32437539397651) (lf 32437539397651)) (node (lf 1468229558850871362) (lf 738667307118886924) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 3227913) (lf 94568469331996)) (node (node (lf 125905692565667) (lf 1130500273559961622) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933972369429) (lf 101165136805910) (lf 48933972369429) (lf 48933972369429)) (lf 3457357) (lf 102266124582956))) (node (node (node (lf 4630618117) (lf 15033172058) (lf 4630618117) (lf 4630618117)) (node (lf 62125695672361) (lf 134701986119728) (lf 62125695672361) (lf 62125695672361)) (lf 1892455) (lf 12214919222)) (node (node (lf 1812111379) (lf 9150593972437638709312) (lf 1812111379) (lf 1812111379)) (node (lf 483373) (lf 90162369658888) (lf 483373) (lf 483373)) (lf 2007269) (lf 7113867288)) (node (node (lf 18143888236557) (lf 16844881928) (lf 18143888236557) (lf 18143888236557)) (node (lf 1679437) (lf 6493929535256949604372) (lf 1679437) (lf 1679437)) (lf 3162391) (lf 126454307012636)) (node (node (lf 1035923583015338118) (lf 137999044608026) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122060220809366) (lf 101166210138144) (lf 122060220809366) (lf 122060220809366)) (lf 3375457) (lf 8265096202707324796972))) (node (node (node (lf 352267) (lf 131956831289446) (lf 352267) (lf 352267)) (node (lf 1080961229026328720) (lf 134705074077790) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7181459531) (lf 15435874315)) (node (node (lf 954848892909928580) (lf 8855446078252865290324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372719) (lf 999890383049900040) (lf 106115691372719) (lf 106115691372719)) (lf 16577781943) (lf 13690830872)) (node (node (lf 12819095707) (lf 138001058463756) (lf 12819095707) (lf 12819095707)) (node (lf 647239) (lf 7010501419716539875348) (lf 647239) (lf 647239)) (lf 3227943) (lf 8486529180390187106332)) (node (node (lf 102816082665643) (lf 16442245152) (lf 102816082665643) (lf 102816082665643)) (node (lf 12691900403601495457816) (lf 8191147092427720228900) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3457393) (lf 12214681654)))) (node (node (node (node (lf 155659) (lf 126456722931776) (lf 155659) (lf 155659)) (node (lf 130304007577765) (lf 1130525563267301412) (lf 130304007577765) (lf 130304007577765)) (node (lf 123160269340878) (lf 111063023157322) (lf 123160269340878) (lf 123160269340878)) (lf 3473791)) (node (node (lf 647215) (lf 8486466144289054965814) (lf 647215) (lf 647215)) (node (lf 105015777091735) (lf 666609712007053320) (lf 105015777091735) (lf 105015777091735)) (lf 876591) (lf 112157300195339)) (node (node (lf 18143619768341) (lf 1117015860944044122) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 666609715228344332) (lf 4765294659) (lf 4765294659)) (lf 3187075) (lf 1008923970718318616)) (node (node (lf 11476967587) (lf 134700107087892) (lf 11476967587) (lf 11476967587)) (node (lf 1728595) (lf 6125057705276382412822) (lf 1728595) (lf 1728595)) (lf 3547567) (lf 1035930175722176552))) (node (node (node (lf 1335435) (lf 125358553464916) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 1130507971483648042) (lf 4228243495) (lf 4228243495)) (lf 15369789635) (lf 1105960)) (node (node (lf 1187857) (lf 102261695660090) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 738672804676943880) (lf 16644571321) (lf 16644571321)) (lf 2007251) (lf 1035951068658057312)) (node (node (lf 10404224881745549475850) (lf 16844587016) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1663051) (lf 76970511826956) (lf 1663051) (lf 1663051)) (lf 3178765) (lf 8264916049926136627228)) (node (node (lf 125355399856260) (lf 137998776188950) (lf 125355399856260) (lf 125355399856260)) (node (lf 134155184283858) (lf 999881586957139990) (lf 134155184283858) (lf 134155184283858)) (lf 3473749) (lf 117659287601196))) (node (node (node (lf 11074117765) (lf 16107044954) (lf 11074117765) (lf 11074117765)) (node (lf 91882494582086001678942224) (lf 1130514568956166192) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 135255434215590) (lf 12885426187)) (node (node (lf 12013707411) (lf 8412670172889455689804) (lf 12013707411) (lf 12013707411)) (node (lf 368669) (lf 104457765650440) (lf 368669) (lf 368669)) (lf 8121147479) (lf 864785690750451736)) (node (node (lf 18143888187405) (lf 16442392584) (lf 18143888187405) (lf 18143888187405)) (node (lf 14832738507) (lf 6051225691885624573972) (lf 14832738507) (lf 14832738507)) (lf 3293463) (lf 7822239228152575868956)) (node (node (lf 26940786663461) (lf 1130525562596212762) (lf 26940786663461) (lf 26940786663461)) (node (lf 1108007568553951382) (lf 111063023042592) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375461) (lf 1035922479141044268))) (node (node (node (lf 1400971) (lf 136355548954736) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 134702925660222) (lf 3959873587) (lf 3959873587)) (lf 16175177933) (lf 16107233392)) (node (node (lf 116558702747780) (lf 1026938369496268886) (lf 116558702747780) (lf 116558702747780)) (node (lf 864796144299327662) (lf 96762929217544) (lf 864796144299327662) (lf 864796144299327662)) (lf 206716307161176) (lf 15033171992)) (node (node (lf 14966841503) (lf 1130525561656688652) (lf 14966841503) (lf 14966841503)) (node (lf 14966972619) (lf 6494001592850987663380) (lf 14966972619) (lf 14966972619)) (lf 3408169) (lf 94565113888808)) (node (node (lf 837764100167843978) (lf 16845045792) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1558297154224275482) (lf 828759099599880230) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424627) (lf 112162668904506)))) (node (node (node (node (lf 548883) (lf 116561923440716) (lf 548883) (lf 548883)) (node (lf 1062946280693907620) (lf 134702523793446) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008928926440472734) (lf 122052099637318) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 9060024344)) (node (node (lf 1433745) (lf 1035927976967716918) (lf 1433745) (lf 1433745)) (node (lf 7010591510958326464662) (lf 675621309442588680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 24696987696) (lf 116555346771979)) (node (node (lf 48930482233367) (lf 1026943867457142880) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235375299) (lf 8191020978444014092300) (lf 15235375299) (lf 15235375299)) (lf 3252619) (lf 7114276888)) (node (node (lf 15235080355) (lf 1130488178931875862) (lf 15235080355) (lf 15235080355)) (node (lf 6107619411) (lf 828753600967917590) (lf 6107619411) (lf 6107619411)) (lf 3211591) (lf 1080969471201902632))) (node (node (node (lf 7158066364012550996100) (lf 136353669906516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 138000118366250) (lf 11879702695) (lf 11879702695)) (lf 1876069) (lf 117656804573224)) (node (node (lf 2214731785) (lf 1080966172667363386) (lf 2214731785) (lf 2214731785)) (node (lf 3959775259) (lf 101165136265224) (lf 3959775259) (lf 3959775259)) (lf 2023603) (lf 131948912394251)) (node (node (lf 102815008792731) (lf 138000118136840) (lf 102815008792731) (lf 102815008792731)) (node (lf 99739700883462732043010058) (lf 828753600296828940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3293453) (lf 102265050841116)) (node (node (lf 30239724216359) (lf 1130525562327777302) (lf 30239724216359) (lf 30239724216359)) (node (lf 1761367) (lf 855768595756744730) (lf 1761367) (lf 1761367)) (lf 3277145) (lf 126455380754476))) (node (node (node (lf 22541666230281) (lf 15033253984) (lf 22541666230281) (lf 22541666230281)) (node (lf 132503030849709) (lf 138001461477438) (lf 132503030849709) (lf 132503030849709)) (lf 16712081639) (lf 14362001419)) (node (node (lf 14161207443) (lf 8855401037858544992332) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 122052099178504) (lf 35738356211759) (lf 35738356211759)) (lf 974903) (lf 1008900880973791256)) (node (node (lf 121506572230797) (lf 1130484879725854732) (lf 121506572230797) (lf 121506572230797)) (node (lf 14832738445) (lf 738671705165398036) (lf 14832738445) (lf 14832738445)) (lf 3244315) (lf 8855274910680699322396)) (node (node (lf 1333088032240467976) (lf 138000118136864) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 66526963769431) (lf 5906137120) (lf 66526963769431) (lf 66526963769431)) (lf 3391851) (lf 105565330604086))) (node (node (node (lf 81000833945388945089052676) (lf 8486340043499488362550) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 138001460691006) (lf 12282388643) (lf 12282388643)) (lf 15906480301) (lf 963870384875814966)) (node (node (lf 1252030384833749010) (lf 1117010363385856086) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 860289795624386718) (lf 5906153480) (lf 860289795624386718) (lf 860289795624386718)) (lf 16712130745) (lf 16107044888)) (node (node (lf 53330676293661) (lf 134700106776596) (lf 53330676293661) (lf 53330676293661)) (node (lf 1974479) (lf 8191102047635353419796) (lf 1974479) (lf 1974479)) (lf 3260715) (lf 13690830888)) (node (node (lf 3288703019) (lf 1130496975964553252) (lf 3288703019) (lf 3288703019)) (node (lf 15101305037) (lf 101166210383910) (lf 15101305037) (lf 15101305037)) (lf 3408249) (lf 123157785346106)))) (node (node (node (node (lf 1138821) (lf 125358016593996) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 134701315031078) (lf 1433647) (lf 1433647)) (lf 193520556818520) (lf 105557411430411)) (node (node (lf 1695883) (lf 8412580091001303466042) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 747678904554258440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 974947) (lf 117654858416139)) (node (node (lf 48929945329673) (lf 1117024657037197418) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940565911115702338) (lf 6051225687487578062860) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 3482023) (lf 1117015860944044056)) (node (node (lf 1351717) (lf 1130493676490096662) (lf 1351717) (lf 1351717)) (node (lf 14295916691) (lf 792716002487304214) (lf 14295916691) (lf 14295916691)) (lf 3342663) (lf 7114276904))) (node (node (node (lf 2483101701) (lf 126458199326806) (lf 2483101701) (lf 2483101701)) (node (lf 12819226791) (lf 134702523875376) (lf 12819226791) (lf 12819226791)) (lf 195719848296484) (lf 131950455947304)) (node (node (lf 1187981) (lf 8855355995265201438784) (lf 1187981) (lf 1187981)) (node (lf 1126004372998078618) (lf 82469277843464) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1859795) (lf 1116978477548142616)) (node (node (lf 837755303000948874) (lf 16845832200) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 927853687049044106) (lf 909804096448970764) (lf 927853687049044106) (lf 927853687049044106)) (lf 3260687) (lf 117658213859356)) (node (node (lf 10847144912193109426215) (lf 1130496975293464602) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 52232641372183) (lf 101166075904032) (lf 52232641372183) (lf 52232641372183)) (lf 3440987) (lf 7084387488397454164012))) (node (node (node (lf 1188972293469110281) (lf 15301689444) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 132503030833297) (lf 134703731900490) (lf 132503030833297) (lf 132503030833297)) (lf 1974501) (lf 15033491552)) (node (node (lf 83418980732527781374738436) (lf 8265105231896812109908) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732417495893935570990) (lf 999889283538255880) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 16712130791) (lf 1116987273641295896)) (node (node (lf 120956816408716) (lf 1130493675819008012) (lf 120956816408716) (lf 120956816408716)) (node (lf 5302214727) (lf 999880487445200916) (lf 5302214727) (lf 5302214727)) (lf 3244321) (lf 954848888949997596)) (node (node (lf 90067113590792198824411146) (lf 16845832224) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332287332377) (lf 747687702794911780) (lf 53332287332377) (lf 53332287332377)) (lf 3285391) (lf 12214550582))) (node (node (node (lf 112711552835717) (lf 7896071254737473241142) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 138002265882694) (lf 1499191) (lf 1499191)) (lf 7584178255) (lf 102263641817146)) (node (node (lf 100615985488019) (lf 9150593984532266614870) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356162593) (lf 5682263784414951669772) (lf 35738356162593) (lf 35738356162593)) (lf 2056413) (lf 1116998268757737496)) (node (node (lf 10625756950164750401552) (lf 1103473178103300116) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 16175079629) (lf 738672804677025814) (lf 16175079629) (lf 16175079629)) (lf 3260721) (lf 15033172008)) (node (node (lf 26941055082509) (lf 138001058660388) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738461) (lf 999900283486847014) (lf 14832738461) (lf 14832738461)) (lf 3506553) (lf 131953878499386))))) (node (node (node (node (node (lf 155653) (lf 12885639232) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 137999715713060) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376087639) (lf 999903583229689918) (lf 6376087639) (lf 6376087639)) (lf 3383707)) (node (node (lf 7527046286980775231620) (lf 864791191127326774) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107957927) (lf 1130525565817438282) (lf 101717107957927) (lf 101717107957927)) (lf 876647) (lf 112156226453515)) (node (node (lf 963870385950048390) (lf 1026943867054456922) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953567408) (lf 6493920523659648335884) (lf 12953567408) (lf 12953567408)) (lf 778303) (lf 1080980466318344216)) (node (node (lf 2885984291) (lf 138001058529300) (lf 2885984291) (lf 2885984291)) (node (lf 1974417) (lf 82468069965846) (lf 1974417) (lf 1974417)) (lf 3277119) (lf 16643981352))) (node (node (node (lf 1335431) (lf 117661971955796) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 1130525563401519142) (lf 3154468903) (lf 3154468903)) (lf 6913040483) (lf 10470088732)) (node (node (lf 1695903) (lf 918836585679126586) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 999880487445102600) (lf 136352328261814) (lf 136352328261814)) (lf 2023669) (lf 7114276875)) (node (node (lf 50029725442067) (lf 137998775795720) (lf 50029725442067) (lf 50029725442067)) (node (lf 1468229559387742274) (lf 747674506507845644) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 3260681) (lf 7527046286976412385308)) (node (node (lf 125905692565637) (lf 134702523662358) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933972254741) (lf 999900282413105174) (lf 48933972254741) (lf 48933972254741)) (lf 3375445) (lf 105564659515436))) (node (node (node (lf 4630683653) (lf 15301640282) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446957) (lf 138000521003056) (lf 62126769446957) (lf 62126769446957)) (lf 6912794663) (lf 12483354682)) (node (node (lf 1812127763) (lf 1035933474525855808) (lf 1812127763) (lf 1812127763)) (node (lf 483357) (lf 91262015504392) (lf 483357) (lf 483357)) (lf 2007253) (lf 131948911853592)) (node (node (lf 2214830107) (lf 16442245128) (lf 2214830107) (lf 2214830107)) (node (lf 42336231399437) (lf 675621313871790100) (lf 42336231399437) (lf 42336231399437)) (lf 3211543) (lf 10469851164)) (node (node (lf 1035927981061849222) (lf 137999044624410) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1108007568553951382) (lf 91265370996768) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440993) (lf 9150539918246993887276))) (node (node (node (lf 614411) (lf 136354877866086) (lf 614411) (lf 614411)) (node (lf 1080969475564880016) (lf 138003608961118) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 7181262891) (lf 1106026)) (node (node (lf 116558702747794) (lf 9150593983432754987092) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691372703) (lf 93464394285064) (lf 106115691372703) (lf 106115691372703)) (lf 16577650871) (lf 14227767320)) (node (node (lf 14966579355) (lf 1130507969470382092) (lf 14966579355) (lf 14966579355)) (node (lf 778319) (lf 738671707447132180) (lf 778319) (lf 778319)) (lf 3260711) (lf 1035913683316555804)) (node (node (lf 102815948431523) (lf 16844898336) (lf 102815948431523) (lf 102815948431523)) (node (lf 12691900407449987498008) (lf 101166076330020) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3482023) (lf 131953610063926)))) (node (node (node (node (lf 286731) (lf 12885770304) (lf 286731) (lf 286731)) (node (lf 130304007577741) (lf 1130496976098770982) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008928926440472734) (lf 122058139484248) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506559)) (node (node (lf 1216014783430656010) (lf 9150548930943806783542) (lf 1216014783430656010) (lf 1216014783430656010)) (node (lf 135802505339063) (lf 693631310173929480) (lf 135802505339063) (lf 135802505339063)) (lf 843855) (lf 1080976068271767563)) (node (node (lf 13745439023113) (lf 126450951569498) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 666609715362562060) (lf 5033730115) (lf 5033730115)) (lf 3195139) (lf 1026938369496236056)) (node (node (lf 12013838499) (lf 137998641971220) (lf 12013838499) (lf 12013838499)) (node (lf 5839167571) (lf 6493992586751244533782) (lf 5839167571) (lf 5839167571)) (lf 3178821) (lf 102261695397928))) (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (node (lf 385063) (lf 134701583466538) (lf 385063) (lf 385063)) (lf 15369789603) (lf 100059182333963)) (node (node (lf 1140957193) (lf 1080966172667232314) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 747680004065902600) (lf 1531963) (lf 1531963)) (lf 2007219) (lf 123152416636939)) (node (node (lf 10404368996933625331722) (lf 134701180551176) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 50032947060803) (lf 909804095509102604) (lf 50032947060803) (lf 50032947060803)) (lf 3195149) (lf 8412490002516081475612)) (node (node (lf 125355869642884) (lf 1130514567211335702) (lf 125355869642884) (lf 125355869642884)) (node (lf 134154714497172) (lf 999881586957287446) (lf 134154714497172) (lf 134154714497172)) (lf 3490133) (lf 11543461932))) (node (node (node (lf 11074183301) (lf 16643981402) (lf 11074183301) (lf 11074183301)) (node (lf 91882494649641645491191824) (lf 134701986283568) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 16175128805) (lf 13690830859)) (node (node (lf 14161191059) (lf 9150539935839179931724) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 4563664904) (lf 1564735) (lf 1564735)) (lf 8121147447) (lf 918828887084204056)) (node (node (lf 2214830101) (lf 16845045768) (lf 2214830101) (lf 2214830101)) (node (lf 15906480331) (lf 6125012668180596998164) (lf 15906480331) (lf 15906480331)) (lf 3326231) (lf 7896026204447548293148)) (node (node (lf 22542605918217) (lf 134701180551200) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332287348821) (lf 12348751904) (lf 53332287348821) (lf 53332287348821)) (lf 3391845) (lf 94565114265644))) (node (node (node (lf 1663115) (lf 7084387493895012302902) (lf 1663115) (lf 1663115)) (node (lf 3691405347) (lf 138001460543550) (lf 3691405347) (lf 3691405347)) (lf 16175177901) (lf 16644104312)) (node (node (lf 1237015) (lf 1035945568885227606) (lf 1237015) (lf 1237015)) (node (lf 864796144299327646) (lf 12348751880) (lf 864796144299327646) (lf 864796144299327646)) (lf 25233924214) (lf 15301640216)) (node (node (lf 999903581552459926) (lf 1103464382010146836) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1695949) (lf 828753600833699860) (lf 1695949) (lf 1695949)) (lf 3162411) (lf 12214255656)) (node (node (lf 837765199679471754) (lf 138003608223776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1558297154224209946) (lf 792724798580326438) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506547) (lf 116560715481146)))) (node (node (node (node (lf 548899) (lf 117661435084876) (lf 548899) (lf 548899)) (node (lf 1062946280693907596) (lf 138001058676774) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609909481630) (lf 999910174259609674) (lf 122609909481630) (lf 122609909481630)) (lf 2684551179)) (node (node (lf 1695889) (lf 8855473083357955145782) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925158) (lf 693635708220506120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1974509) (lf 117656804606038)) (node (node (lf 48929945346057) (lf 1080987063388291168) (lf 48929945346057) (lf 48929945346057)) (node (lf 124258908455107) (lf 675616912067182604) (lf 124258908455107) (lf 124258908455107)) (lf 3293443) (lf 136347495645208)) (node (node (lf 12013887651) (lf 134700240994326) (lf 12013887651) (lf 12013887651)) (node (lf 6107586579) (lf 747680006213517334) (lf 6107586579) (lf 6107586579)) (lf 3227975) (lf 1117004865827602472))) (node (node (node (lf 1089541) (lf 14362034262) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 1130514568553513002) (lf 12819243183) (lf 12819243183)) (lf 195719848542276) (lf 123154362794024)) (node (node (lf 3288473609) (lf 8265060184905422045248) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 855766396733407240) (lf 34638576050203) (lf 34638576050203)) (lf 2056419) (lf 85764591550488)) (node (node (lf 6862900449933387776138) (lf 134701985955848) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 99740291179273090748661770) (lf 7453250294686092181516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3162383) (lf 105563585773596)) (node (node (lf 56628540153895) (lf 137999044313114) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232775721031) (lf 828753601236353050) (lf 52232775721031) (lf 52232775721031)) (lf 3342681) (lf 11543593004))) (node (node (node (lf 9740061028098951421956) (lf 131956428636256) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 132504104607919) (lf 16443179076) (lf 132504104607919) (lf 132504104607919)) (lf 1974503) (lf 14362435670)) (node (node (lf 14161240211) (lf 1008918473831350348) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 90164517175304) (lf 4362592311) (lf 4362592311)) (lf 7986798679) (lf 1026915279751708696)) (node (node (lf 121506572181645) (lf 1130485979237498892) (lf 121506572181645) (lf 121506572181645)) (node (lf 15906480269) (lf 747678904554356756) (lf 15906480269) (lf 15906480269)) (lf 3277083) (lf 8265006121918684200988)) (node (node (lf 1400875) (lf 134701985955872) (lf 1400875) (lf 1400875)) (node (lf 53332287348761) (lf 122052099489824) (lf 53332287348761) (lf 53332287348761)) (lf 3441003) (lf 112162400469046))) (node (node (node (lf 81000834017446539126980612) (lf 837769593363054646) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1130525565012131902) (lf 12282388627) (lf 12282388627)) (lf 1080994217999302828) (lf 1008906381149601846)) (node (node (lf 1252047977019793426) (lf 8412724221582542372950) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1581121) (lf 122052099489800) (lf 1581121) (lf 1581121)) (lf 136905708437688) (lf 16643981336)) (node (node (lf 53328528744465) (lf 137998641659924) (lf 53328528744465) (lf 53328528744465)) (node (lf 1843405) (lf 101165002588180) (lf 1843405) (lf 1843405)) (lf 3309867) (lf 14227767336)) (node (node (lf 26941055131661) (lf 1103478676735262756) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101304989) (lf 101166210400294) (lf 15101304989) (lf 15101304989)) (lf 3424633) (lf 125356808634426)))) (node (node (node (node (lf 1204357) (lf 126457528238156) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 137999849914406) (lf 3288719403) (lf 3288719403)) (lf 1585320401457315872) (lf 126452897726488)) (node (node (lf 1302663) (lf 8486367067296275890234) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 765693303332175880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 974931) (lf 1080981565829988363)) (node (node (lf 48930482233353) (lf 134699569741832) (lf 48930482233353) (lf 48930482233353)) (node (lf 11953868503918561476612) (lf 6125012663782550487052) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 3514795) (lf 136347495776280)) (node (node (lf 55528088969251) (lf 1130494776001740822) (lf 55528088969251) (lf 55528088969251)) (node (lf 14430134467) (lf 792716003695263766) (lf 14430134467) (lf 14430134467)) (lf 3195211) (lf 126450951569448))) (node (node (node (lf 4630585349) (lf 14362165334) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 138001058758704) (lf 1450033) (lf 1450033)) (lf 15906676963) (lf 11543830572)) (node (node (lf 1450129) (lf 8265105220901695832128) (lf 1450129) (lf 1450129)) (node (lf 1126004372998013082) (lf 999881586956746760) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1728691) (lf 94560953106456)) (node (node (lf 837756402512576650) (lf 134702925594632) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 113263389532298) (lf 675621310113693716) (lf 113263389532298) (lf 113263389532298)) (lf 3293455) (lf 10469720092)) (node (node (lf 10847144912193109418018) (lf 1130500273828397082) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 103367511432038939215151126) (lf 90165859352608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473755) (lf 837764095804915756))) (node (node (node (lf 1138699) (lf 131956697071716) (lf 1138699) (lf 1138699)) (node (lf 132504104607889) (lf 138002266783818) (lf 132504104607889) (lf 132504104607889)) (lf 2040037) (lf 15033171979)) (node (node (lf 117108525670547) (lf 9150548947436481200212) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691405495) (lf 101166210138120) (lf 106115691405495) (lf 106115691405495)) (lf 16712130775) (lf 12214255640)) (node (node (lf 990878240020267148) (lf 1130494775330652172) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6375989323) (lf 6125057704176870785044) (lf 6375989323) (lf 6375989323)) (lf 3277089) (lf 963856088204754972)) (node (node (lf 90068884478223274941366282) (lf 138001460477984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526426865689) (lf 747687704002871332) (lf 66526426865689) (lf 66526426865689)) (lf 3309935) (lf 123157516910646))) (node (node (node (lf 112711552966797) (lf 864791190053584950) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680295) (lf 16442392646) (lf 34638307680295) (lf 34638307680295)) (lf 7584178223) (lf 1035930177937129530)) (node (node (lf 118209782145171) (lf 1026938369899003990) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691389105) (lf 666609712812425228) (lf 106115691389105) (lf 106115691389105)) (lf 2007277) (lf 1117004865827602456)) (node (node (lf 10625756967207516209168) (lf 1130494775867523092) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15101173905) (lf 747680004065984534) (lf 15101173905) (lf 15101173905)) (lf 3309873) (lf 15301640232)) (node (node (lf 97318390292645) (lf 1103486373316771876) (lf 97318390292645) (lf 97318390292645)) (node (lf 1826911) (lf 91265371258918) (lf 1826911) (lf 1826911)) (lf 3187075) (lf 136351925076026))))) (node (node (node (node (node (lf 286725) (lf 123158187999296) (lf 286725) (lf 286725)) (node (lf 130303739125901) (lf 1130514568150859812) (lf 130303739125901) (lf 130303739125901)) (node (lf 123710025162959) (lf 122058139484228) (lf 123710025162959) (lf 123710025162959)) (lf 3408255)) (node (node (lf 385041) (lf 9150449851752004452406) (lf 385041) (lf 385041)) (node (lf 101717107957911) (lf 134705073340504) (lf 101717107957911) (lf 101717107957911)) (lf 7181492303) (lf 1008918473160097803)) (node (node (lf 963870386419851398) (lf 1035951066443415642) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953518256) (lf 828743704692031500) (lf 12953518256) (lf 12953518256)) (lf 210014640521278) (lf 1117009263874179096)) (node (node (lf 2886000675) (lf 1103486372243030036) (lf 2886000675) (lf 2886000675)) (node (lf 16175079569) (lf 82469277925398) (lf 16175079569) (lf 16175079569)) (lf 3309887) (lf 837769590141796392))) (node (node (node (lf 1597575) (lf 14227816532) (lf 1597575) (lf 1597575)) (node (lf 4228243499) (lf 1130500274902138922) (lf 4228243499) (lf 4228243499)) (lf 7181475939) (lf 10469212171)) (node (node (lf 1695919) (lf 963872581952913466) (lf 1695919) (lf 1695919)) (node (lf 16644513974) (lf 693636807732150280) (lf 16644513974) (lf 16644513974)) (lf 2056437) (lf 9329000538)) (node (node (lf 50031738724379) (lf 137999044263944) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468229559387799623) (lf 101164465258508) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 3293449) (lf 7822194192156302082076)) (node (node (lf 94569074278532) (lf 138001058545686) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522516036) (lf 855766398478565398) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3391829) (lf 112161729380396))) (node (node (node (lf 4630814725) (lf 15435874394) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446953) (lf 134701986136112) (lf 62126769446953) (lf 62126769446953)) (lf 15504007335) (lf 12482723851)) (node (node (lf 10134659219) (lf 8855473088855513284672) (lf 10134659219) (lf 10134659219)) (node (lf 532525) (lf 96760244731912) (lf 532525) (lf 532525)) (lf 991351) (lf 11543085080)) (node (node (lf 15944730714125) (lf 16844898312) (lf 15944730714125) (lf 15944730714125)) (node (lf 182524098199564) (lf 8191029990041315360788) (lf 182524098199564) (lf 182524098199564)) (lf 3227927) (lf 131951865233436)) (node (node (lf 1035927981531652230) (lf 1130514567479771162) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 135254360342678) (lf 999892582073188384) (lf 135254360342678) (lf 135254360342678)) (lf 3490145) (lf 8265105209906579554348))) (node (node (node (lf 1155211) (lf 16107044970) (lf 1155211) (lf 1155211)) (node (lf 1080969475564863632) (lf 134702925643838) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1630361895557480490) (lf 868363)) (node (node (lf 116558232961156) (lf 1026937270387376212) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911309471) (lf 999892582073188360) (lf 105015911309471) (lf 105015911309471)) (lf 1117028512710705334) (lf 14362001432)) (node (node (lf 12819095703) (lf 137998105100300) (lf 12819095703) (lf 12819095703)) (node (lf 1695947) (lf 738671708655091732) (lf 1695947) (lf 1695947)) (lf 3309863) (lf 11543085096)) (node (node (lf 783720904639398026) (lf 138002265882656) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232909840411) (lf 999889283538681892) (lf 52232909840411) (lf 52232909840411)) (lf 3359091) (lf 136351656640566)))) (node (node (node (node (lf 548875) (lf 131954281152576) (lf 548875) (lf 548875)) (node (lf 130303739076749) (lf 1103478676869480486) (lf 130303739076749) (lf 130303739076749)) (node (lf 123160269340830) (lf 122052099489860) (lf 123160269340830) (lf 123160269340830)) (lf 3539327)) (node (node (lf 1187975) (lf 100062672404534) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 76967961526280) (lf 101717107859607) (lf 101717107859607)) (lf 13503521123394619293742) (lf 963886877550231636)) (node (node (lf 48929945346069) (lf 1080990361923141722) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 7453151215494289850380) (lf 5033746499) (lf 5033746499)) (lf 3219847) (lf 1117010363385823256)) (node (node (lf 11476983971) (lf 1130514567077117972) (lf 11476983971) (lf 11476983971)) (node (lf 6107603027) (lf 738672808166719510) (lf 6107603027) (lf 6107603027)) (lf 3195205) (lf 1080966172666970152))) (node (node (node (lf 1597587) (lf 14227947604) (lf 1597587) (lf 1597587)) (node (lf 516143) (lf 138000118349866) (lf 516143) (lf 516143)) (lf 15504007331) (lf 105562176487464)) (node (node (lf 2214731789) (lf 1035930175990972474) (lf 2214731789) (lf 2214731789)) (node (lf 4228341803) (lf 765694402843820040) (lf 4228341803) (lf 4228341803)) (lf 2056439) (lf 1080987063388209163)) (node (node (lf 10404369013426366930954) (lf 137999715434504) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 58829979623499) (lf 76971719786508) (lf 58829979623499) (lf 58829979623499)) (lf 3244301) (lf 8855211860285916020764)) (node (node (lf 1368103) (lf 134700241453078) (lf 1368103) (lf 1368103)) (node (lf 1098999269653364884) (lf 738675003700281370) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3359063) (lf 123156845821996))) (node (node (node (lf 1237127) (lf 125359358771296) (lf 1237127) (lf 1237127)) (node (lf 91882494649641645491159056) (lf 1130525564072607792) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 16711999717) (lf 14228185172)) (node (node (lf 10403111059) (lf 8412679180088710447180) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 4697882632) (lf 35738356244535) (lf 35738356244535)) (lf 974951) (lf 954857684640038936)) (node (node (lf 86322065875085) (lf 138003608223752) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758980237) (lf 7010456383720266088468) (lf 13758980237) (lf 13758980237)) (lf 3490073) (lf 8264961085922410414108)) (node (node (lf 26940786663433) (lf 137999715434528) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526426882133) (lf 122058139484192) (lf 66526426882133) (lf 66526426882133)) (lf 3457381) (lf 9150593961442522431532))) (node (node (node (lf 1155085) (lf 837769592289312822) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 1130514569895690302) (lf 3691405331) (lf 3691405331)) (lf 15906676941) (lf 16643981323)) (node (node (lf 47830433718291) (lf 117654858448982) (lf 47830433718291) (lf 47830433718291)) (node (lf 864796144299262110) (lf 122058139484168) (lf 864796144299262110) (lf 864796144299262110)) (lf 206716307161176) (lf 15435874328)) (node (node (lf 35736342732825) (lf 1130485979774369812) (lf 35736342732825) (lf 35736342732825)) (node (lf 16174932173) (lf 7010510426915794632724) (lf 16174932173) (lf 16174932173)) (lf 3195179) (lf 12482723880)) (node (node (lf 1417261) (lf 1103473179177041956) (lf 1417261) (lf 1417261)) (node (lf 1558295504352788506) (lf 792724799788285990) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3252619) (lf 117660227125306)))) (node (node (node (node (lf 9518817198302440800260) (lf 13690945612) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1062944631225090188) (lf 1103486373450989606) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1843297) (lf 1105944)) (node (node (lf 1302667) (lf 9150620988537844842550) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 81366008102920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175177905) (lf 1035945571099918422)) (node (node (lf 18143619751945) (lf 1117019159479009382) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530505150531) (lf 675616915825278988) (lf 55530505150531) (lf 55530505150531)) (lf 3318163) (lf 1026943867054456856)) (node (node (lf 15235113123) (lf 137998775877654) (lf 15235113123) (lf 15235113123)) (node (lf 14430150867) (lf 747680007421476886) (lf 14430150867) (lf 14430150867)) (lf 3260743) (lf 1117010363385823272))) (node (node (node (lf 872488965) (lf 123159664394326) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 138000118513706) (lf 11745452199) (lf 11745452199)) (lf 195719848542244) (lf 126452897726504)) (node (node (lf 3288604689) (lf 8486421113790339317824) (lf 3288604689) (lf 3288604689)) (node (lf 105015911211163) (lf 82467935666184) (lf 105015911211163) (lf 105015911211163)) (lf 2056403) (lf 774704900767711256)) (node (node (lf 711654513434574986) (lf 138000520839176) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 99740291233317385855918090) (lf 7453340366678639755276) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3211535) (lf 112160655638556)) (node (node (lf 10846928735012546469922) (lf 1130493676758532122) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 52232775720983) (lf 747687700647411744) (lf 52232775720983) (lf 52232775720983)) (lf 3359067) (lf 131952938975276))) (node (node (node (lf 1188963496839159812) (lf 136354475212896) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 106114751766673) (lf 16443179078) (lf 106114751766673) (lf 106114751766673)) (lf 2040039) (lf 1106010)) (node (node (lf 1220629) (lf 8855446073854818779212) (lf 1220629) (lf 1220629)) (node (lf 34638576148527) (lf 90164651393032) (lf 34638576148527) (lf 34638576148527)) (lf 7986798647) (lf 1035922479140667416)) (node (node (lf 86321998758028) (lf 1130488178260787212) (lf 86321998758028) (lf 86321998758028)) (node (lf 1062970472097464460) (lf 855765297221861396) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3178785) (lf 9150449837458353291292)) (node (node (lf 58827026571307) (lf 138000520839200) (lf 58827026571307) (lf 58827026571307)) (node (lf 66526426882073) (lf 122052099637280) (lf 66526426882073) (lf 66526426882073)) (lf 3457387) (lf 116560447045686))) (node (node (node (lf 112711552868493) (lf 9150422830154240180278) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824099) (lf 16844898372) (lf 12550824099) (lf 12550824099)) (lf 7584178279) (lf 1080963975187660854)) (node (node (lf 1252047979033067543) (lf 8486511197877514797142) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4362592305) (lf 122052099637256) (lf 4362592305) (lf 4362592305)) (lf 2056379) (lf 102260621656088)) (node (node (lf 53330676293657) (lf 1103472078591655956) (lf 53330676293657) (lf 53330676293657)) (node (lf 1974477) (lf 999880487445659668) (lf 1974477) (lf 1974477)) (lf 3178801) (lf 14362001448)) (node (node (lf 3020251173) (lf 1130500274499485732) (lf 3020251173) (lf 3020251173)) (node (lf 14832804045) (lf 909828290939273254) (lf 14832804045) (lf 14832804045)) (lf 3449251) (lf 126456320278586)))) (node (node (node (node (lf 1335429) (lf 13691076684) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 134701315047462) (lf 3288719399) (lf 3288719399)) (lf 193520556769312) (lf 9060565016)) (node (node (lf 1433735) (lf 864793390150582330) (lf 1433735) (lf 1433735)) (node (lf 136902151184567) (lf 792714901499052040) (lf 136902151184567) (lf 136902151184567)) (lf 811091) (lf 123151745499147)) (node (node (lf 10330573015638421454868) (lf 137998104625160) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11953940561512599404548) (lf 7010456379322219577356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 3178761) (lf 10469310492)) (node (node (lf 55528357437477) (lf 1130496975025029142) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430134419) (lf 8191147084731138834454) (lf 14430134419) (lf 14430134419)) (lf 3260747) (lf 131948912394280))) (node (node (node (lf 1409392645) (lf 131955757547606) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622121) (lf 1103486374122078256) (lf 35737416622121) (lf 35737416622121)) (lf 15906676901) (lf 11543085067)) (node (node (lf 1204243) (lf 105560230543424) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 84664543035400) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 9224480056518695862450) (lf 327704)) (node (node (lf 1286173) (lf 138001460477960) (lf 1286173) (lf 1286173)) (node (lf 112163810721930) (lf 6051207677487115059220) (lf 112163810721930) (lf 112163810721930)) (lf 3326223) (lf 123155772080156)) (node (node (lf 127005875298467) (lf 138001058578458) (lf 127005875298467) (lf 127005875298467)) (node (lf 103367511432038939215052822) (lf 999889283538255904) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3490139) (lf 8265006130714777223212))) (node (node (node (lf 106507) (lf 136354743648356) (lf 106507) (lf 106507)) (node (lf 864788446912544912) (lf 16443179096) (lf 864788446912544912) (lf 864788446912544912)) (lf 2040049) (lf 15301640203)) (node (node (lf 117108525670533) (lf 1117009263874228308) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691405487) (lf 91264163037192) (lf 106115691405487) (lf 106115691405487)) (lf 16712130743) (lf 12482723864)) (node (node (lf 120956816359564) (lf 1130496974353940492) (lf 120956816359564) (lf 120956816359564)) (node (lf 647243) (lf 6272631656766815633428) (lf 647243) (lf 647243)) (lf 3178789) (lf 85769021243420)) (node (node (lf 90068884532267570048622602) (lf 16442228768) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66526963769369) (lf 792723699068698660) (lf 66526963769369) (lf 66526963769369)) (lf 3408241) (lf 125356540198966))) (node (node (node (lf 6346382602072256233604) (lf 8265006136212335362102) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 16845045830) (lf 34638307581975) (lf 34638307581975)) (lf 925799) (lf 1035930178205564986)) (node (node (lf 118209782210711) (lf 1035945569153761366) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115624272048) (lf 6051198665889813790732) (lf 106115624272048) (lf 106115624272048)) (lf 2007261) (lf 963886874261880856)) (node (node (lf 10625756967207516176400) (lf 1130496974890811412) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 16174915729) (lf 101165136347158) (lf 16174915729) (lf 16174915729)) (lf 3359031) (lf 15435874344)) (node (node (lf 97318390292621) (lf 1130507971080994852) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332690034775) (lf 999890383050309670) (lf 53332690034775) (lf 53332690034775)) (lf 3219847) (lf 112163071557696))))) (node (node (node (node (node (lf 548869) (lf 125357211287616) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 134701180977188) (lf 97318390243469) (lf 97318390243469)) (node (lf 123710025162911) (lf 122058139484230) (lf 123710025162911) (lf 123710025162911)) (lf 3441023)) (node (node (lf 385035) (lf 8265105215404137693238) (lf 385035) (lf 385035)) (node (lf 105015777091751) (lf 138003608223832) (lf 105015777091751) (lf 105015777091751)) (lf 876623) (lf 1026932871938015243)) (node (node (lf 7896026205551422750854) (lf 1080987063388209242) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 7010429357724455305228) (lf 1597507) (lf 1597507)) (lf 3162371) (lf 117653784674328)) (node (node (lf 11208532131) (lf 1130507970007253012) (lf 11208532131) (lf 11208532131)) (node (lf 1080987069697327248) (lf 999881586956828694) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3350935) (lf 102260621656104))) (node (node (node (lf 1204363) (lf 123159530176596) (lf 1204363) (lf 1204363)) (node (lf 385067) (lf 138001058709546) (lf 385067) (lf 385067)) (lf 7181492323) (lf 10470121500)) (node (node (lf 7600842271574581133446) (lf 1035930175722438714) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 82465519747080) (lf 136352328261814) (lf 136352328261814)) (lf 2007267) (lf 131948912263179)) (node (node (lf 50031738707987) (lf 16441933832) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027736550504854511682) (lf 855760899175350284) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 3326217) (lf 774704903854850076)) (node (node (lf 125355869642914) (lf 1130507970141470742) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531272257522515988) (lf 999881586957123606) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3424597) (lf 116559775957036))) (node (node (node (lf 10000375941) (lf 868442) (lf 10000375941) (lf 10000375941)) (node (lf 91880723694654925561987088) (lf 138000521019440) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 16577781927) (lf 12483387450)) (node (node (lf 10403094675) (lf 1080969471202246720) (lf 10403094675) (lf 10403094675)) (node (lf 532509) (lf 12348293128) (lf 532509) (lf 532509)) (lf 8121147495) (lf 837764092583575576)) (node (node (lf 1946378261) (lf 138002265882632) (lf 1946378261) (lf 1946378261)) (node (lf 1495237412451287052) (lf 693635708623208468) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3277079) (lf 136349911810076)) (node (node (lf 8486322024707295297670) (lf 137999044771866) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135254830145686) (lf 12348588064) (lf 135254830145686) (lf 135254830145686)) (lf 3514795) (lf 9150548925446248644652))) (node (node (node (lf 1269899) (lf 16643981418) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 138001460527166) (lf 1466419) (lf 1466419)) (lf 16175177957) (lf 1138794)) (node (node (lf 954848892909928580) (lf 1117009263874359380) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7084410014100092207262) (lf 96761721257992) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 2039929) (lf 737304)) (node (node (lf 14966579351) (lf 1130514566540247052) (lf 14966579351) (lf 14966579351)) (node (lf 1827023) (lf 8191093040436098662420) (lf 1827023) (lf 1827023)) (lf 3326247) (lf 1035922479140667432)) (node (node (lf 837765199746654346) (lf 16442392608) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1558297154224275530) (lf 828755801064947750) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391859) (lf 105565599039546)))) (node (node (node (node (lf 286739) (lf 136352327729216) (lf 286739) (lf 286739)) (node (lf 792728653582860428) (lf 1130500274633703462) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123160269275294) (lf 999910174259494982) (lf 123160269275294) (lf 123160269275294)) (lf 85771235328024)) (node (node (lf 1302673) (lf 1080963973643976758) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 76971719622664) (lf 105015642742935) (lf 105015642742935)) (lf 1974385) (lf 1035944471588290644)) (node (node (lf 18143619768329) (lf 8486529217773582450784) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 666609716570521612) (lf 14161633475) (lf 14161633475)) (lf 3227907) (lf 123151745499160)) (node (node (lf 12013854883) (lf 1130525562193559572) (lf 12013854883) (lf 12013854883)) (node (lf 5704933395) (lf 6494001593950499291158) (lf 5704933395) (lf 5704933395)) (lf 3162439) (lf 105560230330408))) (node (node (node (lf 1597603) (lf 131955623329876) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 134701583482922) (lf 11879702699) (lf 11879702699)) (lf 1035953273856082082) (lf 116557292929064)) (node (node (lf 3288473613) (lf 8855473085556978401338) (lf 3288473613) (lf 3288473613)) (node (lf 4228341787) (lf 792716001010696200) (lf 4228341787) (lf 4228341787)) (lf 2023635) (lf 1080989262411497483)) (node (node (lf 10404369013426299748362) (lf 137999849668616) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 58829979639883) (lf 999876089398689804) (lf 58829979639883) (lf 58829979639883)) (lf 3260685) (lf 100066027552796)) (node (node (lf 30239321546787) (lf 137998776336406) (lf 30239321546787) (lf 30239321546787)) (node (lf 134155184283796) (lf 747682203089240090) (lf 134155184283796) (lf 134155184283796)) (lf 3178841) (lf 125355869110316))) (node (node (node (lf 1368199) (lf 126458870415456) (lf 1368199) (lf 1368199)) (node (lf 106114751783085) (lf 134702926594110) (lf 106114751783085) (lf 106114751783085)) (lf 1892581) (lf 14362402902)) (node (node (lf 12013723795) (lf 963882477557563468) (lf 12013723795) (lf 12013723795)) (node (lf 4362592315) (lf 5905842184) (lf 4362592315) (lf 4362592315)) (lf 974935) (lf 963864884028997656)) (node (node (lf 121506572230805) (lf 1103463281961631756) (lf 121506572230805) (lf 121506572230805)) (node (lf 121509793849485) (lf 693635712381304852) (lf 121509793849485) (lf 121509793849485)) (lf 3195163) (lf 8486322014807327686684)) (node (node (lf 26940786647049) (lf 137999849668640) (lf 26940786647049) (lf 26940786647049)) (node (lf 48934106603545) (lf 104459510726688) (lf 48934106603545) (lf 48934106603545)) (lf 3506533) (lf 1080958476085968940))) (node (node (node (lf 80999653353768227677749252) (lf 8412553067204515938358) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 134702925807678) (lf 12550856883) (lf 12550856883)) (lf 15906676909) (lf 954863185621057590)) (node (node (lf 47832447000599) (lf 1080981565830021206) (lf 47832447000599) (lf 47832447000599)) (node (lf 864796144030826654) (lf 104459510726664) (lf 864796144030826654) (lf 864796144030826654)) (lf 25233924184) (lf 868376)) (node (node (lf 53328528777241) (lf 1130488178797658132) (lf 53328528777241) (lf 53328528777241)) (node (lf 1843407) (lf 747678907909849108) (lf 1843407) (lf 1843407)) (lf 3244331) (lf 12885426216)) (node (node (lf 26941055131685) (lf 1130494776941264932) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101305045) (lf 855785095410728998) (lf 15101305045) (lf 15101305045)) (lf 3375481) (lf 12482986042)))) (node (node (node (node (lf 1106053) (lf 123158993305676) (lf 1106053) (lf 1106053)) (node (lf 1062946280693858444) (lf 1130507971215212582) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332690018337) (lf 100064618266648)) (node (node (lf 1433739) (lf 864793389076840506) (lf 1433739) (lf 1433739)) (node (lf 9076626847213796245654) (lf 738671705165299720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1974449) (lf 1035945568885194763)) (node (node (lf 48930482233365) (lf 9150666050922397696102) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042086981) (lf 8191029985643268849676) (lf 55531042086981) (lf 55531042086981)) (lf 3350935) (lf 1080987063388209176)) (node (node (lf 8338730055520019054755) (lf 1103472078725873686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916739) (lf 8191102048734865047574) (lf 14295916739) (lf 14295916739)) (lf 3293511) (lf 126450683035688))) (node (node (node (lf 1409359877) (lf 125358687682646) (lf 1409359877) (lf 1409359877)) (node (lf 12819226795) (lf 1130525563669954602) (lf 12819226795) (lf 12819226795)) (lf 1603336999258325028) (lf 126450682626059)) (node (node (lf 11879456909) (lf 918839884214009920) (lf 11879456909) (lf 11879456909)) (node (lf 1126004372998078634) (lf 82468069883912) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2056371) (lf 10469212184)) (node (node (lf 837756402579759242) (lf 16443179016) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 99740291233317385788735498) (lf 999876089399001100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3244303) (lf 116558702215196)) (node (node (lf 10847144907794660253730) (lf 1130494776270176282) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 48934106488855) (lf 792723697592205344) (lf 48934106488855) (lf 48934106488855)) (lf 3391835) (lf 136350985551916))) (node (node (node (lf 1188972292932182020) (lf 126459138850916) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 132504104607917) (lf 16845832262) (lf 132504104607917) (lf 132504104607917)) (lf 16712081637) (lf 737291)) (node (node (lf 46731190542357) (lf 1080976068272013388) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 90165859352584) (lf 4228341815) (lf 4228341815)) (lf 7986667575) (lf 1080958476085461016)) (node (node (lf 120956816408724) (lf 137998104789004) (lf 120956816408724) (lf 120956816408724)) (node (lf 1695823) (lf 81369766297620) (lf 1695823) (lf 1695823)) (lf 3211553) (lf 7896161312436369653788)) (node (node (lf 58827831877675) (lf 16443179040) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769429) (lf 828753601907441700) (lf 66526963769429) (lf 66526963769429)) (lf 3506539) (lf 117659958689846))) (node (node (node (lf 95118293049477) (lf 7822284278442500816950) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824083) (lf 16442392644) (lf 12550824083) (lf 12550824083)) (lf 925803) (lf 1080963973643681803)) (node (node (lf 1252047979033059346) (lf 8855446079352376918102) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4362592289) (lf 5534689831825006821388) (lf 4362592289) (lf 4362592289)) (lf 2056429) (lf 1080969471201902616)) (node (node (lf 10625612834976674545680) (lf 1130493676355878932) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1679505) (lf 693636811892932630) (lf 1679505) (lf 1679505)) (lf 3244337) (lf 737320)) (node (node (lf 24741897609229) (lf 134702523777060) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832803997) (lf 101166210547750) (lf 14832803997) (lf 14832803997)) (lf 3473785) (lf 12483117114)))) (node (node (node (node (lf 1597573) (lf 131955086458956) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 137999849930790) (lf 4228259887) (lf 4228259887)) (lf 15101321437) (lf 131950455947288)) (node (node (lf 1695879) (lf 8855301948771138011194) (lf 1695879) (lf 1695879)) (node (lf 12886417590) (lf 855765297221763080) (lf 12886417590) (lf 12886417590)) (lf 679987) (lf 126452897726554)) (node (node (lf 1269787) (lf 134700106678280) (lf 1269787) (lf 1269787)) (node (lf 1468220762757849154) (lf 7453178237092054122508) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 3211529) (lf 85769020833820)) (node (node (lf 10773096719422698307588) (lf 1103478675795738646) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1744981) (lf 909828289865531414) (lf 1744981) (lf 1744981)) (lf 3375437) (lf 100067101294636))) (node (node (node (lf 2483134469) (lf 136353804124246) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605737) (lf 1130507971886301232) (lf 35737416605737) (lf 35737416605737)) (lf 1099008066820260004) (lf 11543863340)) (node (node (lf 1543675923) (lf 1080969471202115648) (lf 1543675923) (lf 1543675923)) (node (lf 532539) (lf 84668301131784) (lf 532539) (lf 532539)) (lf 2040053) (lf 105557411561496)) (node (node (lf 18143888236565) (lf 16442228744) (lf 18143888236565) (lf 18143888236565)) (node (lf 113263322349706) (lf 6124994653782087483412) (lf 113263322349706) (lf 113263322349706)) (lf 3195157) (lf 125354795368476)) (node (node (lf 819750800901554310) (lf 1130507970409906202) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 135254830145746) (lf 792724797103849504) (lf 135254830145746) (lf 135254830145746)) (lf 3318163) (lf 864785693569187884))) (node (node (node (lf 221195) (lf 15435907174) (lf 221195) (lf 221195)) (node (lf 1080969475564880044) (lf 16845832280) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 136355549855972) (lf 15436144742)) (node (node (lf 85771907383428) (lf 8412724220483030745172) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405471) (lf 91265370996744) (lf 106115691405471) (lf 106115691405471)) (lf 16577781975) (lf 12885426200)) (node (node (lf 10671579287) (lf 1130500272888872972) (lf 10671579287) (lf 10671579287)) (node (lf 6375989319) (lf 6493992585651732906004) (lf 6375989319) (lf 6375989319)) (lf 3162407) (lf 9150593952646429409308)) (node (node (lf 90068884532267569981440010) (lf 16844881952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12691792317210438565912) (lf 792723700276658212) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3441009) (lf 126456051843126))) (node (node (node (lf 7526974222789667537028) (lf 8412580088802280210486) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65425170161703) (lf 138003608223814) (lf 65425170161703) (lf 65425170161703)) (lf 7584145487) (lf 1080966172666970123)) (node (node (lf 819742003734659206) (lf 8855473100950141190230) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115624272048) (lf 6124985642184786214924) (lf 106115624272048) (lf 106115624272048)) (lf 1941725) (lf 1008922871206674456)) (node (node (lf 1335331) (lf 1130500273425743892) (lf 1335331) (lf 1335331)) (node (lf 1974497) (lf 855766396733489174) (lf 1974497) (lf 1974497)) (lf 3522871) (lf 868392)) (node (node (lf 130304007577771) (lf 134701180813348) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510338139) (lf 999895880608301104) (lf 6510338139) (lf 6510338139)) (lf 3416479) (lf 116561118134336))))))
set_option maxRecDepth 524288 in
private def p24938 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4674c5330bf614a2673c4f508ee22b263ac36518e933961ae836114f1145e2cc808b0a2e14f265fc55f0aca142428a851d0b2e32fa671c51119c314dc0454cdf811614cc29b85090a2214742c98cbf997e015a66ec08b064214dc66dc5ed0b25319e633824899b31424299808a99af05fc0f54cd5830a06da669c443061a0c9a63ac06518e933461868ccf87720c9a666c4430641332e62c8237199300ac0f54c6b86c2291a51dc463061a0f9419b472780ce31aa19ac335193a31dc3938a3b144d331e2a280f0996302f40618c87137128ee19a8727047213d40308a3b060a0ba41768279051e05a40b08cb113491e760618ca28f1b1e740eb878c9973014c00180f08497092c0454a3b866a1c9c51d4cb780d61f2e1b280a68e4f327463b8239009e13e427a828705d20bc40df82f3012a028c0b48161005e05fc0c38159067e1f2c4ea89bb12be27d45128a4d149205041f281f70e4d1f2e6638cb70f9607bc0f98958996f281465c8cb6998f13e40ac895d13e226e44e88a33146e07e40a083e50e4d3316661808a9947328c04548c58bda15123c8c8c7090623123c7c78f08ee1e42661c545198317b429b4cb19272088405989d9137a32c408780c3194714e461880f0866b08e419a81870092013c651424b8a76092c2bdc5150af532fe00383209967017c03089b8995f061c652c04903490cd611c84f5066a32923b3c4830f61154e2fd8540866b0cd427b823900ca32bc108804f011e05a40b281610aa601841138cbf0ece06fc1438cb2997f27d44cc89b5139a282405a836312ee322c087892c92ef019409e813f00fa011c4bb47678472019465783350aa6089c030816502d21d9c4ea89a1149a0d8c49a8cbd807202c40878cbb80a6324e0458c6598ca14723b3c23900ca32bc19a8553030605840b480a309ee084402781ef0ece324a65ac3b901ed32c653183630115324e03287cb18ea296a62fc239009e1d9e14381be8aa708e402781bf050e289a19ac4f7047201946578211003a00ac0178c870ece32d404780a302d2020403e833f068204f419a816518bd0cd60158c8702fe13dc11c8caf042201841138cb1192632e44dd8a4d1492030c1b183e508c60cd42a9812a9973073c0f789470f97089c030835d08c61f2c0ed856d0a1a14d404580b513660f944f54c9393ea26d44e68a09140a030c05a8c92996b08e427a82f1050e27e4659ca3b039e24e2658c4f7047232bc10884f519620bc4143828f134932c60158c87005e028c0b48165067e26844cc8991135626c40f7846307ca1f2a62fccb113391d9e27b823900ca32bc1088c5f050e06f43b38cb30f12289a659c01d00ca1e6c23e879d01720dd4040478989ea075c24187888ecf1da4241876698bf00ac643802f003a13dc11c8065195e084427a82e918be0bc4179807d014605a40b2813d067e32cc4d0899d132a26c44cc822100c232d2659c4f7042232c46598cb7844e01845248a0513ca2a0c65ac1ef016a0d8c6344cb389ea118c3b482c10f1532c64e88a25137228dc51980b50442017c0618c9386c60f946494caf89ea06340f54cad85e605da655c4f505f60a1c1744ca9843a13d40458c690a6e0bcc28882e90ac209e40da4ca785e609e41744ca585e20bb414383049947070422781a8994317ec2af4c9f8bfa153a64ec4f709ea084c10b8069046e326264dc217193306240f54c978bf6163a64ac5fd0a69324e095854f0a1a167629a808a8aa7154c2ec859c9913030c6444c9189ea0bb405382f306ae05dc0458c650aa9323e27a813780ce04da646c2f104660c12630c4b7095a0134027829718c1322e061808b191314cc29a85370a12143428885550a9e15140bc812b07fa03ca643c16118b1321606280fe9907144429080589903151c2ec856298ff03c40298c7d8a8217ec28e4c7b8aae17f429f4c798c06179263bc4f5035701a40d54c75869a0cea1e3c06b078d31ce28a85648ba317fc2e84c71851203fa637c5650116145429d4c6b89ea31aa0d5c23703cd069e0d3801d035531b60c281b498d7033409d4c69848e319e045857518cb17ec2994c63808e01f2630c4f5013602741784c5f89ea023c04882f098bb013c11c85e1830e06fa28cc5190bc1316e00f802f0349316627a8c5780ce04ea175c4c509d50ba617580a105d131562f784ea98a7130c1fa83a88323063c0c884bc8a370e9c2d584ed0a3617e2628c16f0835313e2628504989b137425f829d09e5312e26284ec9893169c1d34c4789a21412622c39107d1310e1c683a68bd317a425045a78bea169a2a6c51b0a99168e2d185b58c0616d2620c5b50c0617ba2d6c6030b59096e27a82b9057609d40f2425384b6094c0534c3f805600b421743bb89ae0f4c07783ba987b08d40f24c3b89d230e620c85c38be617d42e14c3787160e920c5c18b03120af2064c0c901bd30d606f802b03510af627a82bc98671654618c5d90a8d30be04c809f00610f1e1b4833e81c3031407043c1878e12bc1e0441f883e1402206c94707ca2532204c40d01461022616c367081d30ae2388c29896a12a4613c3f90a0130962758435184717c42e5c5ff0b95308625a84a908e2307e1f88500983b0cb41f64c1b8c06180260cc0d30269305e1cb8399006111ee23c847b0115071e0c68235038d30561fe839107cd) (q (ReplayFast.packedGroup 6 0x23c05084f7042a2734656825c9afb088c0c280610a72158c242c08b090a06ea6bdc4f50466344a6bcc0c300c20acc13e81291aa623142a84d779a3a227264ac015011632542854c998236297a4fac4f513ea28940348c989ab706246ad4d75867e28126b9c593063d35c619f8a489adf06241094d6d818a14422ccc5870b3135ae10c8d671ad3089c5054d6780ca13d40fe81e699d333a40454d658162273a6b1c0c1017e26dc393899a9ac328941598a3e9abf01a469a4d5d827a050467789609ab713d403481fb03d1252e085894a9ab30a1c1814d57856604a26aac0ab00de01543c5852c9aa7030c0784d5187220ff41f44d4f89ea353a302c04f0c09353e0b0823305d935361c683a49a9701840ec4d4998b2031c0ae49af80ce13e427a801b009601244d74d43845e07aa69ac4f51a6935064e38d411a861bba6a3c53b0a62022c1ad835f1a2227926a1c16102c6350c4ed8d458a0627aa6a1c161021e18346934d41938e32a43774d3f816205dc07888c50ab132a662c80c70e4e32a44b6894b822a26522dbc94b0b6d271e4e389249a7b164c19049c78dde26cc08d89c68ae715cc2df85309a77125c1314d39936a34de05b820704b933be03280b7040e33ba69ac18d046a07aa289c573002a16fc289460d8e4e1832699c231037d34c60458c6598ca01524d7c15d0271252e4a589950236248a4a5c113022224a22dbc9af13d2043c4a542818fc216dc16b82809a5f140c4e4460d82c6140c4d8451b871a0f6c28d4605846217822dbc4f50fed0a0627a82810fed162627a82fb05d10a0614087e082f705ec507457f8c0a15f62ff85b6850315f44338281108e134427c857f0b12183428283fb07fe1084428428184d213443bf8281036634b622a885e8afb1344134877f096612b427585ef0c0615f414081ad0366112442f4d2b8836170c27645f38bea17ca694c53b0115349e4df8727134d349639389bc8b4b17fc2d24d23867e29b268fc1eb1451347617984f51a3e34723dfc4f51a451eee27a87bb059e1efa691cd1f1139348617d89bc9a3f0b5c16788829a3b0b4c4394d1b899e10042824d1799f629b267bc06709ea33da689c16105e133de0f481e70056028462c472782be1c9a0a6c06709ea0532658c06709ea00d401b8963130e0536063814d027132a6087810b12e518063018601189d14fe29f85fd0a3d1e263c4876498e326e423189c48f1308ec19a848d1426073449c440d881a2492360c21b043a282a359ca37146232c465a461386be287a2edc4f502ca0a24178456b839e27ba28ac08f012a318a288c04d02ca31c2246c23b0919122e29c85630116122c0dd450d83b6022c64a856c8a1317ec2b5448d8f1205ec04b8509091a0d844a2448d82f6025c3c48509016a0884309893100c2022c3cd85350a76143428a856d0bb614440f9848d123914461108061011614dc28885610a6a14342b6818509ea076c4a28443037611dc13c824b05e60ba2246c2210d66090463a894708c6123422189448d67061403081db08c631d44a3461389ea01a411b81e703d607b464e8201005605fc3598c871952017c4924509816a13d40e6850900d208dc0f381eb193a008c015802f190e1b0468a805f0c26043c4c846c186ae0d741b1833f150602e40b480a68a13073405a8d171a260d5c1ae8361146233dc284851d1a3226ac08784870d81346667d89a9006a043c0294d1780c2184c087899c9a27073405a8221011614cc29b85090a2214742b0879b133a043c02986c1000a120c0db479b8442022c29b85110ac214cc28485751a251e260bd8221066a12cc25688c31252073422489e306c2110c31b879b1a2a11dc4e8878918cd3456034823709ea079c0f581ed02fe32a2689c4f518da335413c847d05d20bcc1264d11867633ec1a0803500e1343e0c284430375343663681b9088628c2685c5ed0ac124b64ce897d12621c7e08580f08d6707240e6892c812f13d40b2828905d20bc41798097014a08dc46187271966013427c871f1372274407f80c512fa055c498813f039a04543594d098ab21e2e2f685208e3f1c9c38f89b30e4e013407f802d018a0cfc4b78925138a073408a84630d811c7e393804d09f213d407f802d018a0cfc0ab8cf70a1214742aa878b1a12248438f898c9a13342c684478b89ea24a44f2871f839a118c3c58799024a1c7a685c115022e252a684c75d125204fc0bb4cf7844214cc2af808b06c225140e6848b19a91d760e68cf682f7088419a84f51a16016c684804d02ca0a2417482f105e6025c0528237141603fc39389b7139e340c27c802d018a0cfc4bd8157144204fc231875d01160f942998a230a12103c2aa841502f5342619a8ccb80b6342c684405b89ea016c02f8061136e282c0b08cca9a1702cc4974d09866a266c6818221011614cc29b85090a2215542a289cf1a12043c4974d0999fa13d407880f304f20ec417482f302fa105420484011445341e2318a209a0b043c0bb4d0386c2287a680c08b198603da67ec0bd018633f267fc3b10772104c5114cfd990e26da67dc06b06760d344b248c3816a02cc4944791918611f43c84cf988fa092267bc03700a533d6510844314f133ce2fe852a99e326dc22189c298f310d42508c790b9133be024807c99db17f42b64cc199821582675c1410116) (ReplayFast.packedGroup 6 0x17642b8805f0162023c0508185044609740f68d7d03b5121608780b1011e0284658805f1aa6151c2ec85390ac615c430681cd0396331c6b3825d1a6e07b44f88185044612140ed4cc7814227d411182d198d6022a0eac2f3010e13e40ac81d51962017c27c808702b2043c6588d530c1a072c0e685450bda1544061813d01420b44095812907ca331c4fa8a4d03a605a46b04cc78142359c69b8a0913e205a46bc89fc9963043c0588087014232c463f821d044626ec6b389b89963021c05081cd039632c2168c13d021e02c404382d10bb2151c2ad8d5301ea05e41d884150812270c1dc89c885a3043c058852305a20152658cd3913750b4627c808702b231d401c80a1140a18340e682d08c1b043c058822b18fd0b4669b8a4883ab021c08780b1136e354c2a085fb0a3a365450d40878146028404a84b7095a13d4393816102c6021c30682d103aa0a6c6b28a171446273c6cb8d9d141633dc0f581ed005600bc09c833f027a28840318cb105f221b45078d931ace17644ad852f00dd32c60878d971aca05dc69f855b1ac617644bd852f029a01bc4ad41d59abe367c4b9836303a925ce030805d00c6252e4ae81f798ea28ca0eacd5f05a218340b081d514522744058810f045a022c29b81f70bda000c66341f78c1a357c4e8810f016205845148d9f05a2023c050809509ea14cc29b85fb0bda14a42aa854501e2333c05e82f305f204e4512813d04ba36a40f6806e83ab18340b08727012a13d46d181d51296043c4ed8da512e6089401a80c7011604e4299813d0bf614a403781ed03ee36844e641d59b460b44306816103aa000c65880f1044a33120eacda305a2183404a84f503aa04e405e80f10a8e176429c8daa9b4702ac6d141d583aa06b40b081d51b5a04f46cf82d10c1a022c29985371b5217ec2f68d550aaa15140f980f51b4e27526d6c225043628fa0eac13d1b3e07546d18da91b57089c0454da985a2183429985370bf617b42aa854501e203d405f8da51b4f10040bc4da592ae05344b94da3823e3504058895718ea32b623189e483ab04f46af811f1a8201b40558d5503da07540fb808b0a6617ec2aa8cad1b43061c4d781a49b3f357c168860d02c6058404780a1012a13d453989eb146e02c40878061044a367c04585330a6e17ec2f685290aaa151466780f105e60be405e8003017e293409c898f04ba04f40a681ed00de25a26cfc1631b030d8453f42d185a2058c13c80871446357c51b811f1a82028c050809b012a06fc017833f0a57118c54142d18c1a021c0b080a30142025427a8d811aca285c4e7810f0c26365c6ce8a0b19ee07ac0f6802b005e062409c833f13de04f4510806305a217f4295806f12b6359c50782f9043e073c63442d18a6a155c04582d102ed36760438d970c2618344e7810f02c2285c6b28061044a34c26cbc035006e256c0a6897a9b2b00ec02a4d8186c6357c30681611b2a163c2c985950bf617b42ec85290a6e151c6cb8a29044e36026cbcd950b2617b429b8d5f1b3a27440588d9700c608b40454d9d823e35042318d969b370be41264d999abe17844f84d959b2a365e6af82790c1a058405180a10136025427a81bf005600bc09c833f027a27945368a330162043c0308225011614cc2fd855505a605da6cacd5f04f2183408f8d410142026c23181c50882334451845e18142026c2f04d83888207026a3c2f304c53516050809509ea31b40da8cd71339021e3068d45010e06b605888c313a9021e6a280870e4e058425b84ad035a0a6c08f8d4102c602846a381cd039628fc52689d513ea35f42ec85470ab6364c4368cce9a8f021c0b187270146025427a8d83045231fc4a5810f12e627ac0a680c712ae04e402e813d197215942df8d469973028404a84f518da06d466b89d098ff32e42df8565036a003c0028c7e9a8b021c0b180a1012a13d46a28d830452365c6ca89eb021e32e42df856518da06d466b8a36997314942a48cb89b2f35146c18229010e028405880ab12ae05346b3897313a2042c05f8c6d190203c26cacd450a06360a660ccc10371360e043816102c6025427a8cb113b629cc058810f00a6147429085fb0bda15042ac80f101ea02f42008d8290db13d4167886c9a8b02840478d451a75364e2ad8547012a13d408780f101ea02f41fe8d83827204f40bc4d45839636340b182f31b0635146c985031411364e0b18d5b1b23140c51b4d8f93a2356c4e64d8d811e028405880ab139a255c1038d8b892e09826a2c087023e35040b18d7d0bb2151c2ad8d45199f025427a810f199d360e043811f1a82058404a84f513b627f4058810f1ab628a46be85d90a8e156c667c0f102ee02f46c14087823e35040b1816101460254306827d010e276c53981cd039606c40d980b1147e27f46ad8a2900c20d8c231808b14da14dc19f85ed14d60c1c2c98cce9b13023c0508d3a8c1b1c9c0b0860d134d361e231899c9b0b359c4a9451f86be26a2043c1610142025427a827d1962276c058810f00a6147428f85fb0bfa14cc2a0852b1b02021c10e8223147e28a467b8d6703d607b44b1802b00de360e09e81389b0305844ed810f02c629cc6c08987017e03cc1dc8a6a9b0305844ed80b102c629cc051809509ea053406389630272017409e808b06b60d7c6888a6c9aff28fc13e89a0995b))) (q (ReplayFast.packedGroup 6 0x75402f8229096e12b414d85650abe16fc2fd853b0aea0b546bf8303049a11ec3df42d582ce016c4ca80b1010e264402f899b02d2269c11485650b7e14ec04585610bda15bc29882d5133a0614159848703bd0b5604381671322017c4ca80b10142025427a81e71ace07b4306895283ab017c11480a30142025427a8d450aca15842df85ed0a76160404582d9056626740f5802f067e0d744d5405b8142016c0ea852f0ac608a413e85ff0c2621ec055847f1972255c2b08d670bda27442c082d490f709f411485ff0c2611fc65c85650ac216fc2f685250b020b641598d8f10db00e402b479186c2278a23fc61305960c0c23f478583da079a309c087136517fe04389b30396073413e822900be27546c68d8f030a0acc16c85830bb2122a2b1c05b0ac6276a2c4c463145115e611580b3011614cc29b85fb0bda15d42b0824d036e123c23a84410f21158e02d85e713d6075404389b30af2158c04389b300be276417d89d5016627541b18d150f3627422bcc0871366030c02f81cd039627644ea8d8f0bfe1622297c05b010e14bc2f385791365179e0b489da8af3030c02f852f05e6075402d84f513d615e40e681cb0bce0ba44ea8d8f0bff09e46c6822306c634041da89e88bcf362451f457980b614bc179856313b515c62ff85e70941158e0ea805b09ea0ba413c822b01d632e42b285bf0a9216dc6a9452f85e6075402d808708fe26ca242c4f5059e1e1223fc05f04fa08a4075808f014216dc6a985470bb2158c2b88cb9039a072c4ea8d8f04ba061415982d183da07620eac05b139d06c6169886c835f13d443d82d7112d050e2818a1680b707540a181af0362016c13c85891425016e0d881d5028606bc0b48a230c2633f402d8087136e043c05880a11aa634fc2a381410bb2256c29c8d671ad2022a0d8c14303aa06bc0758ccb141d06be0b4810f0162021c0518095090a14bc16885590ab617b42ec850f0a42151429c847f00a607340d881af1376293402f80c3011600541ad83071ae111fe08780b101460004001803501e611fc0e681b1149a022c1dc835b19f6292223fc10f01620162168c52f090a043c05885790a82151c2fd85d90a3a15d429c856305a2014c00080050076290c10e824d011611fc0db42d18162021c0e681b11376017c16845798162043c0be852f02d2021c2bc81cd13762934061840101e515e6058810f02ee04f40be888f0a5e05a404389610af2320c2bb4961936a272420080f3017a02fc4b7804b01bd223e27a852f021e02c404380a1012a072c446851d0a4217ec2f685410ab215dc0be81770af226ec10e824703da07bc0f389b88af304f40b480c3027e05040798401149a25a44c7821d048e07b428a452f890a09e40b4810f0162021c2c489bd14c6030c29789f9111a14742fd854101e60ee452b452f810e26f402f810f0162028c04a8d5b1aba289c0bb8c890446156c04585d906b60d7c2978d1114b512160438cb10af226ec4de82fb090915e6658810f0162017c0618d531a7e15042a3813d028217ec2ec84850a3a14e44468cc705f615e2446c1cb0072014a2bcc96119de27e20a1c1d5021e02c404381430af232c444689bf147e030c6a98d3f0a8204f40a085fb12c6147402a8cef007227f2446c1430af232c40ea810f0162028404a84f5045231fc0e5888d03ce223c0618d531a7e151409e81410bda12142c0830305b20acc4ae8cef13e1223e04380a1011e362c4dd488d8af2050c65880eb096e12b414d81d5010e12cc4468d411376121412b8cf1089211dc449488d821e02c4114805f0186354c69f85470a8a17642f684850a721604181825701160b64092888d08f2223a2bcc14301d6021c0b581d5021e02c405089b7142e030c6a98d391a7e15144ad813d027e17b44bd85810a2a15e4505822505ab0acc16c414381d6021c0b58a67136e285c0a182d48af307b46b38201141e27bc10f81cf0072091c029878b0aed0b5669c895b010e26dc0ea810f0162028404a84f502ee08f42ad82d505661764505857903d6079c6b3818903da283c4f781cf048d34e604389b700be075408780b10142025427a814102ee08f42ad82b30bb2282c29781e703da00d4037423d8186017c681812883ab13d417981d504f20ba411e8a6784fa347c5334d3799260162533c087137e030c02f810f0162028c04a8a6700aa14742fd8507002a0c1c19f8d3714d9299e01d8a669a6f021c4df805f0162015428e85fb0a0e00541858a669a3f028404a84f502fe061468f4d038aa2153c2f685fd0a8a155c0798ccf82f20ec420a8408847b0bcc27a81d504f20ba41698a1683ab0bcc08780b1010e023c05081d5090a26dc02f8d530a82151c2fd85d90a52147429c8d03011608f44f7803900a6073c507825d1ad607b4667895a847b02c40478095047a014c019803512b633bc03e8a0f04021b0211ec087136e017c17980b1011e028411e8a0f19de09744ad81ed0c1b00d46674485810e023c0508cb1090a34ec4dd44859962121408780b100be354c2a085470bf6176428e85390c1a257c66380350396014a658c10f0162073410e8c7e8c1b043c6a985470bb215042fd8529090a1834058808f014209740f68d37045632c269bc05f0142025427a817f000a07ac4ae8ccf828201ba658c05f091518360878d530a8e) (q (ReplayFast.packedGroup 6 0x274404389b912ba05042818a37047b059c4ce810f1aa608f416681768ed30d84043805b1abe32cc05180a10136025419f822d01161cb629b85ed0b260c1c0178d830641184e13c81be8bff043c11e45e19956298a2b1ccab13490ac602d82b10ac60cd451f4563856231ac2b145b788c6077c0ee800f059204a22b1c08700b6357c65982b1144a089404585370bda151404382b11376016c6af8a25056613dc4ea8503149a059c4d0810f018603c411e8279027a04fc0a0897f12be178410885148903140c52642b18562016c19a89db0ac6016c6af833508f60ac40438cb309ea1e4404585371366274418185ed056622742c984630901158e02d82b1066a0bd44ed44818f22028c04a848313ca0cfc4f183070641112e02d8d5f1452021c65980a3012a00e40c1801503b60c1c2318d228563016c6af80a3012a13dc1588335060611ec2b185ff08960be41228a2914a212040178187067e084453684630ed1120602d8087137e357c65980a1013606fc13c828d14d6269c1b0810f0f39112e158805b066a0c0c2b185ff1abe11ec225808700b6357c65980a30142026c04a848118d2073c2db81bf1b321efc017818708c635d22dbc08700b6357c6598481011614e42ec85830a6617ec2aa827905b211dc4e388bd056604945138177051a16da225c08700b6357c65989bf0902022c2258c688bff0904121878e8ac7016c15883350606357c04384f50ac617fc45f889f118e075c4dc8a290a06049c09282d7146e059c4ce860d821e34fa2ffcd5f09ea0be411f878d1451158e02d8d5f05620cd423d8303010e13e427b85ff05f2158c4df806d02820564109872c8bff32cc1258487118d158e05182f90ac60d741b08d168ac70be404389bf00b6357c6598c670116112e0e7853713fa158c2f685e1134e151413c847e8563021c02d8d5f1966028404d84f7091e0ac419a830308f6112c0f682110426061c63a81bf04f23394045824b0a6e0be42f689bf0af2151423fc10f1aa5112e247808700b6357c659844b021e046c2bc8a350c2617fc0f7847e8bff07cc309457994e6059c4d3444b891e021c02d8d5f196617fc2bc844b006a18340f98613137e05046aa461385f21eec243824a8c1b021c0b3805b1abe26e4514899d02820be4061823d05ae34fa2ffc039039e014c29085ed0aee09246cd81ef1451112e02d8d5f010e023c2bc8167089626644fe89b512b225dc4f882b30479112e02d80a10136112a2bcc0a10136112c504447f80b615e40b38a0908fe298a2c0cc7514d915e60878953195e2662158c36307f6123c043805b1abe32cc050809b066a05ac23d82b1039e140c2b1444b830e070422581a68ac7158c4fe42b1811614cc2fd85751abe0ac46cd8187037e0a34528456394a211fe14685e088f736b410f8a288563022c63385330bf615d46cd8a2903de27f20eaccb3137201c60c2855e80b7016c0b28071028708ac1168a1680e311ec02d816503aa021c0388a2314e627240a18a37056636040a18a37030a021c4e4805f0146025404585350a6e17f42f6856d0b26077c2318a83067e29fc1838ccc8287021c4e4805f0146028404a84f503d600bc0c4833f14122a0c0e5803906ba14ba038c47b00b60594158807108fe050c05085790ac607340e589f48af305942818d1e8ac70d8c02f808b0a6617ec2ba81650abe140c050809509ea28a451f81e703da33e223fc05b02ca021c28189be80e3016c0b282b106060d8c043806100e226dc4df89b3137606140e682f90af10ac61b1847b010e028c04a82b11a8226dc2b18cb318e2022c19f853719e211fc4e14563810e02846b38d5b12aa26d402e8035039614be045851f8a6617ec28e80568563016c0b282b10a06276a158c36308f6017c04580710a6617ec294805b02ca140c02f80a1012a13d451481e71ace07b4306896280e30d8c23d805f011614dc2f685930a6617ec294805b02ca028c04a82b106760cfc1a0830718ea147c0388ccd12ca0504688407180be286c4ad803b028201c228fc9cf199a278a158c4f50a060ac453642d589ea0b544ed447b80b605940ea8087014213d405880b3015626cc4ed89eb13aa255c6b38c7513a20b564f282b308c60f94454405b83aa016c04380a1012a13d44c8899b1362017c16a851f0a5e26740f581891332072c115847b0abe02cc0558d851341157e63781b68a5f016c4cd822303aa26c428f8087132213d429789ab05630f9423182b1115114be043899100be028c04a833f13520c1c22183210b2617b429b808b016226520eac05b010e12dc25684f502d2059c14d89a71322266c0ea81cd039626844cc8d5b133a0acc297853b8366120c439452f80b6059c4cd81d5039a2684043899102d2269c0e589991ab62674159852f096612b427a8449115914c61ae808a8a5f059c02d899b03aa07344d08087132205a44d381cb1332356c4ce805f0452265405880a3012a118c24389ab01160cfc29b89a908ff0c1c2f68d3c83ab016c0b3899b02d2269c4ca84b7095a0a6c0ea8d1d03620b54043899100be08a405880a308fe15942df853b0a4a022c19783611a3226aa23fc22905a606d20eac05b02ce266c16a8169134e08a40ea81b708f7110c4d442d58142025427a817f030a07ac4ce41d580b6059c0b489a7010e26444cd89950162) (ReplayFast.packedGroup 6 0x22922c0c50306c6017c2c08763043208dc1178a6b142e28fc22180b3039a337a3b1c581024201ac27a81eb005e1ace1b2833e8bb711dc23e8ce7024a1d8a2c0c50302420d8c02f8a0b145208ac2c0812b19c6176a2c0ca0b0456140c51482330b01176e2a2805b09ea0bc413c86b3133a176c513472d98ea1cb2095c06b00b613d405480ab025607ac01187ca866300d4039412187ca0d8c02f8121066228cc2818a6d047208cc455889690f70ec4082433182420f94447412187ca0d8c02f805b09ea048451982270a0629b417882791156022c29b85ed0a8a1584198887a915702c44f2412187ca0d8c02f8121016602ac5248d6712cd225e5108a490f3707343cd488f846e140c5364331851e0cc423f89e490f7089c02d84f51442140c53682f105da09e443d412189ea01a469a81eb14420624115812090f731b40e68a5b05f629223cec2fb14c5021e27a8d3503d6288c0c48229010e28223c8c35f19b91cb605980ab12bd160602f812b144a28c450580ab006a0d7c0e6852e8a4307342af42b180d60cfc012806b05620cea28fc31f0a2b0ec4080451382fe004c0c283211b06288216ac13d0126026409f8141131a318c4b342d1804a029a158c37d014d048650280878116072c01c851e80b7021c09080ab00b6255463a879c847b31d44b441f794e6258c1f28580825728dc4ae83e503ed016e09080b30162016c4ea812b19562762095c121016202ac4ab8c7513ca04ac18589de8257048405880ab12ae31d44f2805b1abe274423180b313aa02140438cb313b60b5415989eb02ce2654061812b139a061c1038ca4825700e40c1851303bd048604381210256270a096c2b3025d04ae09585150242028c096816b93c633940a08cfa825b05ac02d8121025605a429082b1010e357c659808b0a6a17f42b682d08257016c6af812b0a42089c1588cab144d04ae02d82b1024208f409580871abe32cc045812d1956048452b412d8a6a17f42b6854f19661cb409685ff056629aa396c5ff05a329ac15982d08a57140c29545ff9b2228a229ec53d0115179e2818a8283bb0acc23182c903b90cc64d883e5135504ae09583310a2b059c0b48121010e016c6af8cb313c626a428a80c3021e340a290c2271abe08b45144515935228c453580c31aad0cc6095816706621e4402d8d5f024228c40448125027a0ac40438cb3014604fc0a0835d19f626ac4c68967021e33bc28a8a0503da00e40c181d90ade17b429080548af317b42874331825605a402d8d5f0662158e11689608663049409082b1010e016c6af8cb3011614d42fe856d02d60b4609e89e3027e05044c5896519de14541688a0282d7016c6af8121146104ae090808700b6357c65984f5146208f4095816b044e022c29985370bf617b42aa85450662158c4d888bf13d5158e198805b1abe0484518812b044e08f4090808700b6357c65989e31352043c6454331824229fc043805b1abe32cc090823d146204ac113808b0a6e17b42a2812313c626a420183308897140c53f423d86c629fa095c12102ca049e53f850314d50486043805b1abe32cc1b08121137221ec6d54121824213d409388a9090611dc45384531155049e09088bd047a049c09581690bce17fc4d3412b917a0d84043805b1abe32cc095808b044e231c061899c82571cb4093c8bd06c2048c2258169118e223a090c121117a08f41b0808700b6357c65981270256022c4b784ad096a0f2444b412b917a08f4158808700b6357c65985350bfa153c09580c30ac6269a093c121117a08f41b0808700b6357c65981270af2022c463896f82d225861138a28918f016c6af80a3012a089c4e8899d146e0ee41f283311466151c19f85d9060e165418f4579847a14cc29b85fb0bda15542a2872d07f605a42f38579021e333c198472d8a6e17b42a285330bf6155445e82b100b6021c27a816b1956276439688bf821e05dc6538d528e5b22f41b0805b0146028404d809513620f9439689aa917b08f41b0808700b6357c65980eb02ca15e45148227011614d42fe859b117a28ec53648bd810e016c6af8cb306c208f451482270116028c050809b012a1cb2090c1250242112c0b4844b02ca016c6af84ad096a0f244478897844e267451b83b9091223b2447c44b02ca0ac402d8cab06c2021c6af8cb3011614dc2f6854513b2269419883b914c5112e09e823d06c20ac4043805b1abe32cc51489db044e04fc0a0808b130e258c29a8cef0a2a17f44fe81ed0a1615b4225487b86c2016c05180a1013602543ce872d8e5a0cfa3ddc34106751e3608580548ed3042c07942d183060b42198c10f01e508f6043805b1abe32cc1b0822d011614dc2f685450a6617ec2aa87690f3a1eec51989d10f1a0cc411e8d9086630c3429a85fd0b36142c29985fb0b1614741b082b1010e016c6af8cb3011e025409e813f19de25f44f88047007201fc516834106620c7402b8123033600523ddc7690f3a021c02d8d5f19660d84116808b0a6a17f42b682b310f607640f687ba90f71da43ce82b3010e016c6af8cb306c208b404585390bb2160c158808f0142026c0bf822d037e09e424b8d4705b11eee158808f0142362a12ec3210882071412e827905e60b623cec05b1abe021c3c7cc711a810cde2318336847b021c02d8d5f047a26e23c6c05b1abe)))) (q (q (ReplayFast.packedGroup 6 0x1d443b1823119ca21ec113808b111e21cc536488f861a0ec429b85ed1ae521ee6af8413095a13d425a8a2910e70bc414783c48ea3067c043805f00b60d843a8851703ed1eee11982d083ef0d8402d8413076207dc183830d0f2233d4192479180d60cfa3a8c4f50432089c115814305da282c17d8069017619f663080a683ef0d840fb467b93ca18344d545db89ea339c45742d5844208ac5074123824602c416a89e28b6f09f42c1c46310e50b5609180b10156255c03280b313aa07c415980a900b6067c2898c7505a9144e0278231014d0b5625984ad09ea11244f289cf08c617820f8c9d10662255a0cfc367010d05ae2a7856d0b6d048e02d819f056607c4091851302d61d8c24382d482d7021c1b4805b081e01ac1b4833b023e13e425984ad09ea112467d806d06f205ac0ac85db0ea1144e1b08123810e016c0f8836908260ec4035833f060e0cec1a0819f044a017c04585330a6e17ec2f685290b260c7c53a803b0246287c3b18a4719f607cc039412383e201ac0438369067e016c18384130762067c112805f011614cc2fd85370bda164c18f8a75007614d42fe850b0a52061400a81231a2107c667281f085ab0b2c27a8a4713c60c0c12ec2f9113907c60cf822500be022c29a85fd0a9e15b40f885b714f107c60cf822500be022c29b85ed0b2614d42fe82b3010e016c0f8841307620c7c2b6854f00be00440098129059207620f8c19f044a017c04585350bfa153c2b685b70cf6013c29b85ed0b260acc052851303b207b412e81f11491097604980a5009e017c04585390bb2160c29b85ed0b2614d42fe854f04ba017c008812905aa279233dc19f044a017c04585370bda15842c985350bfa15b42a782b300b612cc25684f5089216dc5108cf5030a157c0dd8ce70cf619f40ec81cd05a622bc0f68a491136094c4f2832105aa004409445b78566089402f85b6833f021c0cf806b06d2016c207872d86e60cea0cfcce5045a021c02f808b0a6e17b42c9819f1abe28cc518855d861a0d9c0fbc05b0f21067e11680870e5a07dc3dd805f143e08b4045819f013a15723e5c11301e9157603485370bda158429985fb0aea08b402d84f5148e07342ae81ed03d200ac0bf81b504f209f407f89a88abb08b412382f913c5067e03484f503ce07ac0f6817f031214cc2fd855d148e280c0e68039033d1eee034822d00be022c29b85ed0ac2164c02d84f50f76288467a8a49039a06dc0dc817f002609e413e81eb064e26ac04e887a8f77017c04585370bda164c02d830d0562283c2c080a50f23104c1d8831e8b0301a429985fb0a3a13d40f5818913de00e40e7805685630c3404585370bda164c02d858083ef01a402f808b09ea08bc6ad833103ce07ac0f6817f03ee29e429a85fd0a1614cc2fd852900be280c4b28039056107de02f808b0a6a17f428585330bf614a43c880390f3a28844ad830d03ed1e7622181cb0abd1e4629a85fd0a1614cc2fd852900be28144ac830d006a07de0fb806e8e5b08b402f808b0a6e17b42c98a33141628c402d830d0b03110c19383b106570d9c209423d876234020eec27d18fd048610f8229141d021e09081dd14fe021c11e812b14e60bd62c0822706c2017c0c2832b08861cb42af412b847a017c159812a847b02ac11e412b844e29fc1b0806b011614cc2fd85290256293463a836506f625a2095ca7f06c2089c04585370bda164c2b08791044e29fc1b0805b096612b427a8a230892061422181bb0cf60c9413c827d076204144d840878242077453f836100d6017c51b8d35144608ac221812b05ea021c539412b824228dc0ee80b3025608bc526408780d634d45118a7f010e337c396c1cd1499021e035822f010d077609081dd016227aa2f0c44311590cc61178d6683bb0484541835d03ba29cc19885819446178419a433182420bd451b805f06561e6c526432b80b613d4119879d05d90bd602f805b09ea01a469a8237144607ac178822b02fe062413c8a09039631bc0da41dd82420d7402f822d011614d42fe854f0ada0bd46af8a3708c60acc0ee81df001e04a217ac12106ba017c116808b0a6a17f42b68a2305ea28dc23182b3030a077a17ac12114460d7402f822d01160cac52681cd05ea29fc25984ad088611241578ce685eb08b404585330bf615d417a824c865701a429a85fd0a1614cc2fd85290242017c27a822f1ace079c0f5896903da05fc01a82b1866201bc19581f782460052090c05b02420ac42818581015607dc11c82d1066916062c081210562140c113806b06c6017c04585330bf614a43dd8335147e1cb40fb437b83e60dea3ddc12105621e4602d876384620b42396c1f306ca0dee3dd833085630484158850306f602ac0fb82330e590dee09085810562140c03580a5067e0c1c10c836300be022c29b85ed0b260dec11987cb0f22110c0bd437b94d6333450b42b18242016c15882d10e590ac62c08503044e04841b1805f011614dc2f6876305621f2a0bdc17b14250ac6035805b07fe0d94158833b067e009418380a71a7a0dec241847d12251f2e5358a1f0f36291a3b1c12100b60b4603582d085630d9415842d186ca02ec168833e8b0304841b1805f00b612b427a84b50a0616046af8a31145208e417882ed025609e414782f3133a0f244e880c30772183468081250912) (q (ReplayFast.packedGroup 6 0x1c27a80510de904ae0d881ae8247048c093c36306c21cb453f4123825a001c0eb8123066a05ec25984ad0f32120c22487968247075c096800700be048c6af847b011614d42fe854f0ada08f40958a6b024e11ec02f84f5056622a4097800f03b207cc67d855c825708f402f81d7025a048c6af847b011614d42fe859b0a6617ec294800702560cdc536806b18ea0d941bd8962825708f402f81d7025a048c6af847b011614dc2f685930a6a17f42cd854f000e016c27a82b3115204bc00881f70a06120c095832709030ec4209423d8246357c5138a310902048c6af8a2903ae04b423d800700b608f40d88303035d08f66af805f04f20a342ff899d0826030c11e44818246357c514805f03ae04b423d808b0a6a17f42cd81f786ce140c095412383ae017c0a1808b0a6614d429b85fb0bfa17b42ba854f0ada158409181f714d6001c093814300be13d415988a9025e003c0ec81f319f6341c00381cd0a2a33520fbc12314d6048c50f805f0286022c29985fb0aea075c00381cd090207dc28ac4f5090611f445482cf049912060918a3083ef01a404585330bf615d427a888d0abe09e40bf81b103d207b4123412380be050c04585370bda15840eb812303ee0acc50b81cd088633520fbc4ad0966112400384f51152120c4534123895a12cc224814303ae001c02f84f50246285c51481cd00d2110c485855f02fe11dc0f481ed18cd048e02f8143011614dc2f6859303ae1204505851503ee048a28ac0a50b01120600384ad0966112402f8143011614dc2f685610a6617ec2ba81d709ea073428a80690902123c633824d03da06c40f4827902fe06d2240c4ad0966112400384808a2b13d4686844305ae229a240c4430ac624320ebc12d000e12045238335141e12cc25684f709ea110c224890b114e1e5c0e5851503a6118c0eb8a490f9231d41094515944a08dc4fa4481825a291c0968a3f00be08b404585370bda164c2408d5f0a291206240836703ed145628a8a2482f707340bd456388ee242a240c481147d145602f812d1b5a022c29b85ed0b2614d42fe854f03a6001c02d84f51ac219e409780bd0022030c18f851513410bd652683b91341067e3608223141d04b6003805b033e013c118812d06ae02ec05384870d4904b60cf82311abe016c27a812d05ea0bc413c828f00be28c4113808b0a6e17b42a2889685eb04b40cf8231009e001c02d81270ec602ec16886a1014d049e1b38126825b067c1188d5f000e017c02d84f5025a0b2c1788279051e22f445780c30ac60bd4209887b0762089c68048bd825a067c02d823109ea0bc414782791abe001c457856306ce0bd2439c8730115158e25684b507f60f242b148af825a067c02d823109ea0bc41478d5f000e017c4ce82d1044e26ac045833710e721cc29a456380be030c1dc88ed09123402096c19f0462357c003805f00b622f42b1808b0a6a17f42cd88af0a0604b245ec19f1abe017c45e8563011622fc1b38a72917f14d42fe859b033e357c1b3812a917b067c1188d5f000e017c02d8563011614d42fe859b0a0622be51482d1066e29b2456c3c508251a863508a6c8ec7357c003805b09ea1d8c51882b3115215762318a78825b14dc2f685930a6a17f42cd854f033e357c003805f00b604ac20983b10ec60c7c2ae8011025904ae003805f146e04ac19b8a82912f26a423f89e2866f0c3419b42f585ea28da2aec5370bda164c6af855d1465067e02d819f112e08cc1688ce4912f067c27a823300b60bb417d889714ad229602d823309ea0bb417d89d8912f067c27a823300b60bb417d8a1300b6067c11984f505e209e417682fb05e6017c11584430116223429981cb0bf627644fc8555193235740bb488d9982022a34fc22318d9067e003805b033e02ec44683570d3d22360cf80bb000e016c446869f8d3e29aa350c0690b121a9234fca17096612b427a844308921a7c350890b114e029c23b822f121a28a412881d70f9122360cf8a1700be0d945368a6b02860c342218cdc833f067c446872d86ae016c2078ce500d61cb2446c3610895067e02f819f06ce050c04585370bda164c0fb8a1f033e0d9c02f805b0286022c29b85ed0b2607dc29985fb0aaa1474207841513c629f408d8179111a04f40a08a0319de2592447c25703cd067e091888f000e016c25984ad09ea112422584430d3e242c45382b30a0611dc51b819f1219223e0a1844b096612b4224812300be022c29b85ed0ac2029404c800709ea110c45382b305ae140c51b8cd7037521ce2fe859a8ea301a411780a68cfb01ac19d419f845e067a307c08b0a6617ec28e8057000a157a0cfc4f500d2079c12c80a68247140c511409794160cc44ad408788fa0c82003c05b09ea021c0918007015202c405980ab13b627544ab823305da019417d83670cf9001e003860f066a1d42003c007010e016c0cf84130ea2183c25684b5143e291c1e2809714ad183e3a8800700b6067c08f84f909ea08cc05d82ed05f63184053806513c629f44b28159023605043074751800e048c53545178116330c0794007810e016c0cf84130762048c02f87510a2e0cd41b08a3f14e2276c110811b011614cc29b85fb0bda14742c98055000e0c7a28bc751033e021c02f836103ee0b5428b4751810e016c0cf84130246017c25684f5096a) (ReplayFast.packedGroup 6 0x18c0288d1505a1048e028800700b612dc25684f504660bb417882fb1a4a0a5a028c00700b613d409189bf00ce04ec01681d9000e048c6a08051142e357c2c441d78a6e17b42a2861301e101460288123147e001c69389bf09ea019c02d813b018e261c08581ad0eba14742fd85410a66087403180bd011603cc1ab835b0762104c539412380a2048c0eb804f1abe0cdc035800700b613d40f889c3027600b419f8369089507c6035805b09ea08f40fb800700b626ec4c88cb301660d8404585370bda164c0f88791060e0c7c1d883b90826272211ec00700b61c9c4dd8cb301660d8404585370bda164c0f88791005a0c1c28f41f1800e07c20ebc0510242048c035800700b613d40eb8a471386287c059872702760734063838e83af0144091806b00b613d40eb81f7827600b435941d78242001c4dd89b719e20d8405981cd0373183c65f81b1801606da091c1231abe0b4427a806700b604ec0638051035a1c9c0038d41045a06c44d5898d146600dc085806118ca121c04541b18246357c16884f500ce016c09d80c700a206b4393822d00c614c40038d411abe361c29985fb0a3a118c18e897c82470144091814304f613d4033805b0276031c0d68727036211ec52341b182860144091827b0e4e12dc256829b04fe0d7467b81ed00c613d4033805b0276031c05e8c8f027a06b4393808b0a6614dc2fd85ed0a5214742a281d70362365c4cd897b00de042c4ad8053040215aa0d8c063011614dc2f685610a6617ec2ba852903da001c6a081cd049231a423a81b10abe06e41968005030209f403989990402254a0ebc9a112fe07dc507412380a2048c6af81ad05a213d4033805b0276031c393822d19ca075c166823d14650b3627a806700b604ec05e8727045a001c6a080631b0e022c29b85ed0a8a0d9c20983b1195203ca0ebc2d109ea019c02d813b018e02f43938ce5000e35041668063011614dc2f685451b0e118c4be81d7146d0b3651989ab131a2a0c030810b0772145a158ca4908c62892091c05102860ac427a806700b604ec06380bd005612b439381ad096a048c456814300a20ac40338727035a13d402d813b005602f4063812319ca142c04585370bda15141bd805102860ac4393850b09ea019c02d813b017a06b4672833b05ea33dc0f682cc8a1712d425683c90966112403189ab150633d41dc8696859b073425684b3089231a4633844319ce0b3444642f5949235fc4d082f500c6340219dc2b100ce1c9c0d684f500b604ec01580bd018e048c672833b1b222924030818519ea1482091c4f5014a07ac09142b199ca001c4e289b700c6001c4dd80b3056234ba1c7c9a9071e262a23dca21135626340e6838f84fa042c63f433b861a0d64031812109ea019c02d813b018e02f4393808b0a6614d429b85fb0bfa17b428e850b0a8a158404c833b06f7266c4bd8cff0ed10cee27a806700b604ec06380bd0e4e061400a803712fe25b40e6827d18d9026627a806700b604ec0638727144a25f44ce809914150cde6d6847b14490c7601b878c8133042c3ae4051800e350402d84f5013226fc033813b005a014423181d98d6629b2028c09900a208bc514409980b602640ec8d5f046206bc1bd41d98132001c02d84f503b20c74035833f138600b409d431d83b2050c04c80071a82016c13d81af045e1574519827f89ea019c02d813b018e02f439380071a82018c1ae8463141625f44ce810b04fa03c42a385d90a72022c05889d084f7001c4e141d982860264003805b09ea076420983b1066e01ac19d833f068200bc016830718b227044db8cf100760d84193858f0b22165c2fd85fd0b7e162c2858565063a0c6c6a180071a82109465989b9030a33546878015039609fc13d838f18f10cde04c805b03b2104c1d88143095a12d419b872707890cde6728007136e27141688443061a356c19389b50b2e06040e585bf0aca06da0ecc099000e016c0ec806b067e00b462c8d2e83b302640038d4100b607640d7822f0a5636420d7c4f909ea06ba168c0070f1d026619b80a5013e357c1bd872709ea026402d813b005602f4647813d1a6609e41688093014a001c6a0849704c60bcc28a84630cf514564ce860d13a10dee0038d4100b60b446384337800e0d9c05280991a82016c27a8337138604ec01581eb1462118c1688a78866f029402d82d1000e050c05280991a82016c27a83370e4e04ec01580bd018e07ac09180b1195a364219bc357014a02640038d4109ea26dc4e28c7100c6356c19881eb136a25540bf80ab0f39048e1ab80071a82048c030808b0a6e17b42a28463144226ac0fb898c82470d5c05280990246282c4ce806304fa022c661892c847b26ac4c68061006e042c69841f784fa1c7a0f8c3691a5d07660038d2e83af0ee43b441af80ce323c09d8021018e029c05b815c825b325c28e4051800e016c27a89bf1452019c0284123800e016c27a89c514660146664813a800f048c05880b313aa001c09180b11149001e09180b3016227540d7805b000e075c11882d1025a29b42318799000e048c0d7812d00b6075c11882d114da118c028871083af06bc0038123015604b44b18c7514da118c50b84b3095a11245358443121504b627a8007025a06be09180b30162275409180ab016207c20bdcc9f0b2104b615987870246))) (q (q (ReplayFast.packedGroup 6 0x12860568cea890f0d6c668448580ba3552206c04b1869001e003840c88f7012c0d2412980be04a20edc06103b504be02f812e80df0174037433380c60cca0efc06103bd112e2fa85e8802b17b400a43318bf60cc221fc5c70b890ebe2e385bc875b171c2d543ab8bc617521d4c5e30b410e3e2f185cc866f180c19b437b8b0e16ca19fc5d90b610cf62ec855a867717f42c643398bd6128219bc5e50941005628780148663141c00a432f80d230f2064c04b0191020e03280828103019404041bf809e06fa18ec06b06710c1e035833c8387013c0e141c1809e07020e2c04f038907ae03481ea83cb01a40f241e780d2079a0f4c06903d10ae627a82b881ff013407f4105809a0412083c04d020d01fe032807e80fb019403e4103809a040a080c04d02010bd6260843e85a3130c1d742cd89860eaa15dc4c307510ade26183ac856312fc27942ad89ea0aea14bc4f5056d0a060338c18826b019c09a413380ce04ca09cc0670271071e02781c684ff001c4a6427b800e251a12ec0071289092e003894083ef001c49741f1800e248a0ecc0071241067e003891c82d7046c0bc413b809a3212095c21f016a0be4123412384fa354a045c5bf0b09021e04c805b09ea08cc17d82ed011e34ea02dc099000e24f40038947010e048c6af83370606016c0318727000e24d4461892312520be409d8921017e04240b58163129a0d6c04585330a6e17ec2f685550a8a05f407880f304f20ff4095416b800e1c9c4918063191e04f40bb85590ab617b42ec85450a7203cc04583b106ae0d6c209894c8277001c498893509ee13d40a6891d042607cc15687b88247016c39384b7095a0a6c0438303053d021e0ea80870462013c02d8007027604860338163035d02660038938810f075402d8727096e12b414d828100ce001c27a894708c624c411781eb005631640b1813a80b7016c6af809903aa021c181805b1abe13d40918a4913ca28cc17c82b3113a11dc2418121113d048e02d80870606048a093c1870351048e6af8007024624d2043c007127a001c4a3805b1abe001c4988463056605ac2fe8591128a0d74186849709ea021c458412188a6226a02dc1d700b6075204ac40902ce0f1202dc05b0242017c25b84ad09ea0c0c0ec80950142049c5108a4913ca0be405a85031506059c14d89ab0f7e09f443582b3090e11dc51987850495049e0ec80a1012a016c18184b7095a13d40cf8167053607c40f38127040209744e789d5132a273413e81c9090a07da12ec1ed096e12b414d812b0242017c12e82f9016a1efc19784770495097625b84ad0536283c6bf82f703ef13d40fb41f1896e12b414d830309ea097413d89cf13a2265413e81f084f713d417c87bf1b0e118c505827d03ed097627a82b11ac235da0ecc007128e016c04b819f03b208f6003892883ef0abc43541d98242001c497805f016a0d7404585370bda164c003836708260ec46698944824f01a427b84f51936079a091c00709ea24c449484630566097204bc0071269016e0eb81d5095a016c25984490142025425b84f503ee016c25684b30892017c050809509f212dc27a81d90536048c0e98d5b0662079c0f5815903da05fc11e827b143e266c4e7809713de0c340618141007e02b400a812700dd09ee003827d124508f6003892f000e251448e8929088605043a741f7944233d40fb829b135609f4438889105660b3c23b8a331102223c44941f782ce179a0f8c2b30b05048e00389310566048a0ecc05b02ce067a0ebc0071249016e02d81d5800e24f202dc4f500b601a411781eb0046067c0d7c0bb035b0d9c053419f800e04ee281894c824f15e4296407399d201ca091c00709ea24bc2db892280b7014402d809998e2271a02dc007096612b427a892f127a251c1598463089217844a240519262001e02880990246001c19a80510132048c003805b09ea08e4178828f04f20bb41798d5f00d6049c647813b035e04f405e81d8824f016c04c80510246067c003412380a2016c3dd81ac800f0264035805b09ea048c003813b005a0cfc052835705aa07c2003c12300a2001c25984ad136e270c4dd81cd043a11241b0844303aa18dc68a409980a2001c6a0805b09ea02646af823905da0bc41798279051e075c455812700ce323c09d813d017a118c28a41d780a2026402d84f504720bc41478d5f03ae13d4168806700b604ec05e8c8f027a0144178827905da0bcc0ecc2270a29075e028809900b613d411c82f1050e0bb40ec8305035f13d4033805b027602f40158c8f027a014411c82f1051e09e417682f31abe013c0d78ca90a2a024c1ab80611922022c0eb899483b3014404c805b033f13d411c82f1050e001c4de409980a212dc2568099024e1c9c0d68d4f1af60bec14b41278162001c4d9409980a2016c25b84ad09ea026410c82ed05e20bcc13c812700ce1c9c647813b052e04f401580bd05f607ac0cf8514824f13d4028805b04320bb400389b7043a34844dd4099824e076402881f1046e02640308063146502660038d41024601440ec81f1046e0ac404585330bf6147404c84630f3628820f8c4f500ce016c09d80bd0056323c09e872700a20bb417881eb05e609e4654851500c2022c29985370bf617b42aa854502ee03c44ca41d98246001c4dd89c5136e0d740e68007138a) (ReplayFast.packedGroup 6 0x61c0e145fd892217f42774977816606e24b7cc7d00a925b6184832292d305a42074893830a224a073c04b01cd259618b843692c70b243db472b87de0ada392c181045206d2391c7230e560c5c392494d857a0bc2197c18d065d25064a081cd129925861b4840e92bf1c74390819d0e7d244e1f9891292b708c40e048e3879e0f4c1ea88e2914f110c453495987f205724abc3f5056d255613c82e68a3f02b428f4953877203ca4a6c1cb17b914de1f88536928f0fd42cd493987f6027c04d804d004a008425a84ad03e21e4462c83c90772001c349493189620f22492c22319a9248630082ea922711ac280490d812e027c0128791010d0cde27483370bdd242e2ca8cdb1862338400480f28943017c25041dd84520772347c68f0396073c24b8bec8d1f2f6c0e6849717bd18ce26f86a88c5f18bc54a8a890c630504549462f8c5e2a340a28abc8c5f052409f8a8a8c3b095c182461b88ba115430f861b08ea1872316c68f0c5d185e23785008c23116c30a86290c22185c00b8023035224b40e589308c23185c04e808d009e005c0118af515be242c3188acf08ba116c1318ae903522b5c0e4862d0c2118c63148c4d009e2b7c0268ab9002e008c22d81a915ae072457482fb15de09f432046178c2e18cc30883d31226136c31848bf809e0134458c11302362dea30bc8b10c2e136c4904617989a249430b8455117e24f448648b19162137430a865907a60f6432786a90c9922c64588455127122c622d845d011a02741318017004606a44584945876e2e222b1c3090ac522c614f88b092832f640e78bea927b136c35449398c8206cc32f49358392072c5744931809a24be5c68ad7021e2eea489c63312260f4c3548630925b013c0268adf12532e540878bc2924b008400b89210d52039430a8923809e01344918aab02322cfa491c04f0226043454c49218c9e18541e98658923b044c5c446a9809a19ce1ca83c48c2f115430b89130ce60f64347c68f036619ba339c67303661aa2489c63307b218ba45fc61707a619cc35481b30c65185e30888bf0c2d1a560268af515760edc57946718c6219c40d984550d29243634a8671036618c2485c09f01361b0420848ed95d6044455848c78376320407b48af809a2aec5688109154518b631981750c590eee45783ba917f06cc30d48bd90f61852458c04f15b62fa40e78bd6915f16b42e048ad897212ec0cb48ab83d622a613782b8914f08ac0db48a581ca037c1f2c3f7057502261908089036d04be1f2812e8ae7086c2b9489f818603da44ec39b11370c4425e4897803a037a449c223037522461d585ba911f040414d488d8dd61cfc06b882890f7188c06b864c90e32d8c5b283b7167921ae02781c10052029a3e4c4f50a011efe26384e88f770e5427184bc8f731094219479d89c60efa3cdc3ff07cd191e238807b042518fe31f86468f33067421c463f858218fa19cc3390f2f0eb41d2478f80ca01a4109820f08de1a9238fc06500d2095c38f476380ca019c3b1478d89be0f123c3cb5102822bf23c2c19d0ed3109421a476387e60562313c2990c4d1d7619683e68c4f189c16186468e9f0cb4232429980ca009c00c806705320552396c2d904291c7e23582128d4b006401481a88d431a943508b55028a2c9a352c6a517611c461ff83e88deb13fc0ac46c189b60ac2359c44b0c0d1a965a6814916391a8609f8141160d1a5e11a818d038103c663e80f08cf708c433c41938326065425e4679830e070231bc0bb070d020602380b703fa0202309c22f03c9180630085ee8c1f1094612460d871a0fa2301cc2309d517fe02683c0886f109421b45fd8a3217da2fdcb0f02262bda2fac57f07d115ce0f985728bdb012c072457380de15cc6a5433388c60cca094c0c3025117ae0348237014d14fe1d1853f00a917a605f80c315f114fe29f80d886a70d4c040846b070d020e17a846d08de020a0edc21b030607bc0ed45e782be033408345e5998a03d2173c161056a08dc17342658596074c14b425f84ca024412f45e385b609bc14b45e187f216ca2ecc1af0609108e21184348bab0fbc15d40e9898a146a071c0e90036038a2e6c3a9068d171e1ff841a8b8b17c462545bf8b4a172c219849d074916f61c585a5074916de26085008b6701ec0ae45b189c60f222d5c395059916861d584648b370e5415b459787fe0faa2c9cc490b7110ae2f884ec885310ac21480308b230f5c1d380d502b9163e12b83028b1b018c02e83448b13018c03085808b0f08ec18145859aa2160e2dc85f309d91606212846487db0e341f64579846e0ad468941b18b2e336c63981b119c115d600d81a48a3f05dc28f806e8adb012c0d4456b8772121c61980f685b313040d4408b843e0be4694808b05b115961f9815c8ac700ec190812d00a9158623883548abb057c07f455b87ea155e26185008a9f0fdc2804547817634ea2a2c04d02ca029a2a0c16701fd125624a85008a73089c670453788d21402176c2ed0a6b0bbc299c26f057914c616f80a6835f08cc0b481ae8a570e54629452186120c7a28fccf30aad145600983208927124c28041538172054c1a8807e8a1f12fc280450b84f23402283c2ab05cd0836106850089e7014c63e8d52853303941fb8158825707b40954291852212c414c407380ba01ca245c22b0915)) (q (ReplayFast.packedGroup 6 0x21041c6838f07b61ba21d2c4c507ae0e9421289d513b620521d2c3d7098a2754421438f862e0e942d4838f07520eac4b283470b02066403681d30429291e5248a4712fd292609e81471485291e09e8a43028e0b243b34a4386ca19f251fc483108a27a44274a3b8f4e0b2439b4a3783a6160251ac2c50ff928ce164873e94630b144054a2d858a1eba3b3c4530ecd28a62418862944f1c84162873291370c3c44d4a2585921e92498c2c71261287e13782db057125fe16487b292630b243d1479d8f3a24c41df82ef12fd285e50b86069013120c40449f1817201fa4edc317086627666118c4a8ec31cd416387fc8a6b114c3b0434f88a620aa1a6c4531035062e18b8c36828f11640748a1f069a0d3c109821504a225f40a38535014605843c8818b139914d609a8534828f0a5c1568275028e06a21a6c379069924c64ec816102ca24c415e49d9852e0ab4258815f07910d364ec80e913b605841a682bc93b70a5c1a6c4ab0699276607489d9057a12ac3e449d989ea143c0748a1f023e04d401682770f220a5c05282ef13b626cc19489b9131e278c4ec89f0943f13d412b821104260db41a7820d0f2212ac01682bd052e058409a434d89ea0d3424a8212940b113c33049c9861e034c6178790938b0fd41b282bb072e1e424cdc4df089126661fa893989861f22474c3650f2122ae016879082b7100447441478036007c09a80a30f2103a60a383f900f603a42d9860918ae056c2f680e5042e0074326c22f03d51826015802d03d602943c845b38142028c50245938bda315c0ad40e981d2051a2c8c47710d103a62d981d30652164407485d30c12164c501460988ca10942ebc47710b5174e23b88488b2701ec1fc83290bae0ebc1f6811f06ca2662074c4f500f60fe41948847105a143c43384c501d2047c4e440e982b6035407486ee8b23078c0f084f507f2074c194850f0b26164441488250c9a20c4212893908ca1ffc2eb83ab075e18242e98379104d174e1ff8597189e142c08f82cb11561f522c8c37907f213d4287807b0652174c2d08591109a109423285d7075e0fb408f815b01aa03a437445a190ba168442a45d387f213d428783291086212c420842507ae174a2c9c8470b2620b24ccc79102b62646016801f01c916ce1fc85a789ea16da2c8c38d07f227a42dc85a70b21164e27a83f90652143c1bc886707f221442c980d50b6524e61fc806b06da0df44e28131014d051e0a38991133a11dc49c4991943e24e40e9832908b226644c8842508ca175c1d789e906f2266a50fc7ef05861cea1d6c3ad0b9d28160f5802f0f21051e1948375140a051c50f8a23940620b250fca1f08ee27ba510c741058e20224f8c9f10e75287e26084f510d2307c42989c71091283e0af80cd02691f8616987e093df113c4f74147940a0dd4194814693c71d1c163880e828f074c4f183f109ea140425189e31842051c5018c2108ee212442d838d084a11942eb83af07ce100c1df883c828f219c4238743105a13141c68a0f09d217c42d2857d028d283e1e683bf1075164e4f4838d07ae164a4f1c9e31406283c50dc47710a5283e23b8a0e8ba711942e98a178be6312a0a3c3ed028e0e9a507c84910b616862d089e894170b2c08f82b8941326fc4d84a0586ea27f64fe89f8940711dc41749fd88aa27aa4fcc86513eb11f469649f1858e200a4dfc477137d27be432847d10bd2276187802d097e13d426d83c9113a09bc07f49eb88ee26524eac4e9071a27524f4c38d0f35279640187ff100a271c40749e3905a277e423885110ce271e1c6879b098a271a1cec03104ee0e7425e45a3871a168c1f649d993b20fb22d1c5a3074923d620188f493b70e7407d85b093b313142c149d598821e6a4e8c3ff1241273e163873c8a37035c28d49cd803e06a24e4c3ed138f310427545a1884a16842dd49c589ea1404255837d0a620ae24e1c7eb057e1ffa2e1c5c309dd180630084ec9383100420d49bf8e8a0b1c40649bd9a3620ea4ddc1a305e926e639e82c7100926de40389b5858e1cfa4d9c737058e1ffa4d8c743058e202a4d5c1750d6d26a60c6823503d5269e15283009343112422f499d8ff20b0c3a246fd87a21bf24cdc7f105861cf24ccc73705861faa4cac48310c126463f982c30e7d24364c6890c931f0f5c1e5883e931b0b1c15f873092c30a8452e49398fee0b0c3a1490d8e660b0c3f3472d89f61cb22b9c0af0ae505ae058816a8f77130c3dd435381720d4a242c0bb1b150a0e01a8484831f063c14148c382c625822aec1630269142e1698c4685e303342ae413980be270c03089b91abe26dc25984ad131904de27a8139005a04dc051879102c2016a012c4f5004602740f5802101363164659804d03e2075c061825d004a027c3c8827b06b2243402781f7043a24e413f84130762016c461850b05e10a060b1828082a7011c0a941b9888606e24c6c443089219824c5c2b506051a660318699182a1a8a4c3c05f00c6165c351497f89620a5a32dc5f309d5192e0c381be8b1b018c02e897f0c9616342dd83a90689163632b858d0cb613fc02f806307d60fec210497f8b1a0dcc32d458d8cae017c031858d0b76165a2c6c3a907561634325846d0ccb19742c486648ad308c40e241d1833a074421185cb0ad125f6015801b03510a0e14181c292f7) (ReplayFast.packedGroup 6 0x1e9a19bc38d084a131419b458383ca239c2c1884b0f4d160e4e38a75098a29f42d185830ee1271e2628a7d0ee5239e501814711ce174a3f1c4770fc5239e2d1847711bb0dcc40f48cb81de2e82425c7ab0b461e942c1c379028d12be11982ee8673296c25741e58b06099c255826f03ca232c23488311042219c3f2884b062e10941c684d10671232e2c184ab0e17051c1f984f508c2232a0f2c46103c9160e23081e510ce11840f285830e15232e23985008e1711840f2814707e613d447388cb11ba0cb41bf836f08e619f454085008b0720842d1884a83cb07940a344ed899e1344445446186e6051a0f2c3f309ea298c2874195871a0e4446d4147945206540a3884c832b051c5148859032a12ec1f28147032a099c5458a29151a210c414838d098a11820cac583146e13d438582db0bc613b43dd8195138e0792385c147151628a4558814714522a2c51b884313fa2762276c147151628a43858843106e13241fe839109d91c2e1e8870a8b072a2c5148147151a210c1ff84c50b0620a2558c3dd0dd52a361eb88288e170f7438545f585a617d251bca29146d2a2e0a38a2913fa217253cc38d066d28a6514885114521eb453c84c513aa1de2541c403069d29e651489fd10a91b3e1ee83d10d9d13b61a784ec945328a453c83dd07ae200c44786e294ff0e341a7c5f10bde15f460d834f07d129e653c89e5145129f60ce8a6c93cb0ffc40a49d5884a27524ecc3ff098a27922c1c60105960ae408f85828c0313143004585823e161221ac9d9086929e651487ab108e1b9c1ee8a758eee06745354a7388a6211250bca171a3516161e8858494e30cb42dc4a2993fa219c4fe847710d2114c514457f87fe1c442bf8c468c1b05d420e45838b061832535ca6b09dd29b62748a6b98461da22e4c3db079a1c22234c469074910de2e4843694cf074c23245f5899e0e4420185f50a09298e22e847293fb11744fe411d81aa047252dc4770f2d23be1ff840111dd1c1e1ff84010e0d295e0ce86bc83a306cc0e84a37828e16a651688068b470cb418b8d4d0b4616a408f83ab146e0af2528c29f0d8117262da85c88b9b17342dd4a4d82ae05644f7c04701c9161626485848bfb09142fe49e981a2040a1ddc3bb083116460518386871f0da433e414788b6051c22c884908fa113c4224147828e11642c8414793d20e3c4f7814708b228c451fc477103d24c608f8156828f051c227893093df11644f7438f828e209c4288817065a1314227838f18a91b661ec86d88adf060c00a856f1a95184e0c48612938f08bc1814461938e13b42f884610ae128d61c68c1c94630cb44e34711871a1c424d3c275052d196e3d382c50ffd169e1ff884689cb0b143cf443b946a1e92197c7a9058a20020a3c45b028d0bf620083ff1065051e1fb8a0b0b4e051c17e826f0b2226f44d3865a85fb169c50d81470b2226f432d8c4b059617c415c857d023e28c4181823b0bf9051e1fb814709760aea0a3c4c109ea0fdc2d385011492036c21d814705960ae414b811f02620cbc17e8101097a113c154829109c926f640186e907aa20d232dc5911436312c2f78c1b137a11dc68d883c828f164432d8803028d196e50d8591189617bc60d89bd08ee12be3da82c510190bf652484bb095e0e242d380db13d2286c2c888030cb6286c2c882fd10070f741e886e48cb727a42d383891006164217eca1b0b22312c2f885f7147e15f428c82cb14620ae414b8131065e196c152849104760bf2524c3f705a1291e11780b704c128fe2f78c1b0be215f44de8a3f1a3620ca51fcd51183a204a518c83d1aa221222c8c59110cd200e40185c49437286c42848038afa28c4162880b0ffa30744014a318f661e9460e87aa8f8f1b641e987c6944f019c03482ac81270294049826091d323a41aa40d981b231ec0bc488f872a0f9232dc2db04de223a2efc65b0bbd282e1ca82ba8b4f0fdc23385a693d3130427a846d184d279662585ef183614144d3c2cb134d25fe4bf874282b70ffc0ad49df85a6346a3cec79d101d276e20183ff11f103a60748a4292cb11ac3e440e981d2258e234899891e7100c479460792c61d1a2dcc3ff0b72181c2cb834f9416313a074c0e9069e20b226ec4bf09ea09bc26e84bc9263120c41548159872312a301c6030f710d3e0748483069d1e5e51887b28b9f1e5c2e745a19262289a225c151042903a60748469148507d618b881c81d311740fa80e90652277a1d2c4f5184d03a622e80e8871f16d451f40e981d207d61bc8a42828f0e3c40240e988b2291c07481f5028d099618b85be83eb0ca40fa885d109621542d08425071a27a41ff81d30b720ebc2f1860b0fca311c26882cb074a112a0fac329102a25944ed82650e7a1eb461483f90f92128c0fa83cd077e20d2132c38d084a13144f483ff0b7216ec1d7844b0756182c133858104ca313a4edc8410f560f5c0fac425189617c42e585d1086a07d42c049658652259240ac4c5065225942128815138e1eb43bc89d5833a309240ac841102a0f5c4ed49659086271c426414781d20ca40a389e5071e271c3cec2c50f6d0e3e16287ac828f200c16287aa81d30e3c12b83650cfa051c0748646874b099c14b438f86ea0ca433e8307014a0c3c1d2885d1042212c42a838d0b420e3c0e9879d131d0e961d2884d102e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c5828c7d04c611441504c7d95122c140e78b0305f600360068afa864b2c2c1dc844104f203d42a58599064931ee587811b15f50c961dc83249743140c588490b84f22e1c580822700c202840df818715fa2a2465e85e586c22c2a006ca8901622c1c050800d04f2192c5c38afd16022c2c1b082250f162e82006ca8901622c1c585822d06c200341dc8b1102c62be42f4805f1945003648585e500c20034580832708821a5a63ccb8700c22c0263bc279037d31c61138b00820f05940834c6f970e2c02636c441046a2c041128cdb064a2c2a007c27d118e33846808d0b001e06ea463c0090016231a44fc219046208cc57f8b07030a09f40dd8c81113d31ae08780ff15ed31a615a89a898cf0aac09e8132843f087c66c422580c208946704c6583962c141468afe98c7059c0804c61851a2c1262ac287160901c6030807085cf2c041738af89873073454448df88860d8466d8d0b0642004c453489981622bea43fc44312d921be1ed83dd11bd1f9e16082c50fcd0b5e437887f05ae2262437c2d3059e21ba613cbcb158e044c5be4b3b8226046408d8b3a975b02c468246d98d9a1b62093c4c1024d263e08789d692c312fc4b04855931e12fc261885507960f444184855897e30e41e688548a2f145c485801180220c7a5a4c2bd02c20a5a591c46d16450e9e1c680d7074d2c8e1fa806a96430fbc168478788e2309a318c787169105165908bad028a2d42299c1451645121e3188a9480cf01a40338532828305040bc417b890e05ec0974c4f88d6143a4c5c98b042516de23785b698830854545c0b700fd1cb62608c408c7f0c5c3dc4019895600a4034801900ca2a2c396863e931f12fc261898f104531261638738931f263c41a4c478ef221340ce87ac9883081c0d34c37992e16ba1d0cc37074130f60ce87a69873130c4134c378232045c49343a1874212fc37943a189861b8c37283a1186e1b9c1fd84ab05d624842f8834f0afa1b7415783e8986f128c25483be825b04b45934c35830208740db4c3380ea085a38bc3d707b61c5a617c4e1053530a6063855c8a9f130c2a745bf8b7e10aa540c1631501308e0c3856c81b313241fe8c3a817f02fc06c4c2187e604d25aac3f716a91d761c8875c9833132c27542b787ee0ada58dc149027e2c6a0dcc361037130561fa82d097d72bfc5a5cb4b02822d4a5ecc19d10b9177e2ef84908f3f1f740ce879e8d430b5c3504ba180720152476c8ed0236043c5d04b9b97b2046c0878b9a97b32fac557469597b2046c34a4beb82222ba25eccad702222aa25e9c02b01bd2dde06180f28aaf0fbc2ab4177823605da55fc10f02ed2a965528abf021e2dda5d8c4450979075e09b81d6975308a466c4b97876e0f7a5c6c03500a92a9608d811115492af60b38104915f22bc55e8a9c9713059c6164b87831a08d40df41918322071406880a101fd29d60668a7496c706c4190855f801a004c2af4b5986c610625abc46b0421285e06281028f9b059408247c3847612423e0c3d1142d1ace35985048d9b1f0436883d70d991b663e186d90f991f061ee83db0f812d5660b82ba878f0f1c1df45bd879a16f24bbc21d12ed096e15c84ab055a01a41d2847104b52d160f08146832306440e14b4186be1482593c359061a0c7a0b5c41702d52bce066855c8a7f00dc29f48af822a043c5a04695821e2e32349c0b300ad193e02688af0c9e2d640878b448c9f042c08a8b86899f193c34984cf013e026c20886950c221964026862107a62eac0878bd4899f19641e884cf18752b861e8866b899e34aa300c659164e193c04f809b009a1044200860117522bcc30a810f17a5180632c8b270c9e100404f809b082219ac1e88601189617e421f86590c9e1004027804d013e026c2088b9715c21854087841a8c03110c32f84e10c82139c30082a5009a09f45d1466b964e1964335864f080218420bbc0b102ee2d3668480548d27196420083ff0d252cfe13c82a4964f027c04d840f0bfd2c761ff8a7e8b7b312c2de85f08e1701ec38549bb88e226ea568c46d05e9228627a88a086ab095412780a6824b0e4409283e880d701940358354957b04540848aae93b70e6462b490982ba056406385ec9103276c44089089577028c33e805a95630afc3d047c78f8e1f323c4c0970f12067a546c4f50b052a2e033806905792a060b482b894fb0d9c20841e7845e079a53cc5011a92056253ac15f02011e2663b878903e601422c9c5b30c12164a0f4c18903d1298e0b08c568aeb00ac2ba4a5b8b6a165a51bc9d916ae2a840878b429453095c10b49d9938e2ae408a8b84938f04240858ace91e30a9430e48e7846e07aa450c02f0056315c64380a3110b1e4402d488389c2221425e45b18b62220a442c27104e600c2441c8a105ae2212440c40111e12026441848311011c3e404880a8e130fdc60b803101b60ada383c7070e1e100c3844875901e0afc3fd45b185a60b3c43a40fd81fa16c2425c3f30a1d13b626284ec8e170fe42b0429385520a4a2d1c2d30afd14c616e85308b070fcc280434b869614022a0c3c50a820efa0f2c14706fe0794261870a866f074c19b4437886e307219bc32908c907d61f9842083cb0cdc0f284c509d217c4416846103ea16fa19bc42503ca160c13385a3066e131453c87aa866f0cdc53a45a3938e) (q (ReplayFast.packedGroup 6 0xc8a069ca891606034457f81cd004e02a43e5805681a300140068c6101fd009e5858a8901a6009c57f821d039a08940dc4027824208d4580821901a6089454480d115fa2c145858b0f16120c9401340d180c200e40e780570a3a1494284857b03b6034423c8cd88243013c06982251512003465b8b0d00c62c2c0908359061a073c57e86790442110466e412186b2018c06982251512088466f852f088200e433c8afc81a3086c06840d39606034c5858b0906122a24584803b161e0d8419085990a4e077207bcb870c0a0852069c0d315fe110c58540f598d62bea069c441046219ec34b8569092e151c130821508de313422f40d183de0922066c22119c101c6002869e804f0d841108225004e2c04030807115fe30e40dc4071961e25ec1468af70bf60edc28b402784420894013869718722bfa013c1b90245003e2ac878b02f900160168b0b000a0d5c63d400581a22c44007800515f2008401381211605009e585802715fe110c0688b11001e04bc069845100e1003e069802715fe2c2c0668af708a203d4221800f160e08cc11b8b03160230e449285670b3221fc58440f5814a034c0138aff01a22c4458580cd15ee02f41128b03035e08bc07b8b010a92110c07a40d3961603342ce8af6804f009c06980d1162208c4581822504722c1c052800d090231b2069c0d11622009c11a8b0100c211441188b03044a033457b80a5017a00ac006848103bd009e0028af901a600b400d8021004e00ac4a8894f037e07042228882825f0084013800d015206b2068c02b01a22bfc0bd823918ee034457f817b0472033457b8b0b0772001457c8451017a04bc680806118d22c02097c02b025e11040e0417b8a062c1a068c0cd15ee034413e81b1160d03460688b031616110c0bd80cd15ee0ee422880bd025e231c68041b181a22c0c585844302f6003413c8485160905ee58580cd15ee02f4117823316022c1c13e87251969034611280cd15ee2c2c1dc8451088601c661c81b10abe0c9a002c0d115fe033457b8b0b08a2110c1b0800502f62c0c1128899151209f40388b0682f7001458580d115fe110c0668af7045e2c042ce889e800b2c2c0688aff0886033457b80bd0042009c00681bb000a02a4112812f014e2c0c13e836706ca2c1c5828b11161a0bec283817a800b2c2c1b080d115fe110c0668af700be1144694853d18e6166444c8447160630e44538a890026001419380ef1975111e0668af701a22bfc44c8b0504fa2c1c24581bb96160d840688aff0886017c2288279025e34a429e8c730b3214540dd412f9616033457b80bd0042009c00680a9014e0d9c1b28b110ad62c32068c02b025e0344112895b1605034609785e5005622ac11a823904622c045838b0301a2111a455c96f025f00ac097823918aa06fa097cc8308822c1c097889996160d840668af700be114405e8d010b3b0edc587444780be0acc0458afa825f2c2c1b0805f08a202f4016802b001a09e42238b03044a06fc5c3859d0a7a02945808c9f0b320acc3c88b0d061a04bc1938481162101c6119823716062c0411281cd00e106be0668af70042009c00681af01762c1c289827d15fd224e0e685e9000a06d2392cc811125111e118802b18ed077e68080d184f2070a066c0cd15f2017c22880d115122c2c1b088990b3903460668af90e4a03445818233160e08bc58082b304622bfc0c280a508a200b467681df08c63192068c8ab15fe00ac06780d112a2253c582828d0386111c5d848ab9872179411280cd15f2017c2288ce111be2c2a392c725161a31f4455472596161c9457f84431912009c010800d18fa029c054872515fe11441ac8b629913009c010800d18fa029c3928aff190f30e4642c0bb160531f663e8c8391322a2263ec3570e4a2bfc0668af900be11446708cdb1616110c63e8309161131f61ab832098f70d64632c79116192e8615c81ea8e4b3184392496f80560702392c02b037d11461158219005606fc115822d08a108ae1158afe8d3f003408045e9839a1a4a245c00d090b0bec177432586120d8422083210b32149c01d81dd95f605f6058811b00a9048e34b8afe81eb31cc449400d95120034583816502c205a41928afb15ee17a458880b116122c2c01d896f12a500360068aff014208a407a8af702be059c57c8b1115f6017c0588c7b03ba2c0c24281230aaa05f2242c2f30a8d077663d80f515ee2bec058816716220be40ee817d82fa105c58741dd81ea2bdc57d80b102be2be402f81671622003457f82290aaa048e66c835f161503d663d800d15fe09f40ee812301ea2be40b18b11076a2c3a0eec00d15fe09f40508549186231cc0ee81cb039a2bf4581848503f62bec58080b100c2061424541dd801a2bfc13e80a103ba1c9434f80b315fa2c04581890b83f61212192c1650bf5089605a8afa801b2a2463d87cb064a2bec058816716220594583800d00a61e2c4858b8716020d8c112490b98c20c923e5c03b16110c960068af7064a242c57d445198aa2c1a192caf7001a2a2463d8afb01622c3c19287cb1862148c02c4325961e0edc5854287821e2bea006c00d18f62a22006c0a115120c9433c81c515fa319457b8b05050e0032192c32515ee05940b38ba1160d0c96585836108a20c94588816900191146544808f014206fc0c38afd039e) (ReplayFast.packedGroup 6 0x15662b6855588b60aa22a4c09d0a8d14fe30a8629009e14fc0898bdf03962fb229fc04f009a2e2c297c1cb171d145e0778b84821b013459d8aa7021a2a5228ac04f039e072456f450d8c2a13660268032856313641584509839e2b7a283c09f0136104a282ca330f5d05163188145029204fc58c445185fa114442044f3866a2212266c05d00c62c7a029c0cd00a5122e1db83b517fd12161b08cdc836b13240da4481809206a223fc2c30e8d11e60898bc288a3100c41a40d381a61bc2145c30505160c0a223c39901bd111662984b915a1108e26683ff0a09106e1eb8c4287d32cec08b83df82222a421e5c065041d0eb62ac88c516ed034606886e6874f0e542ea43a58de61d1c06b883080e702bc03943578fda0b0c39c400f8076003a0f2c43103c907f60fe8a46866732743c4432781562e32192c25716ad0c8e1d98b40863f11ac5144311821a271a0a0c0ad02810b3e11c81c483bb0c5c1eb85be83b70f742e18c50837b077442885a7059e219c0ee8851037a076c0ee885108360b3c2e1886683b7076c40581dd06222142167c45510be1174167431182ea1bba186c46b0a9d0a560a384710749076e0ee8851052a076c0de8866859f11f44324295852a076c433429583ba214427785f9087e169c20c41db93f207740ed858f108e0b3c41d829503ba21441fe8419059e20ec0ee88510596170460d8d1a859f0774428845d10ce06f40ee81db04ae116442c82cf08ba219c235845310be1efc2f885cb0846066410b807b103a0994447882c859f116442c845d10ce07740ed846b04ae21443a1845310be1dfc3df85f10bf2172c21f842303322d5c10b8697059d0b9e16d858e859f0dd4097841d0d1e052c55042af89920f5c61d429583ba21441e986ee84570a041e241bd87ba1bba0cbc1bd032d07761bf886503ba08aa13cc5d90601089614a8a0f0571077613c83fb0cc6199c17589210be20b2c2be81dd0fee0b3c405830305820abc3d982e706aa101c11242e784f20fec20282259076311442341dd84f20fec49082eb05ce202c3f0822504de09e41fd83f3108e004c1a7883b071a077217cc38d18860fa406a893085cf0dfc43282eb04f20fec2fb851912420b2c143c587092109e613c886706fe27e213cc6ef03ea1d0c2628279084109f626f8395077d09e627583ef0be220b442385a507b60e9a124c7c3060908d623887c881db03b464a422b93ea219a114c3d51195062e18b818b075a10ca112c2c70e85077e18b85bc83bb282c41641db8f660b0416487f7028e1d0a0e0c1c1122e120c48c41c188ee11f448a41bb80c214320dcc3c5018a15020dbc1c504720a5a0dac3d114d906c60878111151d06be078842f187e225a0d6c2c9058e1ef2001c35d000500fe01a803f00822b4a0bdc7411056035c376416b86be105c1d9831f186e0f7a007c00f02d50306060853e826b031c09a412f808e27c2091c04700fd04860908123158a072c5df4123839e07245614121976e2b040e68bb481ff0c4418340f5862e10ca078c02d003e037a069c82f01ae1d12068c82501ae1cea066c8e3019a0f6c1ee88d8819b238c47c88e307b2236a045c8eb08022412038c8ef120d014e02987190e0a0f2c386405982c6315a029c0530b921bfa029c3d70df900ce4768c26804f11bc17a401387222a0a006c2c50f89002e0b48410801313d42a74005816a0332001c30b06650006001827900122bfc000822718dd000e000800304422c0a001c00118e2014c583800915fe000c0098af715122bec087802701520014006818d00162be4279803300722bf40fd81a480a708b40004009960a004c57b8a8915f6043c01380a900122bf401c800104522c1c10e8b0305f6088c5808003000a003414f827909e62be4005c2b518ad0026000821d1606088c58080270122242a001c00104560004005822d160d00062f2800100122bfc001800b98aa009c5448c5d15fa073c642400380262bdc54482870002002457f800b00262bdc01380a9151232ec001803919462bf413c80528017018402f8b0118d22be2004c01315ee2a24143800900262bdc01380a9151201c4581800b05e601642918525067a15ec57d824705922eb202cc00900b1002e00480010116002a02cc02701520164544400b8012002a045c01315ee009c0548a8900c2017c5808af912aa31fa038c0090002004c57b802701522a2463f8b0504f20bec005806100be0b9a005c027015234dc5444009990e009a000c00100e22c0a000c02701522a240098af7160e00046708d0b19b214740048aff04fa224a004c0091512002c01c8afd00a7061c0138091037d002e00480270152000466c851d0122192c0458afc80030024583801315ee009c04880610002002c58080d115fa062406980530a3a3284078864b15fd03c613e81b481a7009c0488a89039a06fc57f4053804e02a45448005001a03d402940d18012004c57b8b071512073c0688aff04fa18aa068cc7900130024583408b9512073c01380a900ad00260458009000209e40098af7004e02a45448afb021e03c402a408b84f2009c0548cd919c21554462801315ee009c0548a89000a003405d8afb160611fc17c808b15f2319c5d640718176009a009c02701762c2c58180d115fe087454481cd00e20ec4069851d192e328422181b70026))) (q (q (ReplayFast.packedGroup 6 0x172c3b48199058e14c439c80ef0d6d14c627382a70c960b1c4c689b30a6213d404e85370e69192e30f8bca87fb130c1fe83ef131a25942d043fd89ce0a9c15f83fd0c670b1c35b43fd8c3e31240778b7d0206179c3e68abd019e0ae45e687ef07fa1fc20f2c64b03c914c623589a3092e18cc10841e5899613a42f881e50ba214c4371809d066e18c437041e583ca208a298c4e7054e14c2325c64b066e11ac2ab464b8c720fdc26584e90bde306c27382a7066e09e4327864b13be1ba2327c5ef183620d417e850a8c9703bc4d2830c8c8705bc5e5464192c2297c489463b8ede06743d145578aae12d42ea463988a61c3a31ac2c70e5d18ce08181050bce1f34067802b01422e82318ca6d084a14fe0cc808c83cb1744536842504ca0664409808d03ca14fa298c229142e14c2316c5d5072e0c1c60486e1065a1b9a315c5d5072e0c1c6048813065a20ca314c08d0fa517262e485a0813f0f5c04f410187f20402266c05f09990e7627a839c81830464060421f816a087a311c1cd12ed09e650b82788c4316a419bc1e50b81023604683370e15187e16389ab0e79183e30781bc8c370b1415f86c6835b06b43a9461588d6155a00fc01f00f223a2308c19914d9137e26f81b9872a06e42d54605873208a22c3c1470b0d18060a385c2821b214c378883d02ea043442445ff901a0afc3fc45158a2a201a2fdc477037917ae35885890d5d16f64ca81bc8733040c50b83990e55166e2de859b0e41179636682c90e6e0f5c39e459b85821cc2299c83d07aa1bc2286c3ef0b3510ce27a843282b7056c286415580960552264cbeb163614cc5d744c7898e1322045c08b07fe23d22efc2c10fe5176638e82c90ec9144e43785128b9f0fdc2cd45c9828e17022cdc4df072a06e42cd45c5805a0e6c2a045c38fe60b043d745c18fce2ac43d145bf85020f022dec2c905861e82264c4c9099622222d3c29d06051676238855a8b0f1ed42b6c2c10ff115ae3da82c90e8902de05b812280930124025815c8acf1ec416082c90fea051c3a045658e2e23841ee87028abf207c0de832d10911566050808f04c1155604880a5070d021e043805a8a7f200415f87ec8a632bac5b9811517950df61be836d014d145615f87f28a271c541eb87008a1b23cc48143338eda0b043b24087810e0cca26cc3710706029a240c2110902084a07dc0fb01bd0f361e686e307aa208a1e6c3cd07b61b92157c401055d0b8e17180a68937131424d82cb09b20c0a05fc109017d141e1f78420802f0a9400b44cf80f60fe40ac40178ec6005c0fa449b80fe2482243cba515de043c5e74433861a051a215c3d1021910a634a84291776044c5bc44298d2a2b02207c2a5060905960b283c884c702dc131427985e2055a00bc01704f10fa600b8428873b005c1ce4355802e2d5216cc01706a90a7600b85308517005c3844253802e1d42124c0170bd504ce00b8252814f005c0534031802e00c2090c017182d04361fe866a820308d423040e585121f3206cc4710a1d027e18b81dd0932126c2e78432813b0994215404d87b60132046c47100f60852026c2650b89008e05d85128043031408040178046005c22a863508ba11f431c4017802e008c22a865e802f005c0468023021a1b0414e81b308ba11f433a4017811a027400b8023004224f4072804d0a2a248c4ec409d8c36008a046c08d0c29026e1db8acc811b026c00b8021011a037c28381f4811b026c590850d021a008c14e8021002e03940468923013a0f3c22a83e8813b19c4011408d802e0084072808c8137008c30883fb0bfe133a046c04d146d008e011862880ff0fec0fa40238c2a008c3008021002e133c35480e50caa196404f809b081e0ffc327404f87a20362012cbe515ea072c5fe402386fe01fc011804f004a005c04e808d04c204340108623051604cc07281208267027c04d804d0ce604ca027c3f30c450096012804f0492140425184a709822682124c10d00fe008c04d8021002e09240ff820b0bc6188c2b2815901ca276c2ea424988de043403f80230136008422f862306060b6c1248c571499092604f809b0c6604ce20981f480ff092432040238492190430a85550046121c00b8021027a037c026813300fe2cf454b810f16a104ce09e8b2110f501fe00b8021027a037c012808d009e14fc099807f08e2140448f81cb12f104ce0868021027a026c027804d05b204cc13782db185e117a16cc017004204f406f8001009e0b6229fc13d013602340278021002e30841f8807f05b20002243c017004204f406f80250136023402784c108de2c8428088bd18420fc403f853f00010b665f581cb090d008e00b810d00421554012809b00460b640d4846f0a02308450f82c30c851556164863a8a7f121c5a581cb0289048604e808d04c2013c0268017004618540d2853f115e04822a4cb69153a072c5af453f8cd2090431d44d98476177a124cb3f0a7e136430f8c190bee1464124810c8a7f136431043e98c5a1a341f4866e8a2b013c4918b6e87d3013c02680ef172a013c02680ef117e2aaa086c3e9021a18a429f8ad70a2a1524574453f8aaa18a40e685490a7d1556086892d0c290fa6011801703521554286410d8c2a143402680230abe15641f4810c8abf152430a8629009e01340908b9b0236044434a81c91555) (ReplayFast.packedGroup 6 0xbf420c44398f5a13a439084d50f550f563bd82eb0bee14643d7850507330f542ef843310b5077600b857103ba1dec3b88779013e1dca0eec571002e13141cc862d03b90f56120849083bb15c417585f10b9613143d387a503ba0c5c62384388733180431487ae802f005c30d422985d617c42e5877b0ee61dc431f81bc802f0ccc28484e7002e08a426285710c5a1412114c4e7002e13a427382a50ae214341cc822917c60f543d4422984521e7a284c5710a12139c00b450985d617c42e584c50c521ebc3098a251476142404e462985d617c42e585050f320b2451d83170e69184e4af872308710cce309862906661762314c4c50ae218a4315862d93aa06f2315c6210f6118a642b8621890606f230dc4e7002e1762309c57109ce0dfc22f422984521ea2199c14706650bfe15282fe89730afc3fe4091808e024215bc9b10906288206dc4b901b60ada306c9eb0379181623b899c82bb0fdc06e815c8bfb016c17d8098832f09c40cb45bd85b60c0a2c8c4770f01159e0de84830acd15c622c856f8bf60cda2abc6dd05861ada2a8c7ab05921cea29fc1bd08ea1df229bc1690825142627483db147513a636282c90d6d139616487ac89af058c0534091880a048c04881ea89ab0ffc0ed44d396da2a7c0e58b608997023c2c8449f893e1f1a264c713065a1bea130c94115ba07245734135826a023c130438b87161d5c1c8875887170e341c5875a896312c444584d3112912c626a84d71201127e36786d107aa1f1211cc569038a08e4181426184c20c0a21bc317086d05b60b6849f02ea1d7a24fc6f902da1d5221ac4350236044455944359592044c5bf42ef852e2d24177417182e21ae2038c07108fa022a202cc41042105b60b7816d118105c638c81710df1059625884bb02d205921fec4091102302a1e3c541005a0f1a099c407080a04ca0a2c1450c5d0e4e49781cb12510e2654b81c915310a8e58a81b1165909b65d5810b16e905160a281cb099109ae135893515ae07345ef426b97da14245ed426983f6184a0f2c037006a00020d6c367084101c647788f7080601c2094c06900ca0852086c4250a7e1da2074c3930b121604113856e804f09d40f18015857a2d2409a400d837a005400686da802b003408683db002a009c43b82c70e91009e00a810d07ba0f54006802701d20e9c163874c81d30f54163874a804f21e443e850d1011005608683db002a00343ea4015821a0fdc00683d507ba00541d383d50fad00565058886801b0054074800d004e04a2006c0e9002a04a400682c50906113c36a400d802a03a409484cb09d617c42e5800d058a1b4c21280f50d96118430d41298dbe03a608683db001b003400a865a801b003400a81e50dbd009e16382c50d69003600a810d07aa0f74013800d07de282c086801507aa009c16287a8801b003444782c7058a1ca2013c10d07ba0f5400a843509d20fdc0d64015804e00541fe4027802a04341ed89b3004e04341ea801501d20e9c62440e9804e04341ea8434804f04341ee89b9002b005423b84830de2114c376401589ca04341ed8015057e1fac07484c1021a005401383f307b6259450140e9821a139415f801507b6139c15180270fd60f6c26584eb0bde306c2f885d109ea20a42128c25104a06642858477011a0fec417881101d2244c1968a58804f0f741ed8826802b04341ea83f7002a14dc1fb8a0b0ca62c842ea80dd09720d540d08026802b0fdc08683d509ce0a8c09e853706e60dfc00a850d13d500562658015106e09a41c44015899613ac2f8857d073220dc4098651084a0e243018c25093e09b41358045062a175400a839710661544183832d183a04a45cf4537941626f2272c4e50dbd14c61ee880489cb04341ed87ff021a0f741ea84e489d3282c45d44e5900a10d61d38800871313ac2f88425071215c2086c1bd021a1b6c21a810d09ca1f4221ac4e9086a043431a4435886a04343f1443588b204343f1810d0a621f7427785f10ba2109421a87d5033209943144531821a13a423584ef0bf210fc2ab87db02ea171c3ec44e9821a1f420f2c2c50d89043623b810d03ca0cde22785bc821b04340f289be821b07942eb84cb09d217c42e5876903ca14c40ce810d08ee13a42f885d10f6a1834417410d821a139c15383370a6e18b219bc4cb09d217c42e88631066d14de27382a7021a0e9c302862a8a63043427382a70d7a17f42988537066d14c626585308bfb0e9c302877487130e242ea43e9842a193410b410d821a0fa41fec6330dbd0fa608683e909ce192a1f4c4e7054e1ccc3218804821b07941f4810d0d7a17f4378410d87fa0fa40f285c9021a11dc26584e90be21744417885b0c1b0274318881e821b223c2fe810c87fb0fa426584e90bf210fc1fe4537899613a42f885d10c621dea1fec60d0ef10fa60f284771019036e06e80db07d1079622c81e5136e079431c8a2d0dd6139c153864f0c8221320f2c63909ce0a9c0f283fd0c42139c265864b058e26344d984f5013a1cd44b085368c970a9c3254621874e192a1fec6210c720ff427382a70c82132c27485f10ba218c432c864f0ca91966371809d0dc11956413809d102d193e26584e90bf210fc30645318ee602743b843fd911e079626584e90be2172c3b4863903ca0ff429882c712bd14c626584e90be2)) (q (ReplayFast.packedGroup 6 0xc01882130ac2125c1b280bb04ba029c01181d700a208cc0fb844903aa110c15985da8063068c0f68cef18ea016c0288097047a09ec05a833508c60d740c281f6800711bc27c81a3026e04e41a080a3006200b447488850f2233bc0b4824b00a2025c11e827f04f613cc16a8003016a0d8c439403188de13e40358031044e12cc25a8c750625089e0d18341033e097412581d700a20d840208227094208f20d1c4130e1606840d185e1099e031c4e488a4890f13d42d98c5888270fe423784c10a020b9e25a84ad096612dc17342f583c2084a173c4c105ea13dc25e404992fa0124173841303510b9e17381a6890b22341e883a485af16c41e882d683930724135447f803a2f4a233c0610a7110e621c8782834b01240d2444781ba048221ccbd90f6d10d62ac830283c7078c0a3441985d617c42e8857d07fe0cb4490879b0b2e0b2c24e811f14ce0ab2018c1a3034200c21dacaf1076a2ada1efcbfb076a2e4a1a5c63b100d0d266098bfd1822300457a835d0623110c31141e9834e13042338311151a07a2188c14703d100462a98c9707720d7c008895284c30984600424186920d2a11fc241047e1b22130c48b173a0ecc5cc41c988320c441ef81c904c20edc55543df95aa0edc55443119282073c0e68944848b28dc59d82450622045c553424596760f7c54a423f848a08fc36b4241848208fc37b441988320edc5c5852f155d10b61dc8af4883b10d4243431d91360c7220dc46d183d10661308bdc84872fcc1af8bf88447034c23e817a83771b0c35d82430d7d06160c282230375104e4508a4c85a31ed40ce87808517295c36241dd83ba0a2c06e82d0880b11fc3fd44038f6e0b043fd419383261012092c40302491046238820901d510060f189a682bb01dc0ae43cb80d20f2a1eacc53088e30521e8c34f00190e666468300869f01d41cc8333069e0ef64e2870a873301d4199834f0bc201ec1fc8471132223a21a7c34f037a0ef423b8398877b114c1a785668733161c03a4397818a29321a7c37306670b2400b402f805e2732161c19905850b9e10689088297069c00b4075801a052c173834f00ea0fd4238893880eb0b9c175814b037a17c42e5876903320d3c03a84770bf210fc2be85a5027e0bac2f881bd069e052c17383f108e21f2423b85cb0ed2066403a84e7066501d638f831f00ea0db414e858e869f06f423b899d06ea0b9a0a5c14b12fe11dc2b5434d898a06f44ea859082970bac2fc843f0be21694173834f069a166c4b1855109ca28ec2f2814b08350d3617585f10b960d321a7c37905cd0d36218895f0ed21d0a0a5c4e50296171a09fc745109220bc42983d708361c4409f85c686670a9407180d313010bf61ee841c85cf03ac164c199098a183a161ca6b0379077e25d85d4823b10940de40eb81d615c44da80170ae2201c075c01701d61d82048c09107d103ae00b82e7058e03ac39c81df062a273a075c01705ce0b1c17e89cf058613141ca82c709d60adc2fc878d0b56153416486330c3e03ac08e42e7802e0b9c40081df100a0c561e884011029077e0ef89b30986168448683ef12ca2822173c01705fa201427386df0e660b9c154864285fb005c4d884c50c060c5c1d389b285cf14c436f42c98e7a0f7435b42c38e6e027c39a422987de05a41b78a0b0825065e216819683bb0e5c629419b88120dcc521805b06de14da0b9c5870ad5034609e80d0826b0b0c39740ed8af21bd2004c0090bc607fc2de40e99502104200bc135002e03a40ee82c9037a08a451f82eb0be2172c3dc8769008a17442c485f9087e17bc2d684c508ee0c544298781111e066c401883d0de22d642008ae1090612240b980ed090a0ef2114c229147d0b260ee8017026a03a417585f10afa0fcc17382c9037a11dc1d38421107a0fec3ae85d285cf07742fd881e85930bac2f885cb037a18fc51141dd802e04d416481bc81d30bac2f881ed03ba06f41648a3f0b9606f43dc8769008a0c5430282ab08ee214c0de85d10afa157c42480e90f350b2617585f10ba20c940e984830b020d341968a72845311dc429809f105d07761bf81dd037a0bac1d38477107a26742ea84bb059107761bf82eb0be2172c0de8477103e18fc4174135802e077409a82290ae220640de847710b60c344218a43065a09ea09ac571026a0b6e426851313ca210a09ac57106fe04d2114c5710e7e08a416187f2845306f417385d683bb005c2b8813509ce23c209ac5fb10b502763b481bc802f027400b81dd026a08a4117c2eb0bf210fc11787790eee0ffc35e83dd08310b2600988488453077400b809d04520b241bf849b0f010b2609a822f85d617c42e582fc845315c400b81dd013a04d417584c50592257c612849d074e175439c84bb0e76100c1a7859a826b04d43d6843907ee1b141ee84c514161ea42008c3a826b04d41bf849b0f6904d62cd85e30b7a08bc50f82db16420dfc09a409d83ba15c404e82eb0be2172c11482fd8f0a06f204ec4c50f4a1e9c04e83db0d89077600b85710f5e14140ee82eb0be215f42ef8a1f103220a408f8843146a06f20eec1dd0ef60bac2fb8519073107762b8849b06fe216a00bc1dd002e0ccc17e85d90ef2173c3ba804f0eed0bf62b8801703ba0bf4262862d07a90bf6199801703ba0bac3d685f9087e139c21c85cf093e) (ReplayFast.packedGroup 6 0x1cc0bd82fb05be06140cf417b89b6313425f8a27031d024e62681bb02f2038c22d81a701260bec0cf40938376116c0d38c4d02f2038c22e817b052e10d4049819e82f7313426d817a836f0914079418f8b8a07a42a084bb0572283c2df418592fa144427a8541078212ec140894d04060d9c20f896881770bc411583c08127024c05d825282f712ec13b854082f3071c0c781b681ab021c06a85ab02f6117423e80d280ff1b6c03f872e828709142ab408788ba050c0fb84db189a12fc22a817902021fd416087b10f0e30ac03d83c7010d05e622a8c4d111e20ac22d885710c203cc40d831703c20f640a481f503ba101c09d818502f10786447845b08aa075c07982650bba078414341f78286115447f847711f903b610b80ed041d07ce513862683d300ac00d8c3f073907860dd82fb04d625f42f685110489077662683f302ae0bc412241d7989a08e20eac97d0bd906ee158845d0c1906d623e883c834b139c0d1c477026d06860de8477137a139c1bf8136833f15241c481cf039a2d6a01ec03d16f5061608d8111156905e65e88acb02262e020bac3d3077505ce27f844a82d700cc07940d787ee0772067c0cf01ad058626384b0826f01344344003894a04dc27b84f9114206941038a7902c226bc0d48003157505a61cd83c482b717ec22e885282a70b2c17f414994361884229884e82871174220860c8283094417a413f847e06ea096c607028e100a086c3f1046903ce31086ed037a11dc22986f081cf1f3418140e186c60d7460740d7850a040a065cb2f16520ee458940c789921c6a001c0030b6d030e1ef81cb0769030616f8302817f138c14940b58f3e1daa055c43913ed02a614586ea814f14042558296810b285c4f4895680ff035c3ea404d8ade0132032c1bd010a01fc032856509de17c42d285f9087e15f40268173034604fa042c06500fe214c41788491462207a03fc07f07e61d142628065105e212428d86f080ff013426084f50836157c2628065105e21241c6808509d617c42be807f07cd021626086170ad501ce0f082dd05590136039885310b6019441786f1009a2372039c065105e0f5c20a885b013e13bc40f85f10bf216942be85d1087e01cc0de842502e6023409f407380ca20bc1eb82c310b50196032808500e6214c40f81bd133a10644244085810a15bc42d408580ca01cc4298085111e20f400b8199036a06f2042c085111e20f2042c80d00e6214c378817508562122041c603037901ce1d3853310920194262833710b6312c1e880730bfe005c30881bc80e709bc1d380131079019603283f5098615ac11a899c80cb0bac2f885d10b9606f4039806510b501ce1b981a302e5019608687b508c215b2028c1b3001d010e5b38b7103962a8a01ec479158500d63ba819d0f51003e0078bc080630ad4473400f97ee00d45fa806317e200c41ad803d001e00c45f983b317ed003e0428adb001e2dac5f88043006a2fd4018835b00e6015428e8c970a422fca018c03517ea0d745f8803517ea018c5fb803117de08b401ecadb0162324c008403197ee2fe4018816906ce09245f38bf115b602c4008878b08cd00d601a8c75166100d65fb800f16d601b401e8bc1015a05240328bf9006a2ecc5f883a300a22e4405f8415118501461b280510cf900d65e0800f16d6052401a406595b602ac0078b6b15b600dc03980550a3a325c5fb8bf106462fca028c959141d00d65fb800f16d62b6c05880c117e1003e0078bf2802300ec0be400f97ee0194007841500e601441cf83ef0576032c0418b91076e2e5c2d7855300222ddc01a8bf88107003c02883ef0576032c1d3839f17e20c245fb8073178205ac061405180a20dcc0074051806201940918b3117ee003c20a807300a22e441db808304862f040538c291765029e1d6814080a32fdc5f8806500e62b6c193851d192e0c8c5fc8af300a1020e0328bf717e2003c20a8073076e14842ca8c31067e2ddc1f18bb301d6031c073406597e22f04007813d082a01cc56d803b01622d340bc40519766003c20a8073064e148c19e81411781003e5088a13001e0904079813d001e0d940398031070e0144598849715b62fa4041828280a3003c1b28050801f003c5fb4051808e0d4c0a98050801f04b456d8bf500e62fcc0078b3101520ec41d98bf906ce059c205400f97ea2fcc1ac8bf1006204b456d803b00c6019405a813d178202c40be800f0a3a2fe466c836702ce086405340b5808e02d4070812d97ea2fc45c88bf717e62b6c1db803b164e1664293817d178103ce07180b5816a2fd40798bf106160e7c1d88a0b02a62cc402083430636162c64b8b2717e503ce03984090e0e2fe205ac0b51485030e6318bf8816b02d45f940b991020f440ad40b597ee0d041cf807317822fc46298309072a05ac5fc836b081605a40b1816705222ecc5c880c3076e03cc2a1854b06760dec18c83d107c102a6096832680e701cc5e0408383da07cc0fc8be703d22f5a039cadb02362fda028ca111426140201ac55d176500c65fb80b916622f0456d803502fa147405d8be9044202e4598805d015233641b08bf2804712fc14a400389ea0d040f6800313520b9c0d081fb0402239c0a1825d0496025c0cf8361008201ca001c4b31376068c237800301060852001c4f9096612b40d1846f00d6)))) (q (q (ReplayFast.packedGroup 6 0x11c09c8cf7129501263048486808f16344254043802219b2020c44d0cc100fe41883cf107d00f617082e2804f0b1c312401b9ade085a00ac88f004e16ac1ca804b114a03140788015003a294415383a70a560c1c01e40158762006c00a801d081d00562d58027111e032400e83a70a560ec40fd8015007e006c12b82a509960e6201fc88f0b56009c025801d072a0e9c2958a51054e03c44528307018a00f601982a7001a031c01e8bc8804f00740208a51003a137c50584ff0a5616ac4478027016e08540e383a7008203c418380b7007d0106013888f0a5603ac00e84df0762006c12b81c0804f282c27f888f0a5616ac00e83b1042e048c047813b02d6009c00d82a502d5009e52882a6803b01042b8801d141616ac44784f900961eec0d7839501f61e3200ec88f072a0aec2d5852b0ae201042718395098613fc27c83ef0f7600740138043085e05a45c483be80870e543c68b8904f90076048801d03250106020827104de010a020c27304e209bc1ca8047128e037c02084ce808f0e54238807912ae012c1f44043872a0aec27f83f70b560324048404184e609bc02c80fd18ad00fe07582a9007a003c5e38bb9158e2f2459281cb06861e4a01ec16d02e100be2008146805b356418240259302260c280401188aa116c00d83b1189a01fc016845d09960414008802512fa17b40db402580360ec4626807f005a117426581050aaa07140088047039218dc1b380f3025e10a41c98025018610b455c401188aa004401e83e51492037414c8355189a08e4456802d03c6004401e83e51492037414c8355189a08e445684b50a9e01cc0ff820501da0c0a008c03d07ee0aec008803d096a10f42a74011807a0fdc25f897d034e00bc35283e5149212d42238c230a9e08340c4820900fe0c1c22a803d07ca2924223817f07ee12d4186854f03da313400d83b104f204f401683030dea298c1558409007e010c130834900222e9c1db8c0c802302bc020806f0ae614b45e28ae50f160042021c02d00360ec4038403f87621024065803f0e0e0a8c0d883b3010d00fe1a48b17076e2cda01ec0f3007a006c1d88c4d00860b344f4803e808700f400d83b1189a285c01fc02d00360ec4626814908a20f4c5d580ef0e5e05bc5ea403d80360ec4204802d807a0fbc1f980e300360ec4626802d157a06da016c02d007a0fbc1f984f908aa011c00d83b1037631341bf836f007e0bec07282cf039100fe1818c4d037615a407184f104460c0c03f804700360ec40dd8c4d097e0bcc26980430092179c067810501aa051418e85590002024c26681ed007e02ec056835f01c1012643880c307720ecc5a1402d803600f462683b107de0fcc071845b005900f600d83b1189a12fc0bb81ad0842066c1c0845b007a069c4be86a50a1e0824181829d00fa01242f6814280fb108400d83b108b600f40d3819b0a1e08241148302807b108400d83b1033606b41bf8c4d037605dc22a8047097e039c0eb81c905f614040f980d905b207fc0b18159055a040c079841d00fa00f40e58acf01362a9a03ec04700fa2a940e5811105660342088caad02222b8a081c4290aad036600d83b101b1039e22a8c4d0472108400d83b103360dfc6268177008e12fc0e48501041603662ac832a81a306f43fc84750fe901fe1b9801b0762102403f801b01e605241e980d108b6069c1fc8c4d076209e402384290f3e039c22a823881a3006c079814900fe011c1d88c4d01a2285c071847f08f611141e9842912be1e7c0b7851681a3006c079814907a601fc02383b1189a036460a80d081b3040c082802b0aea028422881bf00490346071801b01e605241e983b1189a1144136813480ff03641fc83f501c60dcc079801b0762313403f8abd048901fe00d8c4d01c603cc0a483d3076211445ba807f01a205d206cc01b01e60dcc0a483d3076203642288409150d05de55e8420826b0ec42048af515422ae438380ef00fd03461d8839101a20e2a097c3cf07a6209a073c0ef07262ae2043cb8302362ada039c1ab03ce0c0a00dc01b008f11743c084550a7d006e22a8c4d010e01cc22d804700e6006c41c407d82ee2b7c0888aaa803701cc00d8c4d08b6021c07380f3026a11fc0e187d7036604bc03e417791620e4a03ec837006a01f448e8bda826b01cc043801b189a03cc0738244825f0c7c0da40e78bce285c081802b0386051439c407d8fae20e43d481d1106d011e206802d92fa040c0db401b80e6021c073801b005a305402383d4805b021c07181b6803706ec62680e50206041400d802d011e028c03e888506a20362073c073010e313406a8087025e06da06ac10301ce006c5454073989a136c0dc807281772d4c0e58a94815b02b428f806f02f62ea42944093952e2d945a881e502ed01ce25f81bb189a136c0bc80d5010e038c0ec819105e201cc22d845d01260bec09a81fd19de134c0c780f3030a02ec1598b4f1526046c5a3418f82f603ca09acc4d01c612fc26d81d9032204d4079817b030b14ec3fa41358376313422d80e301260bec25f84db03b2064417880f302f606140d9813482f705ec54c41858e821a843ef40938606024c288417b96de046c5a9417980e6021c071814281772a6c0e58b5c812700ac4be81c3033d01ce04380d501c6024c62681bb02f2116c26d84bf0176) (q (ReplayFast.packedGroup 6 0xb600084a3095200b44a483c3004900b64a480191266000425f84c309f600941d883a1123e03144f785ed1236085c49581f906fe1b62012c4bf09860dfc0294021803228540e68a3c800b006426084fb030e0092000c021098212fc0008a070096117a000c005004200d401680010072147464b8ca100ae00640228a45141a290418481cb007d01160e78c350092011450c4001804200040028035005a01540c68c5f13ae02c408d8a5514a60d842b1405580aa147401cc03902fa00644e981cf0d25015600c84fb0422325c02b8055145601145174057940227fc022c3090089015664b8019030601545228a41061225b402e83b1076e02f44cf828f020d01560e780b3043607bc02b85250af6091c1798338806b110401a40498032291461a8a1c800300d42208021000224ac5008a07005a27fc1848049007300644f980b3097e17a402a89ed022627dc152828d132d00060008005806a250c49f830908820d841908cdb003224cc00289268003006401c8001148a29a40e780b300ae14942bd830313c204ac19c4001807200d4025801900fe299452081cf0166015c28e83610002277203fc30900fe00e42208049003205f44e9407f861200e422081cf0166012402b404b888200644a48a4b14f600e40e780b314ee015c18480498a3a325c022c361064100fe0c08088806b130425f845e805b00d449f80451255009624081a68043008400c84c1094e128c25f845f054a0aa401684488043294c26084a7094612fc49b845f0882295452e8449003228e405984fd09f6008401283610232158a01ac03b007227fa010c04b024d006603f80490032008401a892b01e6272c049809e806b01fc25f8019098603cc01a803f00fe12fc2608035087200640798087097e006404084c3106220fc410811d0315020626084bf10b900d600c8049097e008415480f3002e00d4052808701460202052c4bf09860dcc06640a385d617c42be85a509fa130c3b98765045e07d41fd82f90eed00d625f804900420bac2f8857d0b4a0aa400b84c3003203cc27e83cd010e028c0ce8035187a0abc0a481f507f60be43d540a385d617c42be85a5003213f426084c3106e20a4157814903ea0fec17c8842810f17844f38949010e043c4d6402180320084079404989fa130c396890880430124010407f80fe130c071823b097e247c1d282eb0bee146424b849101a501fe05180f30986038c27e84bf09f601fc4b88025021e0a94146896a80ff130425f84c3090a042c08a807f13ad028e26084a7094612fc24b89a0810f13f42618a75072d012649b89d709fa130c27d8087022a057c01280c5009100864eb84fd09f624dc043811500420092049c9cb097e0a9427e84c3022a024c4ba815f01f2012204fc093022a00844ba4091898212fc05c40598b32016200cc0190122129c4cd4019812212a400c878c812713042618115021e25ac0ea8996810f021c4d1401980320a3c049828d0601026e26084bf034e02aa00cc4c10032069c04984bf09860a944fb843901520d3c41483db14b9006600c80a3097e0a94079893713ae13f427d8115021e009409d89a28033024c12a824f003212fc15280f3126e0c044eb8545021e268a049c09f0126026c24b84fb0122129c119826301ee266a04fc093012212fc1508a4f09fa129c25284fb001a16c40538b871335026e6c484bf054213040d389f7069602d425782d3149d024e25184ab097e151c11982310525024626084bf092e117a047c4c10986144c11786cc810f263c49b408189821dea03fc28d1325008e011871080fb0ffc1c686b280f3052428a89c3013e0182039c78f0d4a104409440718fca06cc3c1406f84b230ca031c98b143d018625c87e880bf17ec02640018002087a002c00100090176000833080b3000429e405187422622024ca4d01c5011e44580510f29010e1b384d68083028416f81310182055c0ac825b01020ab2018c3f30ec607d40d68133070a169a013c3170b9a28d2011c8910e9d0006000802309d6131400040238046009c2f885d10cc9009e2f885d108b2018c03086b108ca109c502402388ee17c42be802700461aaa013c57d130d008e02f80630d460fb41f5869107f6141a000c0430c92009c3368043008e000432482c50c7900060208023148600c402e80490002018c0308b33099a0ad459a8b2b00b20bdc30c405980c6017408b8b388093016427a8031099a053c25f804880b313d4018867d01460da407f8307061e227426e805902b20fdc4c84059829e313c039807900dd010632482bf0c8900c6018813900f6017c0318041061a115c02c86870d0a1a0c2cb85bb0756162434440598cba017c031805d00b21a7441383ed062e173202cc65700be018c02e85970b760ea41d583470b120c5c34840418062010403d815b00fa0162020c05f00c61ab434086a700e2165c1ff85bb075e0eac305850b0cee22a416585eb0846010203ec05f00c601741a284770b3e296c351407980fa01e4340407d80c601741a284770b3e16d434c407980be1a9c33b85f50d3501ce35584770d5901c634082bf0cfd01be345805988ee1a22018c151097e00c4024c58d0a01011e02c80470063018c02e806109ea04e4018895d0092259a018c139114213d403d8973006207ac02d80a50cf90166031805d00c2) (ReplayFast.packedGroup 6 0xbac2f885cb013a002c0cc8017000e00040cc83cb04760f44033801d08d60bac2fb8519092217fa000c01100020664003801d08d60f4417585f10ba20084004843109ce06f4212874f03a6057422f81970241007600884b50a9e0002008c00100160b241f280ea801317ec0058011001203ac17581990be2172c3b488b70002001c01284f50016002403a80eb03320bac2f885cb0ed2235c30a801d143e0084467858511a5002601280110002002c0038029117200241a740298002001c00a80250022002c2358037000600ac4004025802200040058007004a01342298003005222d2015c315116500a624188b68007000c1864025801603ac0cc82eb0be2172c3b488a3004201d417585f10afa0004003801d0016204c0928734802300941798010804b000400384f5004a1854026402580160004003801503420bac2fc843f0056234446a8025005100ae0058001000e005401f89210056120c229808a807f002c000800705e6005400682eb0be215f416588a9023e00fc241850308a620e46228020807f233c4698d51004100ae46787c111a500a646887c111a9000600083d08023002c0304001801600040148011005606f423b806500c100ae17585f10b9600aa008c02905d617c42e5801100570c5c07a84990105004600882eb0be2172c0058007002e066401587690406178c451402b80160bac2f885cb0022001c0cc87691146178c100826900c50046014800100160044262802b007e0afc23b88b8807f0afc45b402b862e020a014c0011445007e0758199013900061648007001603ac00884e7003e00041548098803f002c00882eb0be610c403c826f029206f400f8a710041007e4088b1d00410046199800b87a20bac2f885d10b96001c23881bd013a10940cc808d0022002c02f8325063e01bc0e9858106520d441b6802b007a016a005c01f07a20bac2f885cb013a06642e881bd000e109404684e70292008448682b713a2138416582a90015007e17585f10b9602740cc85d1037a001c212808d09ce0fc423b8137005a2432008c007086201ca003c1bd000e0bac2f885cb0ed206640088017003e0de4117401f8ece00462fd834d05d617c42e582d10ed21f3a003c5a1000e196c2e082eb0be2172c3cb84610c7e10ea003c02105d617242e083a7065e077c00940038082000c008800500f600fc13f84ad096a08f4003814d0e4e07640f8810907921c1a003c02118ea001a008c4f909ee13d41f488a102b1000e04c801100b6007c27c82070006056200fca4309f213d4014807b0b26191a008c2fb003d00162b8800500220c0c182876307020dbc01e82a480830c14181801f891a025a002c005003e07d401fc38f0bf9007e12782550ec60fcc00f820b02b2010c0fa403b87fe0082000c001122500e60008786806f000454640358002160a019c00108d100b6000896480570004249402986e600a4008802d053e00a4008802d006a14ac042840908ba116c1de8033005500d6014801118a612d42ad84710b4100a62958021007200a41b98035005200e4202402986e600e4016852b081200a405c803b007d00a62958409006e00a40168085089e036c5688161054a061c020888110c60ff45d18c07076e011a020c4eb0bf210fc079814911da0bf201dc52b005a02e4204802d0a5602141528ba3180a0bcc09e8aed00762afc5e6403f85d200fa01bc3f5006e01ac06b4037807211c42368036807f0a9c16b8c0280730004080802d133211b4238803907a2141201cc99908e2181a01bc02d025a0f442e1402d805a0dd419c802d06e614ac62680370042069c204803901e610e44408ad917ca046c5de4039829203cc1ee89e4806f1114000837706d62c8c01e846d005a0fd462d88850a0100b61fa802d057500d60a4804f06ad00b625a859c8057069c12f8707015204fc5f0401f80021402002c00107e611c4002878700f6133c00f88a103520fa200dc00108d601ec0a083f904de019c27a849506fa191c00d813105ca2e82010c1bd09060084422402585ee2702010c4530ba606f200cc0410655002e1378224800b0434000c0010016128c25f84a9078a00b400c89371472128c00584a9078a00041d88005005601140074001804a002c00284ab097e000405f8034800300640128a3d000a285410e893b01660084000848f0982130c179824d0aee1e2c2f4886d006e27ec0ea8984804b00041bf84a3000a12ac01c829b1712009201cc4ab00920ae400c84bf05fe00e2005c4ab001600041bf8025000a128c53e8167053600fa005c02500020dfc1b3800a809300940b1800106fe30b4012404586c20c42015ca7b00a235b452a4005800a000425184a9007e114c0e1802b0a8100fe000837f004a0d9c00c84ab01d2002c181803910aa29ba01cc4c1097e0b5a002c00106fe0094229800514fa028401c4005803213ec00084530d2e0014108837f094612a41e2828d14ba023c04d403980020dfc1c1802506ce128c254809510d500d61508a4e805b0a24152402580020dfc25184a9077e215454280250a0629ba012c4a909460efc000837f006a00b400c802510aa2a145258a7b06c602cc1108039135a0ee402c852080730a2404840258952128c1df8001004a29da01ac00114c2275c1bf8a5d082e297453084a3095229541df83b31069))) (q (q (ReplayFast.packedGroup 4 0x3e01d846b001e005c108821500da094401481bd08b2000400a802100560b94176811f000e0034196802680570bbc0b284ae802b00ec0088037001e0b2c22c81bd0002109400a82bd002e05cc016401584ce09bc00a4017805206640de84590002008400b811f000e00341c68436802f00ec008800f057a005c03b8154802f116413a81a8802b008400b801509da1aca014c4f5007200f2007c4530d2e00a401d823700d2136417282a10056003a01bc46b006e00f6008803b8c3a0dc41c182a50e3e00f42c7403380060bcc0084003800610cc012400180022172015c00100e100a60008862804b000443a401f8002100a00ec0010c0d005e0008880802b00040ca401380021e72008c00113c50036000882080170004407400980021f92003c001106100162fd8136800317ec0008459009900060de84e703460dfc000884d000a03cc01d81da800b06940028001090614d2002c05f0002002428a80090002001c00285c28013001c1f9802d006600040a585a8800f00240058007001a095c010800d09ce054c4e840078012001c005803305d609bc01085f300020ffc00985b914fe004400a88cd065a23ea008c8e5065a2322005c0011222120c229890e800f0024003800100060b6a004c0010c01001e28a800185d617c42e5800b003e) (ReplayFast.packedGroup 2 0x5240198007004200041568297023e09bc2d180088003000c010803b001613d423580350066001c0178149037a1164000842503a62d14006800909a20b4c03e857f04ce047c5d0400d8006008401d800b09ea11ac01a8033000e05240de845900021094454801b023e008c0064003801e00dc01d80030021)) (q (ReplayFast.packedGroup 1 0x7400280070002000c27a803508e60fcc0fa80310031001e0008460800b00040a3400380260006002803b004a00ec008803b001611ac00184f5006a) (ReplayFast.packedGroup 0 0x4fe85fb000604dc01d8459003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24938 : (runProg 6 (evenMask 217) (s24938,get4 s24938 0) p24938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h3 h15 h26 h28 h30 h55 h63 h64 h76 h80 h84 h90 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u108 := (R u116 (R u104 (R u100 Z1861 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s24938 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5343 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R Z6374 u99 99),Z1108,Z1108⟩,⟨(R u63 Z2407 63),(R Z7727 u108 108),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3880⟩,⟨⟨Z296,Z5438,Z296,Z296⟩,⟨(R Z1363 u28 28),(R Z6658 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u63 (R u55 Z2833 55) 63),Z4459⟩,⟨⟨(R Z541 u76 76),Z5809,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6889,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z4862 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z6130 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z7194 u80 80) u98 98),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3609,(R (R (R Z5085 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5371 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u55 (R u7 Z1139 7) 55),Z6428,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z4042 u76 76)⟩,⟨⟨(R u71 Z330 71),Z5519,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6744 u68 68) u108 108),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4632 u109 109)⟩,⟨⟨Z605,(R Z5960 u68 68),Z605,Z605⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z6932 u80 80),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z3353,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z897,Z6192,Z897,Z897⟩,⟨Z2140,(R (R Z7253 u28 28) u108 108),Z2140,Z2140⟩,Z3675,(R (R Z5194 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1195,(R Z6502 u98 98),Z1195,Z1195⟩,Z2613,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R u1 Z392 1),Z5636,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z6779 u68 68) u80 80),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨Z654,(R (R Z6000 u68 68) u98 98),Z654,Z654⟩,⟨Z1924,Z7042,Z1924,Z1924⟩,Z3422,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R Z966 u84 84),(R Z6264 u98 98),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z7413 u28 28) u80 80),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3758,Z5270⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5409 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1231 u84 84),(R Z6558 u28 28),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u55 Z2731 55),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R Z488 u76 76),Z5771,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1584,(R Z6815 u68 68),Z1584,Z1584⟩,(R u121 Z3059 121),(R (R (R Z4788 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z6064 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z7086,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,Z3501,Z5042⟩,⟨⟨Z1051,(R (R Z6322 u80 80) u99 99),Z1051,Z1051⟩,⟨(R Z2266 u36 36),Z7519,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3829,(R (R (R Z5323 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5347 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1115,Z6392,Z1115,Z1115⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z7755 u28 28) u108 108),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3884⟩,⟨⟨(R u7 Z316 7),Z5476,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1373,(R Z6713 u68 68),Z1373,Z1373⟩,(R u63 (R u55 Z2840 55) 63),(R Z4539 u117 117)⟩,⟨⟨Z547,(R Z5821 u109 109),Z547,Z547⟩,⟨(R u1 Z1663 1),(R Z6893 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3318,(R Z4869 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z6142 u99 99),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2083,Z7202,Z2083,Z2083⟩,Z3620,(R Z5110 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5376 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),Z6460,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2541 121),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨Z334,(R (R Z5562 u109 109) u117 117),Z334,Z334⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6750 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2952 121),Z4654⟩,⟨⟨(R Z620 u15 15),(R (R Z5972 u68 68) u80 80),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1871,(R (R Z6939 u80 80) u99 99),Z1871,Z1871⟩,Z3372,Z4930⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6208 u99 99),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z7275 u99 99),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3712,(R (R Z5199 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5394 u26 26) u90 90) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1205,Z6512,Z1205,Z1205⟩,(R (R Z2665 u99 99) u119 119),(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R u65 Z421 65),Z5711,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z6784 u68 68) u80 80),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u57 Z3021 57),(R Z4771 u76 76)⟩,⟨⟨Z663,(R (R Z6014 u68 68) u108 108),Z663,Z663⟩,⟨(R u104 Z1952 104),Z7054,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3428,Z4956⟩,⟨⟨Z971,Z6284,Z971,Z971⟩,⟨(R Z2241 u99 99),(R (R Z7447 u28 28) u80 80),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3775,(R Z5287 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5415 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R Z6574 u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2812 126),(R (R Z4302 u26 26) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5790 u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1601 u127 127),(R (R Z6835 u68 68) u108 108),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z751 71),Z6092,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2018 71),Z7096,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3509,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R Z1074 u117 117),(R (R Z6336 u80 80) u108 108),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7578 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3837,(R (R Z5329 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5363 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1124 u94 94),(R Z6410 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2452 u127 127),(R (R Z7827 u99 99) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u71 Z321 71),(R Z5499 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1388,(R Z6731 u68 68),Z1388,Z1388⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z4575 u117 117)⟩,⟨⟨Z553,(R Z5839 u117 117),Z553,Z553⟩,⟨(R u65 Z1704 65),Z6898,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3322,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨(R u65 Z853 65),Z6172,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2095 57),(R Z7217 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3644,(R Z5124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5380 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),(R Z6468 u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2560,(R Z4154 u84 84)⟩,⟨⟨(R u7 Z339 7),(R Z5581 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1455 30),(R (R Z6754 u28 28) u68 68),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u121 Z2957 121),(R Z4711 u117 117)⟩,⟨⟨Z628,(R Z5984 u68 68),Z628,Z628⟩,⟨Z1893,(R Z6961 u28 28),Z1893,Z1893⟩,Z3378,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z922,Z6224,Z922,Z922⟩,⟨Z2189,(R Z7298 u80 80),Z2189,Z2189⟩,Z3729,(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5399 u26 26) u90 90) u117 117),Z158,Z158⟩,⟨Z1212,(R Z6536 u28 28),Z1212,Z1212⟩,(R u116 Z2697 116),(R (R Z4279 u26 26) u90 90)⟩,⟨⟨(R u65 Z428 65),Z5722,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,(R (R Z6790 u68 68) u80 80),Z1558,Z1558⟩,(R u63 (R u57 Z3031 57) 63),(R Z4777 u76 76)⟩,⟨⟨Z687,Z6032,Z687,Z687⟩,⟨(R u104 Z1965 104),(R Z7068 u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3445,Z4976⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z6304 u80 80),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2248,(R (R (R Z7464 u80 80) u98 98) u108 108),Z2248,Z2248⟩,Z3803,(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨Z269,Z5426,Z269,Z269⟩,⟨(R u121 Z1276 121),(R Z6588 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2818 126),Z4334⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5794 u109 109),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R Z1605 u127 127),(R (R (R Z6865 u68 68) u99 99) u108 108),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u116 Z3106 116),(R (R (R Z4796 u26 26) u76 76) u90 90)⟩,⟨⟨Z774,(R Z6110 u80 80),Z774,Z774⟩,⟨(R u104 (R u100 Z2062 100) 104),Z7104,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z3522,(R (R (R Z5077 u26 26) u84 84) u90 90)⟩,⟨⟨(R u30 Z1078 30),Z6356,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u126 Z2388 126),(R (R Z7589 u28 28) u98 98),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3859,(R (R Z5333 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5367 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z6418 u98 98),Z1129,Z1129⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z3999 u76 76)⟩,⟨⟨(R u71 Z326 71),Z5515,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,(R Z6735 u68 68),Z1392,Z1392⟩,(R u57 Z2939 57),(R Z4607 u117 117)⟩,⟨⟨Z561,(R Z5869 u117 117),Z561,Z561⟩,⟨(R Z1733 u36 36),Z6918,(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z3335,(R Z4887 u76 76)⟩,⟨⟨Z864,Z6180,Z864,Z864⟩,⟨(R u121 Z2119 121),(R Z7241 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3651,(R (R (R Z5168 u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5385 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1172 71),(R Z6494 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4178 u84 84)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5605,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1496 u94 94),(R (R Z6760 u68 68) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 Z2961 121),(R Z4749 u76 76)⟩,⟨⟨(R Z650 u109 109),(R (R Z5992 u28 28) u68 68),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1920 u117 117),(R Z7023 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3386,(R (R Z4943 u26 26) u90 90)⟩,⟨⟨(R Z942 u3 3),Z6248,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2207,(R (R Z7401 u28 28) u80 80),Z2207,Z2207⟩,Z3737,Z5222⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z1224,(R Z6546 u28 28),Z1224,Z1224⟩,(R u116 (R u100 Z2704 100) 116),(R (R Z4286 u26 26) u90 90)⟩,⟨⟨Z462,Z5754,Z462,Z462⟩,⟨(R Z1574 u15 15),(R Z6803 u68 68),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R u121 Z3046 121),(R Z4782 u76 76)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6048,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u7 Z1990 7),(R Z7079 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3471,(R Z5013 u109 109)⟩,⟨⟨Z1044,(R (R Z6312 u28 28) u80 80),Z1044,Z1044⟩,⟨Z2255,(R Z7494 u99 99),Z2255,Z2255⟩,Z3823,(R (R (R Z5319 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨Z292,Z5434,Z292,Z292⟩,⟨Z1341,(R Z6632 u99 99),Z1341,Z1341⟩,(R u55 Z2828 55),(R Z4390 u109 109)⟩,⟨⟨Z531,Z5800,Z531,Z531⟩,⟨Z1614,Z6885,Z1614,Z1614⟩,(R u126 Z3198 126),(R Z4836 u76 76)⟩,⟨⟨(R Z780 u15 15),Z6118,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u104 Z2070 104),(R Z7188 u80 80),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3548,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨Z1088,(R Z6364 u28 28),Z1088,Z1088⟩,⟨(R u126 Z2394 126),(R Z7594 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3863,(R (R Z5337 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1109,(R Z6376 u99 99),Z1109,Z1109⟩,⟨(R u63 Z2413 63),(R Z7738 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3881⟩,⟨⟨Z298,(R Z5439 u117 117),Z298,Z298⟩,⟨Z1369,Z6664,Z1369,Z1369⟩,(R u63 (R u55 Z2836 55) 63),(R Z4523 u109 109)⟩,⟨⟨(R Z543 u76 76),(R Z5817 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6890,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u63 (R u55 Z3231 55) 63),(R Z4865 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z6132 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z7195 u80 80) u99 99),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3610,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5373 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),Z6440,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2509 57),(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u71 Z331 71),(R Z5538 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6745 u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u121 Z2949 121),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z606,(R Z5964 u68 68),Z606,Z606⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z6933 u80 80),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,Z3355,Z4926⟩,⟨⟨Z909,(R Z6194 u28 28),Z909,Z909⟩,⟨Z2151,(R Z7254 u28 28),Z2151,Z2151⟩,Z3707,(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,(R Z6504 u98 98),Z1197,Z1197⟩,(R u55 Z2632 55),(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z5643 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z6780 u68 68) u80 80),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4765 u76 76) u84 84)⟩,⟨⟨(R u30 Z655 30),(R (R Z6002 u68 68) u99 99),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1931,(R Z7049 u108 108),Z1931,Z1931⟩,Z3424,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z967 u84 84),(R Z6268 u99 99),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2238 u108 108),(R (R Z7419 u80 80) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3760,Z5275⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5410 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1233 u84 84),(R Z6560 u28 28),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u55 Z2735 55),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5772,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1585,(R (R Z6825 u68 68) u108 108),Z1585,Z1585⟩,(R u121 Z3060 121),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z746 71),Z6068,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z7088 u99 99),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,Z3503,(R Z5047 u117 117)⟩,⟨⟨Z1054,(R (R Z6324 u80 80) u99 99),Z1054,Z1054⟩,⟨(R Z2267 u36 36),(R (R Z7527 u28 28) u108 108),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3830,(R (R Z5324 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1118,Z6404,Z1118,Z1118⟩,⟨(R Z2449 u109 109),(R (R Z7763 u28 28) u108 108),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3885⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),Z5479,(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨Z1374,(R Z6715 u68 68),Z1374,Z1374⟩,(R u63 (R u55 Z2842 55) 63),Z4543⟩,⟨⟨Z548,(R (R Z5828 u109 109) u117 117),Z548,Z548⟩,⟨(R u1 Z1666 1),(R Z6894 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3319,(R Z4870 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z6144 u99 99),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2086 57),Z7204,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3632,(R (R Z5111 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5377 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z6462 u98 98),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,(R u121 Z2542 121),(R Z4131 u84 84)⟩,⟨⟨(R u7 Z335 7),(R Z5563 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,(R Z6751 u68 68),Z1447,Z1447⟩,(R u121 Z2953 121),(R Z4659 u117 117)⟩,⟨⟨(R Z621 u15 15),(R Z5974 u68 68),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1876,(R Z6940 u80 80),Z1876,Z1876⟩,Z3373,Z4931⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6212,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z7287 u108 108),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3713,(R (R (R Z5200 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1206,(R Z6518 u108 108),Z1206,Z1206⟩,(R u116 Z2693 116),(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R u65 Z422 65),Z5715,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R (R (R Z6785 u68 68) u80 80) u98 98),Z1553,Z1553⟩,(R u57 Z3022 57),(R Z4773 u76 76)⟩,⟨⟨(R u30 Z664 30),(R (R Z6016 u68 68) u108 108),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u104 Z1953 104),Z7055,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3430,Z4957⟩,⟨⟨Z973,(R Z6294 u80 80),Z973,Z973⟩,⟨Z2243,(R (R (R Z7449 u28 28) u80 80) u108 108),Z2243,Z2243⟩,Z3776,(R (R Z5288 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5418,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1250 57),(R Z6576 u99 99),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u126 Z2813 126),(R (R Z4306 u26 26) u90 90)⟩,⟨⟨Z493,(R Z5791 u109 109),Z493,Z493⟩,⟨(R Z1602 u127 127),(R (R (R Z6844 u28 28) u68 68) u108 108),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z754 u80 80),Z6102,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z7097 u28 28),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z3517,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z1075 u117 117),(R Z6340 u80 80),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7581 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3840,(R (R Z5330 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5364 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1126 u94 94),(R Z6412 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7837 u108 108),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R u71 Z322 71),Z5500,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1389,(R Z6732 u68 68),Z1389,Z1389⟩,(R u116 (R u104 Z2916 104) 116),(R Z4590 u109 109)⟩,⟨⟨Z555,(R Z5847 u117 117),Z555,Z555⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z6902 u80 80),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,Z3325,(R (R Z4881 u76 76) u109 109)⟩,⟨⟨(R u65 Z854 65),(R Z6174 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2102 57),(R Z7220 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3645,(R Z5146 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5382 u26 26) u90 90) u109 109),Z35,Z35⟩,⟨(R u71 Z1163 71),Z6472,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4162 u84 84)⟩,⟨⟨(R u7 Z340 7),Z5601,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R Z6755 u68 68),Z1461,Z1461⟩,(R u121 Z2958 121),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z646,(R Z5986 u68 68),Z646,Z646⟩,⟨Z1894,Z6976,Z1894,Z1894⟩,Z3382,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z926,(R Z6236 u80 80),Z926,Z926⟩,⟨Z2194,(R Z7322 u28 28),Z2194,Z2194⟩,Z3732,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z5400 u26 26) u90 90),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1217,(R (R Z6538 u28 28) u98 98),Z1217,Z1217⟩,(R u116 (R u100 Z2698 100) 116),(R (R Z4280 u26 26) u90 90)⟩,⟨⟨(R u65 Z431 65),(R Z5734 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1560 63),(R (R Z6798 u68 68) u98 98),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u57 Z3032 57),(R Z4778 u76 76)⟩,⟨⟨Z696,Z6036,Z696,Z696⟩,⟨(R u104 Z1966 104),(R Z7069 u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3446,Z4984⟩,⟨⟨Z1023,(R Z6306 u80 80),Z1023,Z1023⟩,⟨Z2249,(R (R Z7471 u80 80) u99 99),Z2249,Z2249⟩,Z3805,(R (R Z5316 u26 26) u90 90)⟩⟩,⟨⟨⟨Z270,(R Z5427 u117 117),Z270,Z270⟩,⟨(R u121 Z1277 121),Z6592,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2821 u117 117),Z4342⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5796,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1606,(R (R Z6866 u68 68) u99 99),Z1606,Z1606⟩,(R (R Z3120 u108 108) u128 128),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨Z776,(R Z6112 u80 80),Z776,Z776⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R Z7133 u28 28) u108 108),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3524,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨Z1079,Z6358,Z1079,Z1079⟩,⟨(R u126 Z2390 126),(R (R Z7590 u28 28) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3860,(R (R Z5334 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5368 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R Z6420 u98 98),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2477 u46 46) u64 64),(R Z4030 u76 76)⟩,⟨⟨(R u71 Z327 71),Z5516,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,(R Z6736 u68 68),Z1393,Z1393⟩,(R u57 Z2940 57),Z4611⟩,⟨⟨Z564,(R Z5954 u68 68),Z564,Z564⟩,⟨(R Z1734 u36 36),Z6919,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z3337,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨Z868,Z6184,Z868,Z868⟩,⟨(R u121 Z2123 121),(R Z7244 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3663,(R (R Z5183 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R Z6496 u28 28),Z1182,Z1182⟩,(R u116 Z2587 116),(R (R Z4190 u26 26) u90 90)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5618,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1497 u94 94),(R Z6761 u68 68),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u121 Z2963 121),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R Z651 u109 109),(R Z5994 u68 68),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z7038 u80 80),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3388,(R (R (R Z4944 u26 26) u90 90) u109 109)⟩,⟨⟨(R Z943 u3 3),Z6252,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2212,(R (R Z7407 u80 80) u108 108),Z2212,Z2212⟩,Z3738,(R Z5231 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z5405 u26 26) u90 90),Z194,Z194⟩,⟨Z1228,(R Z6548 u28 28),Z1228,Z1228⟩,(R u116 (R u100 Z2706 100) 116),(R (R Z4287 u26 26) u90 90)⟩,⟨⟨Z473,Z5759,Z473,Z473⟩,⟨Z1580,(R (R Z6808 u28 28) u68 68),Z1580,Z1580⟩,(R u121 Z3047 121),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z703 u94 94),Z6052,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u7 Z1992 7),Z7082,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3472,(R Z5021 u109 109)⟩,⟨⟨Z1046,(R Z6316 u80 80),Z1046,Z1046⟩,⟨Z2258,(R Z7497 u108 108),Z2258,Z2258⟩,Z3824,(R (R Z5320 u26 26) u90 90)⟩⟩,⟨⟨⟨Z293,(R Z5435 u109 109),Z293,Z293⟩,⟨Z1352,(R (R Z6638 u99 99) u108 108),Z1352,Z1352⟩,(R u55 Z2829 55),Z4402⟩,⟨⟨Z535,(R Z5803 u117 117),Z535,Z535⟩,⟨Z1637,(R Z6886 u80 80),Z1637,Z1637⟩,(R u126 Z3204 126),(R Z4857 u76 76)⟩,⟨⟨(R Z782 u15 15),Z6120,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u104 Z2071 104),(R Z7189 u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3550,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩,⟨⟨Z1103,Z6366,Z1103,Z1103⟩,⟨Z2401,(R (R Z7614 u99 99) u108 108),Z2401,Z2401⟩,Z3866,(R (R Z5338 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5345 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1112,Z6380,Z1112,Z1112⟩,⟨Z2432,(R (R Z7745 u28 28) u98 98),Z2432,Z2432⟩,Z3882⟩,⟨⟨(R u7 Z305 7),Z5441,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1370,(R Z6690 u108 108),Z1370,Z1370⟩,(R u55 Z2837 55),Z4527⟩,⟨⟨(R Z544 u76 76),(R Z5818 u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6891 u28 28),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4866 u76 76)⟩,⟨⟨(R u1 Z823 1),Z6134,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z2076 104),(R (R Z7198 u80 80) u108 108),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3611,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1143 7),Z6452,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2512 57),(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u71 Z332 71),(R Z5555 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6748 u68 68),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u121 Z2950 121),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z609,(R Z5968 u68 68),Z609,Z609⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z6936 u28 28) u80 80),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,Z3357,Z4927⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6196 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7261 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3708,(R (R Z5197 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,(R Z6506 u99 99),Z1200,Z1200⟩,(R u116 Z2643 116),(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R u65 Z415 65),Z5644,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z6782 u68 68) u80 80),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨Z657,(R (R Z6004 u68 68) u99 99),Z657,Z657⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z7050,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3425,(R (R Z4949 u26 26) u90 90)⟩,⟨⟨(R Z968 u84 84),Z6272,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z7431 u80 80),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3762,Z5278⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1234 u84 84),(R Z6570 u98 98),(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R (R Z2744 u54 54) u61 61),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5775 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1591,(R Z6826 u68 68),Z1591,Z1591⟩,(R Z3069 u127 127),(R (R (R Z4790 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z6076 u99 99),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7091 u108 108),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3505,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z1072 u117 117),(R Z6328 u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2310,(R Z7561 u108 108),Z2310,Z2310⟩,Z3833,(R (R Z5325 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5349 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1121,Z6406,Z1121,Z1121⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z7800 u98 98) u99 99),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3886⟩,⟨⟨(R u71 Z319 71),(R (R Z5484 u109 109) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,(R (R Z6716 u68 68) u80 80),Z1375,Z1375⟩,(R u55 Z2848 55),Z4554⟩,⟨⟨Z550,(R Z5829 u109 109),Z550,Z550⟩,⟨(R u1 Z1672 1),Z6895,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3320,(R Z4874 u76 76)⟩,⟨⟨(R u65 Z849 65),Z6148,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2089 57),(R Z7211 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3633,(R Z5112 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z6464 u98 98),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,(R u121 Z2548 121),(R Z4138 u84 84)⟩,⟨⟨(R u7 Z336 7),(R Z5577 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1449 30),(R Z6752 u68 68),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u121 Z2954 121),Z4663⟩,⟨⟨(R Z623 u15 15),(R Z5976 u68 68),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1879,(R (R Z6942 u80 80) u108 108),Z1879,Z1879⟩,Z3375,Z4934⟩,⟨⟨Z917,(R Z6218 u108 108),Z917,Z917⟩,⟨(R Z2187 u98 98),(R Z7293 u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3716,(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5397 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1207,Z6524,Z1207,Z1207⟩,(R u116 Z2694 116),(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R u65 Z424 65),Z5719,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,(R (R (R Z6786 u68 68) u80 80) u99 99),Z1554,Z1554⟩,(R u63 (R u57 Z3029 57) 63),(R Z4774 u76 76)⟩,⟨⟨Z683,(R Z6020 u68 68),Z683,Z683⟩,⟨(R u104 Z1954 104),Z7059,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3437,Z4959⟩,⟨⟨Z976,(R Z6296 u80 80),Z976,Z976⟩,⟨Z2245,(R (R Z7450 u28 28) u80 80),Z2245,Z2245⟩,Z3780,Z5296⟩⟩,⟨⟨⟨Z247,(R Z5423 u109 109),Z247,Z247⟩,⟨(R u57 Z1251 57),Z6580,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u126 Z2815 126),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z497,(R (R Z5792 u109 109) u117 117),Z497,Z497⟩,⟨(R Z1603 u127 127),(R (R Z6845 u28 28) u68 68),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨Z770,Z6104,Z770,Z770⟩,⟨(R u104 Z2059 104),Z7098,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3519,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩,⟨⟨Z1076,Z6350,Z1076,Z1076⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7584 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3854,(R (R Z5331 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z5365 u26 26) u90 90) u109 109),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1127 u94 94),Z6414,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2454,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z324 71),Z5501,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,(R (R Z6733 u68 68) u80 80),Z1390,Z1390⟩,(R u104 Z2920 104),Z4602⟩,⟨⟨Z557,(R Z5864 u117 117),Z557,Z557⟩,⟨Z1718,(R Z6913 u108 108),Z1718,Z1718⟩,Z3326,(R Z4883 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z6176 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2112 121),(R Z7223 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3647,(R Z5163 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5383 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),(R Z6480 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4170 u84 84)⟩,⟨⟨(R u7 Z342 7),Z5603,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1487,(R (R Z6756 u68 68) u98 98),Z1487,Z1487⟩,(R u121 Z2959 121),(R Z4734 u76 76)⟩,⟨⟨(R Z647 u109 109),(R Z5988 u68 68),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1895,Z7003,Z1895,Z1895⟩,Z3384,(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R Z938 u3 3),Z6240,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2196,(R Z7398 u80 80),Z2196,Z2196⟩,Z3733,(R (R Z5205 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z5401 u26 26) u90 90),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1222,(R (R Z6542 u28 28) u99 99),Z1222,Z1222⟩,(R u116 (R u100 Z2700 100) 116),(R (R (R Z4282 u26 26) u90 90) u109 109)⟩,⟨⟨Z440,Z5735,Z440,Z440⟩,⟨Z1564,(R (R Z6799 u68 68) u99 99),Z1564,Z1564⟩,(R u57 Z3033 57),(R Z4779 u76 76)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6040,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1975 u98 98),(R Z7073 u80 80),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3469,Z4989⟩,⟨⟨Z1027,(R Z6308 u80 80),Z1027,Z1027⟩,⟨Z2252,(R (R Z7483 u80 80) u108 108),Z2252,Z2252⟩,Z3806,(R (R Z5317 u26 26) u90 90)⟩⟩,⟨⟨⟨Z289,Z5429,Z289,Z289⟩,⟨(R u121 Z1279 121),(R (R Z6604 u98 98) u99 99),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u55 Z2826 55),Z4358⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5797,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R u30 Z1608 30),(R (R Z6878 u68 68) u108 108),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4818 u76 76) u109 109)⟩,⟨⟨Z777,Z6114,Z777,Z777⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z7167 u108 108),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3545,(R (R (R Z5079 u26 26) u84 84) u90 90)⟩,⟨⟨(R u30 Z1081 30),Z6360,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u126 Z2391 126),(R Z7591 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3861,(R (R Z5335 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R Z6422 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u71 Z328 71),(R Z5517 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1427,(R Z6737 u68 68),Z1427,Z1427⟩,(R u57 Z2945 57),(R Z4623 u109 109)⟩,⟨⟨(R Z569 u28 28),(R Z5956 u68 68),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1735 u36 36),Z6923,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z3351,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨Z877,Z6188,Z877,Z877⟩,⟨(R u121 Z2125 121),Z7245,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3666,(R (R Z5187 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5387 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1187,Z6498,Z1187,Z1187⟩,(R u116 Z2599 116),(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z387,(R (R Z5628 u109 109) u117 117),Z387,Z387⟩,⟨(R Z1498 u94 94),(R (R Z6764 u68 68) u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u121 Z2964 121),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨Z652,(R Z5996 u68 68),Z652,Z652⟩,⟨(R (R Z1922 u109 109) u117 117),Z7039,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3390,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z958,(R Z6256 u28 28),Z958,Z958⟩,⟨Z2214,(R Z7408 u80 80),Z2214,Z2214⟩,Z3739,Z5240⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5406 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z6554 u28 28) u108 108),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u116 (R u100 Z2709 100) 116),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z484,(R Z5766 u109 109),Z484,Z484⟩,⟨Z1581,(R (R Z6811 u68 68) u99 99),Z1581,Z1581⟩,(R u121 Z3048 121),(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6056,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z7083,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,Z3488,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z1047,(R (R Z6318 u80 80) u98 98),Z1047,Z1047⟩,⟨Z2261,(R Z7515 u99 99),Z2261,Z2261⟩,Z3827,(R (R Z5321 u26 26) u90 90)⟩⟩,⟨⟨⟨Z294,Z5436,Z294,Z294⟩,⟨Z1358,(R (R Z6640 u99 99) u108 108),Z1358,Z1358⟩,(R u63 (R u55 Z2830 55) 63),Z4404⟩,⟨⟨Z538,(R Z5807 u117 117),Z538,Z538⟩,⟨(R (R Z1653 u80 80) u94 94),Z6887,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u126 Z3205 126),(R Z4859 u76 76)⟩,⟨⟨(R Z783 u15 15),Z6124,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u104 Z2072 104),(R (R Z7192 u28 28) u80 80),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3572,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩,⟨⟨Z1105,Z6368,Z1105,Z1105⟩,⟨Z2402,(R Z7627 u108 108),Z2402,Z2402⟩,Z3868,(R (R Z5341 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5346 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R Z6386 u108 108),Z1114,Z1114⟩,⟨Z2434,(R (R Z7751 u28 28) u99 99),Z2434,Z2434⟩,Z3883⟩,⟨⟨(R u7 Z309 7),Z5474,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1372,(R Z6692 u108 108),Z1372,Z1372⟩,(R u63 (R u55 Z2839 55) 63),Z4531⟩,⟨⟨Z545,(R Z5820 u109 109),Z545,Z545⟩,⟨Z1659,Z6892,Z1659,Z1659⟩,Z3317,(R (R Z4868 u76 76) u109 109)⟩,⟨⟨(R u65 Z840 65),Z6136,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z2080 104),(R Z7199 u80 80),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3613,(R (R Z5107 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5375 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z6456 u28 28),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,(R u57 Z2518 57),(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u71 Z333 71),(R Z5561 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6749 u68 68) u80 80),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u121 Z2951 121),(R Z4639 u109 109)⟩,⟨⟨Z618,(R (R Z5970 u68 68) u80 80),Z618,Z618⟩,⟨(R Z1791 u3 3),(R Z6937 u80 80),(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z3359,(R Z4929 u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6200,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7269 u98 98),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3710,(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,(R Z6508 u99 99),Z1203,Z1203⟩,(R u116 Z2648 116),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R u65 Z418 65),(R Z5647 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u57 Z3020 57),(R Z4770 u76 76)⟩,⟨⟨(R u30 Z658 30),(R Z6008 u68 68),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7053 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3427,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z969,(R Z6280 u108 108),Z969,Z969⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R (R Z7445 u28 28) u80 80) u98 98),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3763,Z5283⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z6572 u98 98),Z1235,Z1235⟩,(R u126 Z2809 126),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z491 u90 90),(R Z5784 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1600,(R (R Z6832 u68 68) u99 99),Z1600,Z1600⟩,Z3071,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩,⟨⟨(R u71 Z749 71),Z6080,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7092,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3506,(R Z5068 u84 84)⟩,⟨⟨(R Z1073 u117 117),(R (R Z6334 u80 80) u108 108),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7568 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3835,(R (R Z5327 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5350 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1123 u94 94),Z6408,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7820 u99 99),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z320 71),(R Z5485 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,(R (R Z6727 u68 68) u108 108),Z1384,Z1384⟩,Z2878,Z4570⟩,⟨⟨Z551,Z5838,Z551,Z551⟩,⟨(R u65 Z1703 65),(R Z6897 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3321,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨(R u65 Z851 65),Z6160,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2093 57),Z7216,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3642,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5379 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R Z6466 u99 99),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2556 u117 117),(R Z4150 u84 84)⟩,⟨⟨(R u7 Z337 7),Z5578,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1450 30),(R Z6753 u68 68),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u121 Z2956 121),Z4683⟩,⟨⟨(R Z625 u15 15),(R Z5980 u68 68),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1885,(R Z6943 u80 80),Z1885,Z1885⟩,Z3376,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z919,(R Z6220 u108 108),Z919,Z919⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z7294 u80 80),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3725,(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5398 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1210,(R Z6534 u28 28),Z1210,Z1210⟩,(R u116 (R u100 Z2695 100) 116),(R (R Z4278 u26 26) u90 90)⟩,⟨⟨(R u65 Z427 65),(R Z5721 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1557 63),(R (R (R Z6789 u68 68) u80 80) u108 108),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4775 u76 76)⟩,⟨⟨Z685,Z6030,Z685,Z685⟩,⟨Z1959,(R Z7064 u108 108),Z1959,Z1959⟩,Z3443,Z4961⟩,⟨⟨Z982,(R Z6300 u80 80),Z982,Z982⟩,⟨Z2246,(R (R Z7457 u80 80) u108 108),Z2246,Z2246⟩,Z3782,(R Z5307 u117 117)⟩⟩,⟨⟨⟨Z268,Z5425,Z268,Z268⟩,⟨(R u121 Z1274 121),(R Z6586 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2816 126),Z4330⟩,⟨⟨Z503,(R Z5793 u109 109),Z503,Z503⟩,⟨(R Z1604 u127 127),(R (R Z6852 u68 68) u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨Z771,Z6108,Z771,Z771⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z7103 u108 108),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3521,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨Z1077,Z6352,Z1077,Z1077⟩,⟨(R u126 Z2386 126),(R Z7588 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3858,(R (R (R Z5332 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5366 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1128 u94 94),Z6416,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2461,(R Z3990 u76 76)⟩,⟨⟨(R u71 Z325 71),(R Z5513 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1391,(R Z6734 u68 68),Z1391,Z1391⟩,(R u116 (R u104 Z2923 104) 116),Z4603⟩,⟨⟨Z559,Z5866,Z559,Z559⟩,⟨Z1729,Z6914,Z1729,Z1729⟩,Z3328,(R Z4886 u76 76)⟩,⟨⟨Z859,Z6178,Z859,Z859⟩,⟨(R u121 Z2117 121),Z7224,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3649,(R (R Z5167 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5384 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1169 71),Z6484,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2585 u54 54) u58 58),(R Z4171 u84 84)⟩,⟨⟨(R u71 Z363 71),(R Z5604 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1495 u94 94),(R (R Z6757 u68 68) u99 99),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u121 Z2960 121),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z649 u109 109),(R (R Z5990 u28 28) u68 68),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1897,(R Z7019 u99 99),Z1897,Z1897⟩,Z3385,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R Z940 u3 3),Z6244,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2198,(R Z7400 u80 80),Z2198,Z2198⟩,Z3735,(R (R Z5206 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z5403 u26 26) u90 90),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1223,(R (R Z6544 u28 28) u99 99),Z1223,Z1223⟩,(R u116 Z2703 116),(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨Z453,(R Z5747 u117 117),Z453,Z453⟩,⟨(R u63 Z1566 63),(R (R Z6802 u68 68) u108 108),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u57 Z3034 57),(R Z4781 u76 76)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z6044 u80 80),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1977,(R (R Z7078 u80 80) u108 108),Z1977,Z1977⟩,Z3470,Z5012⟩,⟨⟨Z1032,(R (R Z6310 u28 28) u80 80),Z1032,Z1032⟩,⟨Z2254,(R Z7491 u28 28),Z2254,Z2254⟩,Z3808,(R (R Z5318 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,Z5433,Z290,Z290⟩,⟨(R u121 Z1280 121),(R (R Z6614 u98 98) u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u63 (R u55 Z2827 55) 63),Z4359⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5799,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u30 Z1609 30),Z6884,(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R u126 Z3197 126),(R Z4835 u76 76)⟩,⟨⟨(R Z779 u15 15),Z6116,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z7184 u108 108),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3547,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩,⟨⟨Z1082,(R Z6362 u28 28),Z1082,Z1082⟩,⟨(R u126 Z2393 126),(R (R Z7593 u28 28) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3862,(R (R (R Z5336 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5370 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z6424 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u104 Z2482 104),(R Z4038 u76 76)⟩,⟨⟨(R u71 Z329 71),Z5518,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6739 u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u57 Z2947 57),(R Z4630 u109 109)⟩,⟨⟨Z599,(R Z5958 u68 68),Z599,Z599⟩,⟨(R (R Z1787 u3 3) u36 36),Z6926,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z3352,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R Z885 u26 26),Z6190,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2136,(R Z7251 u28 28),Z2136,Z2136⟩,Z3671,(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5388 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,Z6500,Z1193,Z1193⟩,(R Z2611 u98 98),(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z5629 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z6775 u68 68) u108 108),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨Z653,(R (R Z5998 u68 68) u98 98),Z653,Z653⟩,⟨(R (R Z1923 u109 109) u117 117),Z7040,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3413,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z964 u84 84),Z6260,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7412 u80 80),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3756,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1230 u84 84),(R (R Z6556 u28 28) u108 108),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u116 (R Z2714 u84 84) 116),(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5768,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1582,(R (R Z6814 u68 68) u108 108),Z1582,Z1582⟩,(R u121 Z3058 121),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z742 71),Z6060,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1995 7),Z7084,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3498,Z5040⟩,⟨⟨Z1049,(R (R Z6320 u80 80) u98 98),Z1049,Z1049⟩,⟨(R Z2264 u36 36),(R Z7518 u108 108),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3828,(R (R Z5322 u26 26) u90 90)⟩⟩,⟨⟨⟨Z295,Z5437,Z295,Z295⟩,⟨Z1359,(R Z6644 u99 99),Z1359,Z1359⟩,(R u55 Z2831 55),Z4411⟩,⟨⟨(R Z540 u76 76),Z5808,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6888,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u126 Z3207 126),(R Z4861 u76 76)⟩,⟨⟨Z811,Z6128,Z811,Z811⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z7193 u80 80),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3579,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨⟨Z1106,(R Z6370 u98 98),Z1106,Z1106⟩,⟨(R u63 Z2404 63),(R Z7715 u99 99),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3875,(R (R Z5342 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24938 ok24938)
