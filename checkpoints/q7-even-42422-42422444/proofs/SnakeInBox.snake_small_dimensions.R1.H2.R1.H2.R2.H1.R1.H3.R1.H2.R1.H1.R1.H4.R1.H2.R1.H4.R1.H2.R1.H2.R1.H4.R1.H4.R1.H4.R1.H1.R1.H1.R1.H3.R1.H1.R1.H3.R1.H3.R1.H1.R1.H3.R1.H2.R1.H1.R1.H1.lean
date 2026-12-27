import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33731 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960223506504) (lf 90117) (lf 90117)) (node (lf 1008911880251736216) (lf 1008905281033994292) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 56630151028807) (lf 136354072608858) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438291535) (lf 8191246158425383026700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9740205143287027277830) (lf 7379508360984463310872) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994520700901422022666) (lf 900825483422728250) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436465227) (lf 137998105182220) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 108862657576996) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 136349643259928) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 8486457142587358347328) (lf 1466419) (lf 1466419)) (node (lf 2040021) (lf 1130514568285077542) (lf 2040021) (lf 2040021)) (node (lf 3227941) (lf 108864805060676) (lf 3227941) (lf 3227941))) (node (node (lf 1253525) (lf 8043699245025388494892) (lf 1253525) (lf 1253525)) (node (lf 106115691372703) (lf 954875278302806092) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778798116) (lf 7231790284410349322248) (lf 6778798116) (lf 6778798116)) (lf 136349911965724))) (node (node (node (lf 1597573) (lf 119855223881739) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1026920777309962294) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1035953265735155812) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194349) (lf 104463537258516) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000833945388945089052676) (lf 1026904284635545624) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741830492172) (lf 109959619084346) (lf 24741830492172) (lf 24741830492172)) (node (lf 1071978770998051014) (lf 1130534358286712852) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1157561459784024256) (lf 8781442903887011250214) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1220629) (lf 1117004868243521564) (lf 1220629) (lf 1220629)) (node (lf 3557179412) (lf 8855473088855513284672) (lf 3557179412) (lf 3557179412)) (node (lf 52232909840411) (lf 1130512369932877872) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326257) (lf 882809985938522174) (lf 3326257) (lf 3326257))) (node (node (lf 8043492070650799079562) (lf 1117018063456993324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 1117024662674341964) (lf 4765294659) (lf 4765294659)) (node (lf 531485236082262054) (lf 111059801817096) (lf 531485236082262054) (lf 531485236082262054)) (lf 98963160465419))) (node (node (node (lf 1409392645) (lf 125352782102539) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 8412616117599299239990) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 131949851967594) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007251) (lf 93468555034646) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 7822338305145354944536) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 119853881704506) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 1130534358420930582) (lf 6107586627) (lf 6107586627)) (node (lf 3326217) (lf 999890383050244134) (lf 3326217) (lf 3326217))) (node (node (lf 99516071190661) (lf 85770363551772) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841239) (lf 8412670170690432434248) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701855) (lf 16846143582) (lf 69825498701855) (lf 69825498701855)) (lf 3162443)) (node (node (lf 2080595991) (lf 136351521914932) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1026937270387376212) (lf 15235375299) (lf 15235375299)) (node (lf 1974503) (lf 6272586616372495335436) (lf 1974503) (lf 1974503)) (lf 119852807700491))) (node (node (node (lf 1105927) (lf 16644030475) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 981884782781349942) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 1130512367248523272) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007221) (lf 7231871359099246788634) (lf 2007221) (lf 2007221))) (node (node (lf 1695879) (lf 1117012564556595224) (lf 1695879) (lf 1695879)) (node (lf 11216124835161333661712) (lf 131948912394298) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14295916693) (lf 16443015204) (lf 14295916693) (lf 14295916693)) (node (lf 3277077) (lf 108863462883376) (lf 3277077) (lf 3277077))) (node (node (lf 10256632912558071889926) (lf 981879282807029804) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34088820293658) (lf 8486529204579442917448) (lf 34088820293658) (lf 34088820293658)) (node (lf 17248821471) (lf 138001997496390) (lf 17248821471) (lf 17248821471)) (lf 3309935)) (node (node (lf 12953313437) (lf 8043735278220454035508) (lf 12953313437) (lf 12953313437)) (node (lf 125908377182403) (lf 8855446081551400173658) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320782378) (lf 96766418878476) (lf 60480320782378) (lf 60480320782378)) (lf 1080969471201902603)))) (node (node (node (node (lf 286727) (lf 136353133191244) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 8855473082258443518004) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 1117018066946654304) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131957436235982) (lf 84672327663636) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 106507) (lf 8412526029114077249560) (lf 106507) (lf 106507)) (node (lf 783720904639398026) (lf 1035933474257109050) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1130494775867523092) (lf 5302214727) (lf 5302214727)) (node (lf 69826975096895) (lf 7231979450987862016036) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1812111379) (lf 7527046286976412385308) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 8265123235300205346880) (lf 3557187603) (lf 3557187603)) (node (lf 1843353) (lf 1130500274902138922) (lf 1843353) (lf 1843353)) (node (lf 3227943) (lf 111063962566726) (lf 3227943) (lf 3227943))) (node (node (lf 32437673631771) (lf 8855392013067104190508) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935485086) (lf 8265123241897275113548) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789605) (lf 84671522357256) (lf 15369789605) (lf 15369789605)) (lf 900814488306286599))) (node (node (node (lf 1597575) (lf 123152416636939) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 136351656132662) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646791) (lf 1080989262411546724) (lf 1646791) (lf 1646791)) (node (lf 17248952497) (lf 9932767252) (lf 17248952497) (lf 17248952497))) (node (node (lf 95118293082253) (lf 8486367048604578218008) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 112157300195386) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 1130496975025029142) (lf 53331750395977) (lf 53331750395977)) (node (lf 3219847) (lf 111061815083046) (lf 3219847) (lf 3219847))) (node (node (lf 46731190542357) (lf 8855392004271011168284) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152566751396) (lf 105561572851776) (lf 134152566751396) (lf 134152566751396)) (node (lf 51683154018330) (lf 1130525564072607792) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309887) (lf 8781560010671462629438) (lf 3309887) (lf 3309887))) (node (node (lf 1286173) (lf 1035922480751755308) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 8486484175180238897236) (lf 5570617411) (lf 5570617411)) (node (lf 16040911015) (lf 7231979435594699227144) (lf 16040911015) (lf 16040911015)) (lf 100059450884103))) (node (node (node (lf 4630683653) (lf 136354877988966) (lf 4630683653) (lf 4630683653)) (node (lf 15369281669) (lf 900819989488533558) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 1130484879457419272) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 108861718052886) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 1117004867975086104) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1026943867054456890) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1130500273828397082) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 111062083518506) (lf 3260685) (lf 3260685))) (node (node (lf 117110136283269) (lf 7379508371979579588652) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322647) (lf 1117009269242888264) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913288357382577569822) (lf 1130512370872401982) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3342667)) (node (node (lf 6375596055) (lf 8855301945472603127860) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 1035944469642133588) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974501) (lf 8191048000041778364428) (lf 1974501) (lf 1974501)) (lf 7114014731))) (node (node (node (lf 581639) (lf 8486204919017992585240) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 1008906380545622070) (lf 11208532105) (lf 11208532105)) (node (lf 43985633099788) (lf 1130534357481406472) (lf 43985633099788) (lf 43985633099788)) (node (lf 2040055) (lf 93468823470106) (lf 2040055) (lf 2040055))) (node (node (lf 7600842271574581133446) (lf 8855446045267516456984) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 131949851967546) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728663) (lf 1130514568150859812) (lf 1728663) (lf 1728663)) (node (lf 3227927) (lf 7231979457584931782704) (lf 3227927) (lf 3227927))) (node (node (lf 12282224791) (lf 136350985044012) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 1026930674659786824) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 1130525565817438282) (lf 7181475939) (lf 7181475939)) (lf 83571943604235)) (node (node (lf 15101075615) (lf 1117009267900710964) (lf 15101075615) (lf 15101075615)) (node (lf 125908377247941) (lf 8855464095949909688410) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177901) (lf 107761535320076) (lf 16175177901) (lf 16175177901)) (lf 954873081225707592)))) (node (node (node (node (lf 286739) (lf 136353670062164) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 136351522308148) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 1117019166458298464) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080995317645164718) (lf 7453223277486374420500) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155211) (lf 810731504266543128) (lf 1155211) (lf 1155211)) (node (lf 95668988559498) (lf 918844280247222330) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 16845537300) (lf 7449731143) (lf 7449731143)) (node (lf 69826907979838) (lf 7453376408669798318116) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 10134659219) (lf 8855247889082935050268) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 981890280339488832) (lf 12282405043) (lf 12282405043)) (node (lf 15101239497) (lf 1130512369530224682) (lf 15101239497) (lf 15101239497)) (node (lf 3195179) (lf 13556645962) (lf 3195179) (lf 3195179))) (node (node (lf 50031738740763) (lf 8486484153190006341676) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362584112) (lf 1117015866581188684) (lf 4362584112) (lf 4362584112)) (node (lf 9003074083391570215076) (lf 91268592222216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 136350985674796))) (node (node (node (lf 1597587) (lf 123153758814219) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 7822284278442500816950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495625) (lf 1080989263351119972) (lf 13490495625) (lf 13490495625)) (node (lf 974899) (lf 7305793440084505690132) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 7822320290746845429784) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 1008922871206674490) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 1130507970141470742) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293443) (lf 7231979452087373643814) (lf 3293443) (lf 3293443))) (node (node (lf 83418980732527781374738436) (lf 1117012564825030684) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 8265060189303468556360) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868874) (lf 16443277380) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227973)) (node (node (lf 15944663597068) (lf 1117024660526858284) (lf 15944663597068) (lf 15944663597068)) (node (lf 13356277955) (lf 981901275455766612) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 7453367386077380771848) (lf 131407143297191) (lf 131407143297191)) (lf 981884783653765174))) (node (node (node (lf 11074084997) (lf 131948912394251) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 918834387998048310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981897982156300482) (lf 1130494775062216712) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2056371) (lf 7453340372176197894166) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 8486457120597125791768) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 136354475016250) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 1130511268944838682) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 7231979454286396899370) (lf 3211535) (lf 3211535))) (node (node (lf 7822230218758660702340) (lf 1116991675177533484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 8855419050058031251528) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008928926708908190) (lf 1130534361105285182) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293521)) (node (node (lf 1564831) (lf 8486403092794760036404) (lf 1564831) (lf 1564831)) (node (lf 55531042054213) (lf 1080980466318524500) (lf 55531042054213) (lf 55531042054213)) (node (lf 1974473) (lf 7453232280287582666764) (lf 1974473) (lf 1974473)) (lf 16643473415))) (node (node (node (lf 1630343) (lf 702645113209454616) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 1026920779055136822) (lf 11879620745) (lf 11879620745)) (node (lf 112713566560397) (lf 1130494775330652172) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023607) (lf 8191210137324945391642) (lf 2023607) (lf 2023607))) (node (node (lf 5435957261) (lf 1026904285038542872) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 900825485704495168) (lf 12953460909) (lf 12953460909)) (node (lf 2023623) (lf 1130496976098770982) (lf 2023623) (lf 2023623)) (node (lf 3162395) (lf 7453376415266868084784) (lf 3162395) (lf 3162395))) (node (node (lf 1677901844) (lf 7527172396562072010796) (lf 1677901844) (lf 1677901844)) (node (lf 69823350956063) (lf 1035937873914544200) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504023779) (lf 1130534363252768862) (lf 15504023779) (lf 15504023779)) (lf 900803497418096664)) (node (node (lf 12953297041) (lf 8855419039062914973748) (lf 12953297041) (lf 12953297041)) (node (lf 8412670172896167502018) (lf 8855473103149164445786) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080994217999302828) (lf 130851279847436) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1026930675263766600)))) (node (node (node (node (lf 1106053) (lf 119853881704455) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 918834384642457654) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 123153758896224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584202832) (lf 93468420816916) (lf 7584202832) (lf 7584202832))) (node (node (lf 1155085) (lf 8486322012608304431128) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1035937872303685690) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1103492969312894996) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 8191120071929467584550) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 136349911302172) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1026926275271098432) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867118911640) (lf 1130534359763107882) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3178801) (lf 15972810832) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897410068490) (lf 8412724198492798189612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248559295) (lf 1026932873683042380) (lf 17248559295) (lf 17248559295)) (node (lf 65428391780423) (lf 792708306576998408) (lf 65428391780423) (lf 65428391780423)) (lf 864790088797028363))) (node (node (node (lf 872488965) (lf 1080989262411497483) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 864791191127326774) (lf 15369281699) (lf 15369281699)) (node (lf 50032947060803) (lf 1117024664419172454) (lf 50032947060803) (lf 50032947060803)) (node (lf 64877763379250) (lf 8191048005539336503318) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7527046280383705464964) (lf 900803495471939608) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 136353669611578) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298487312) (lf 1130514567211335702) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211529) (lf 891803991053746214) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 8855473069064303984668) (lf 117108525670547) (lf 117108525670547)) (node (lf 65425170161703) (lf 8855355999663247949896) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956382669815962) (lf 16845979722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227975)) (node (node (lf 86322065875085) (lf 1116992775226048564) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 8855446078252865290324) (lf 13624729795) (lf 13624729795)) (node (lf 16711999717) (lf 81373255860236) (lf 16711999717) (lf 16711999717)) (lf 136351656796214))) (node (node (node (lf 13221601413) (lf 136355549077616) (lf 13221601413) (lf 13221601413)) (node (lf 1324114369164140550) (lf 1117009268034928694) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 981896882577490058) (lf 16845438984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 8781650060673777647638) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433739) (lf 954846692342661144) (lf 1433739) (lf 1433739)) (node (lf 62126769446929) (lf 126450951569466) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704925252) (lf 1130525562596212762) (lf 5704925252) (lf 5704925252)) (node (lf 3326223) (lf 882798990822244394) (lf 3326223) (lf 3326223))) (node (node (lf 30238247673875) (lf 1116992774689177644) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576115739) (lf 8486511190180933402696) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510329936) (lf 138001863278660) (lf 6510329936) (lf 6510329936)) (lf 3318163)) (node (node (lf 14966579355) (lf 900818889976905780) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 1080980467258097748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 7231889365801174908940) (lf 61030076604459) (lf 61030076604459)) (lf 8456192011))) (node (node (node (lf 9739988966106397196292) (lf 8486276976612030644248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 100064014712886) (lf 96768164659336) (lf 96768164659336)) (node (lf 129756131049612) (lf 16845471756) (lf 129756131049612) (lf 129756131049612)) (node (lf 2105595) (lf 93469494558756) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 1035911484293300248) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 7822338327135587500096) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966907031) (lf 1130507971215212582) (lf 14966907031) (lf 14966907031)) (node (lf 3293467) (lf 108864402407486) (lf 3293467) (lf 3293467))) (node (node (lf 10268893321) (lf 8855337969871575646252) (lf 10268893321) (lf 10268893321)) (node (lf 11732696719620923932702) (lf 1117024662405906504) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15504007331) (lf 7231754255613330292744) (lf 15504007331) (lf 15504007331)) (lf 136349643530264)) (node (node (lf 15101075609) (lf 8486511179185817124916) (lf 15101075609) (lf 15101075609)) (node (lf 8412670172895966150788) (lf 136354072445018) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574823) (lf 8781505939988143390732) (lf 69826572574823) (lf 69826572574823)) (lf 109960223342664))))) (node (node (node (node (node (lf 155653) (lf 1026932871938015243) (lf 155653) (lf 155653)) (node (lf 1008911880251736208) (lf 8855464075059188760628) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 56630151012419) (lf 8486529217773582450784) (lf 56630151012419) (lf 56630151012419)) (node (lf 13503521126143666995278) (lf 8191264172823892541452) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9731907717) (lf 7527082313574408159256) (lf 9731907717) (lf 9731907717)) (node (lf 10994736873683535806474) (lf 954868679756480570) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5436465223) (lf 1130525561656688652) (lf 5436465223) (lf 5436465223)) (node (lf 140754267570412) (lf 111061680865316) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1450129) (lf 1117024659184680984) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 8855392024062220468288) (lf 3691421747) (lf 3691421747)) (node (lf 1745049) (lf 137999850012710) (lf 1745049) (lf 1745049)) (node (lf 3309861) (lf 111063828348996) (lf 3309861) (lf 3309861))) (node (node (lf 10268876937) (lf 1117004869317263404) (lf 10268876937) (lf 10268876937)) (node (lf 864796144030826654) (lf 8855392030659290234956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 55531914428452) (lf 7305577260705321746440) (lf 55531914428452) (lf 55531914428452)) (lf 85770362912779))) (node (node (node (lf 1138823) (lf 119856096591962) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 1035927976698921014) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 8855473108646722584676) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248952559) (lf 107762072190996) (lf 17248952559) (lf 17248952559))) (node (node (lf 81000834017446539126980612) (lf 136349642866712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 954875276826345530) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 1130488178931875862) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162371) (lf 104464745218086) (lf 3162371) (lf 3162371))) (node (node (lf 15944596496403) (lf 8043735265026314502172) (lf 15944596496403) (lf 15944596496403)) (node (lf 29140413874196) (lf 1117019164310814784) (lf 29140413874196) (lf 29140413874196)) (node (lf 50033349713947) (lf 1130514568956166192) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211583) (lf 8781532989073698357310) (lf 3211583) (lf 3211583))) (node (node (lf 981871590655615114) (lf 1035922479409578028) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 1080976069211586636) (lf 5033730115) (lf 5033730115)) (node (lf 15504007367) (lf 9127460872) (lf 15504007367) (lf 15504007367)) (lf 1080962874132037643))) (node (node (node (lf 2483134469) (lf 126450951569415) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 900819988146356278) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 16644030570) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007219) (lf 96767089967126) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 8265060162915189489688) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 1080983764853276730) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1130493676758532122) (lf 6107586579) (lf 6107586579)) (node (lf 3178765) (lf 8781650069469870669862) (lf 3178765) (lf 3178765))) (node (node (lf 99516339626117) (lf 1117024659453116444) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 8486457146985404858440) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451407) (lf 16443621486) (lf 69825364451407) (lf 69825364451407)) (lf 3195211)) (node (node (lf 4228112411) (lf 7379562419573154644020) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 8855464092651374805076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 7010456379322219577356) (lf 2040039) (lf 2040039)) (lf 119856096297018))) (node (node (node (lf 73735) (lf 16644137086) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 8412724203990356328502) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 1130514566271811592) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 7453232287984164061210) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 981868290106933272) (lf 1433759) (lf 1433759)) (node (lf 1369155863667154960) (lf 16643866682) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 14295802005) (lf 16845668388) (lf 14295802005) (lf 14295802005)) (node (lf 3293461) (lf 111062486171696) (lf 3293461) (lf 3293461))) (node (node (lf 10256632915856606773254) (lf 1035922479140782124) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34088820228122) (lf 1026930673317609544) (lf 34088820228122) (lf 34088820228122)) (node (lf 2105569) (lf 1130525565549002822) (lf 2105569) (lf 2105569)) (lf 3252619)) (node (node (lf 15100797085) (lf 8265096207105371308084) (lf 15100797085) (lf 15100797085)) (node (lf 117111747322053) (lf 1117015867520712794) (lf 117111747322053) (lf 117111747322053)) (node (lf 58830449360938) (lf 792710505600253964) (lf 58830449360938) (lf 58830449360938)) (lf 136352327852096)))) (node (node (node (node (lf 548871) (lf 112158642372619) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 1117019163505508404) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 1026943868799320160) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131957436235950) (lf 7453178241490100633620) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 221195) (lf 8486313005409049673752) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 105560230330426) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1130496974890811412) (lf 6375989323) (lf 6375989323)) (node (lf 69826438225983) (lf 7453340379872779288612) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 1116987276057215004) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 8486484164185122619456) (lf 3959873587) (lf 3959873587)) (node (lf 2040009) (lf 16845717546) (lf 2040009) (lf 2040009)) (node (lf 3260711) (lf 13288210502) (lf 3260711) (lf 3260711))) (node (node (lf 50029725442067) (lf 1117009267363840044) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144030826654) (lf 8855419052257054507084) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 7453178234893030866952) (lf 125909316706469) (lf 125909316706469)) (lf 1035922481624170540))) (node (node (node (lf 1204363) (lf 1080987063388209163) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 100064014319670) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512009) (lf 136354743533668) (lf 13490512009) (lf 13490512009)) (node (lf 1153054011731837104) (lf 122055723565076) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 112710479126669) (lf 8855301930079440338968) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 1080976068271767610) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 1130500273559961622) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227907) (lf 11140726822) (lf 3227907) (lf 3227907))) (node (node (lf 46732801155093) (lf 1117009266290098204) (lf 46732801155093) (lf 46732801155093)) (node (lf 134152566751380) (lf 1117024661869035584) (lf 134152566751380) (lf 134152566751380)) (node (lf 50033282596890) (lf 1130534360165761072) (lf 50033282596890) (lf 50033282596890)) (node (lf 3350935) (lf 1071961172301447230) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 1080958476085968940) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 981901274113589332) (lf 5570650179) (lf 5570650179)) (node (lf 16577781959) (lf 7305766411889671651336) (lf 16577781959) (lf 16577781959)) (lf 100064886734902))) (node (node (node (lf 4630814725) (lf 136354877718539) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 7822338321638029361206) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 1130485978969063432) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 111060741341206) (lf 2023603) (lf 2023603))) (node (node (lf 9961593097067841011718) (lf 918817895323631640) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12819226791) (lf 1035951066443415610) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 16442933274) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 11409162282) (lf 3293453) (lf 3293453))) (node (node (lf 6641530511650192507012) (lf 8264952087519248678956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 954873080621727816) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321435) (lf 1130514569895690302) (lf 15101321435) (lf 15101321435)) (lf 3178833)) (node (node (lf 6375858207) (lf 1116998272784269364) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 8855473099850629562452) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040037) (lf 8781343810401557757964) (lf 2040037) (lf 2040037)) (lf 9329000506))) (node (node (node (lf 1122439) (lf 702645111867277336) (lf 1122439) (lf 1122439)) (node (lf 1368229) (lf 1026920777712959542) (lf 1368229) (lf 1368229)) (node (lf 42336164282380) (lf 1130485979237498892) (lf 42336164282380) (lf 42336164282380)) (node (lf 16712130743) (lf 108861986488346) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 1117015863091527704) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 16644030522) (lf 132503030849709) (lf 132503030849709)) (node (lf 1827015) (lf 137999715794980) (lf 1827015) (lf 1827015)) (node (lf 3277079) (lf 855780691592855600) (lf 3277079) (lf 3277079))) (node (node (lf 6715326495144419672198) (lf 7379562415175108132908) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 1035937872572366920) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 1130534361910591562) (lf 6778806339) (lf 6778806339)) (lf 100064618266635)) (node (node (lf 10537345169) (lf 954862085505450036) (lf 10537345169) (lf 10537345169)) (node (lf 117111747289221) (lf 1117018066544001114) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676941) (lf 108861046964236) (lf 15906676941) (lf 15906676941)) (lf 954873081494143048)))) (node (node (node (node (lf 548883) (lf 116556688949259) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 1117024661063729204) (lf 3422904355) (lf 3422904355)) (node (lf 13893165251) (lf 1035951068054077536) (lf 13893165251) (lf 13893165251)) (node (lf 131407076245678) (lf 91269397528596) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269899) (lf 819738698957897752) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 981894675969933370) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1130507970007253012) (lf 7449862223) (lf 7449862223)) (node (lf 69826371108926) (lf 6494019617145101828134) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 10403094675) (lf 1116991674103791644) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 8412724209487914467392) (lf 12148170915) (lf 12148170915)) (node (lf 16711950549) (lf 1130514568553513002) (lf 16711950549) (lf 16711950549)) (node (lf 3244331) (lf 122059347443786) (lf 3244331) (lf 3244331))) (node (node (lf 85231410240267290920763402) (lf 981879283881033772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532542) (lf 1008918475173527628) (lf 532542) (lf 532542)) (node (lf 1892455) (lf 93467615510536) (lf 1892455) (lf 1892455)) (lf 136350985707564))) (node (node (node (lf 1597603) (lf 1035953265466703883) (lf 1597603) (lf 1597603)) (node (lf 10773348927598900822020) (lf 8043645207327418089526) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495625) (lf 136354743697508) (lf 13490495625) (lf 13490495625)) (node (lf 811091) (lf 7453376399873705295892) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 8265042148516679974936) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 1026937269984591930) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192721) (lf 1103489670912180246) (lf 62128917192721) (lf 62128917192721)) (node (lf 3318163) (lf 7453367402570055188518) (lf 3318163) (lf 3318163))) (node (node (lf 83418980840614172431630340) (lf 1117015863359963164) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307680295) (lf 8412634141893413404744) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126021967331868826) (lf 16443293766) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3342661)) (node (node (lf 1946320908) (lf 1080958477025542188) (lf 1946320908) (lf 1946320908)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 882780299124572168) (lf 135805189808295) (lf 135805189808295)) (lf 1008906381149601846))) (node (node (node (lf 13221568645) (lf 16643866635) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137507) (lf 8043735279319965663286) (lf 56628540137507) (lf 56628540137507)) (node (lf 8043708269824413548682) (lf 1130496974085505032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 8191210135125922136086) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 954846691000483864) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1080989262411497530) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1130512368456482842) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 855777393057972266) (lf 3244303) (lf 3244303))) (node (node (lf 7822230220957683957892) (lf 810742499382820908) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986125593821334) (lf 1117012567777820744) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 1103490773510832196) (lf 1843297) (lf 1843297)) (lf 3342673)) (node (node (lf 1826975) (lf 900818888634728500) (lf 1826975) (lf 1826975)) (node (lf 55531042086981) (lf 136353669791828) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040009) (lf 8781397853597086302220) (lf 2040009) (lf 2040009)) (lf 16643473419))) (node (node (node (lf 1122313) (lf 7527046284777389129752) (lf 1122313) (lf 1122313)) (node (lf 1450149) (lf 1117019163639726134) (lf 1450149) (lf 1450149)) (node (lf 130305886822541) (lf 1130496974353940492) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040055) (lf 7453376403172240179226) (lf 2040055) (lf 2040055))) (node (node (lf 3288473609) (lf 8855464059666025971736) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 8855337980866691924032) (lf 11879686289) (lf 11879686289)) (node (lf 1630359) (lf 1130500274633703462) (lf 1630359) (lf 1630359)) (node (lf 3195163) (lf 891809488611885104) (lf 3195163) (lf 3195163))) (node (node (lf 1677885448) (lf 7822320301741961707564) (lf 1677885448) (lf 1677885448)) (node (lf 69823216705591) (lf 1080973869248757832) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 6051162634893771505672) (lf 15369789635) (lf 15369789635)) (lf 1008889888475185176)) (node (node (lf 15100780689) (lf 1117012566435643444) (lf 15100780689) (lf 15100780689)) (node (lf 7822338331541218279556) (lf 1117019166055645274) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 7231979437793722482700) (lf 1957999) (lf 1957999)) (lf 1026930675532202056)))) (node (node (node (node (lf 1138821) (lf 136354072313867) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 954863182198292534) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 1117024664016519264) (lf 1646665) (lf 1646665)) (node (lf 7584202800) (lf 7453250299084138692628) (lf 7584202800) (lf 7584202800))) (node (node (lf 24740152582149) (lf 8855256894083166552088) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055082509) (lf 109958276907066) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 1130514567077117972) (lf 14966972615) (lf 14966972615)) (node (lf 17248952545) (lf 96768163708966) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013723795) (lf 8043645193033766928412) (lf 12013723795) (lf 12013723795)) (node (lf 819754100241744018) (lf 8855464081656258527296) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1794139) (lf 16443113520) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 130856782774366) (lf 3211569) (lf 3211569))) (node (node (lf 120407194837147) (lf 8855446056262632734764) (lf 120407194837147) (lf 120407194837147)) (node (lf 17248559281) (lf 1035940071595622476) (lf 17248559281) (lf 17248559281)) (node (lf 65428391780391) (lf 104462731952136) (lf 65428391780391) (lf 65428391780391)) (lf 918833289358835764))) (node (node (node (lf 1409359877) (lf 136354743771236) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 8855301946572114755638) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1080990362862747750) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 90170020102166) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980976582794) (lf 8855337958876459368472) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 116556688949306) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298454544) (lf 134700241387542) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227913) (lf 8191246172719034187814) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283283) (lf 1117019161894895644) (lf 117110136283283) (lf 117110136283283)) (node (lf 65425170161687) (lf 1117004871196311624) (lf 65425170161687) (lf 65425170161687)) (node (lf 1826911) (lf 2007120) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 10537312397) (lf 900818886352912436) (lf 10537312397) (lf 10537312397)) (node (lf 14161600707) (lf 1117015867118059604) (lf 14161600707) (lf 14161600707)) (node (lf 1892581) (lf 7453151215494289850380) (lf 1892581) (lf 1892581)) (lf 100064014286859))) (node (node (node (lf 11074183301) (lf 136355548889099) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 954863185017077814) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982089117834) (lf 1130507969201946632) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 90170288537626) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 8412697165899917639704) (lf 1695883) (lf 1695883)) (node (lf 1369129474381414416) (lf 1080990361923141690) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5704925204) (lf 1130534358689366042) (lf 5704925204) (lf 5704925204)) (node (lf 3178773) (lf 891806190077001770) (lf 3178773) (lf 3178773))) (node (node (lf 30238650343447) (lf 819749698637578284) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576050203) (lf 1008916274808094792) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510329936) (lf 1130525565414785092) (lf 6510329936) (lf 6510329936)) (lf 3342687)) (node (node (lf 12819095703) (lf 8265060178308352278580) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 136353669955668) (lf 112713432342723) (lf 112713432342723)) (node (lf 58830516477995) (lf 7453250294686092181516) (lf 58830516477995) (lf 58830516477995)) (lf 900825487650652224))) (node (node (node (lf 79791760533807327459983364) (lf 8855211858086892765208) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 1117024661197946934) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 1130507969470382092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 96768029491236) (lf 2056429) (lf 2056429))) (node (node (lf 1187981) (lf 8855473066865280729112) (lf 1187981) (lf 1187981)) (node (lf 12953460881) (lf 8855355995265201438784) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568218308758) (lf 1130511269750145062) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326235) (lf 111063425695806) (lf 3326235) (lf 3326235))) (node (node (lf 1253527) (lf 1117002670293975084) (lf 1253527) (lf 1253527)) (node (lf 11732696719620923899934) (lf 1080973870188331080) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1035953273856082082) (lf 7453115184498247565320) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 819740903416971292)) (node (node (lf 15101075601) (lf 1008905279691817012) (lf 15101075601) (lf 15101075601)) (node (lf 8412670172896167501956) (lf 119855224012890) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438324327) (lf 7453367388276404027404) (lf 69826438324327) (lf 69826438324327)) (lf 109958276907019))))) (node (node (node (node (node (lf 286725) (lf 112157300195339) (lf 286725) (lf 286725)) (node (lf 1008911880251703440) (lf 1117018063993864244) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12027628456416746422278) (lf 1026943867457142880) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13503584177088541573198) (lf 8781559983183671934988) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7379382255801213173892) (lf 7822230218754297856024) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736881380184383498) (lf 981890277923356730) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6376005711) (lf 1130534357749841932) (lf 6376005711) (lf 6376005711)) (node (lf 69826975227999) (lf 11006509092) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1204243) (lf 1080947481909264408) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1117009268706017344) (lf 3959857203) (lf 3959857203)) (node (lf 1843401) (lf 1130525563401519142) (lf 1843401) (lf 1843401)) (node (lf 3162407) (lf 13153992772) (lf 3162407) (lf 3162407))) (node (node (lf 1253513) (lf 8265096202707324796972) (lf 1253513) (lf 1253513)) (node (lf 105565935550638) (lf 1117009269511323724) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778552356) (lf 7453151213295266594824) (lf 6778552356) (lf 6778552356)) (lf 94561892663307))) (node (node (node (lf 1204359) (lf 1026943869403299936) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 100062672142390) (lf 15235113123) (lf 15235113123)) (node (lf 13490512069) (lf 1117019166726733924) (lf 13490512069) (lf 13490512069)) (node (lf 16175194289) (lf 108861583835156) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000834017453136398098442) (lf 7379562404179991855128) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 981896874993221690) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 1130493676490096662) (lf 62127843434569) (lf 62127843434569)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 8486457122796149047324) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557064724) (lf 1035933475868033088) (lf 3557064724) (lf 3557064724)) (node (lf 51683154083914) (lf 134701986218032) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244351) (lf 891817185193279550) (lf 3244351) (lf 3244351))) (node (node (lf 981870491076804746) (lf 8855473077860397006892) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5570601027) (lf 136353133084748) (lf 5570601027) (lf 5570601027)) (node (lf 15504007335) (lf 122054918258696) (lf 15504007335) (lf 15504007335)) (lf 136351522545716))) (node (node (node (lf 4630618117) (lf 126450951569419) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 8855337975369133785142) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385855918090) (lf 136355549003888) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 104463671476246) (lf 2056439) (lf 2056439))) (node (node (lf 647179) (lf 8412634115505134338072) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 136354072313914) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 1130494776270176282) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 96768432144426) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670533) (lf 1080949680932519964) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 954873079279550536) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393756454942) (lf 16846274670) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244363)) (node (node (lf 6375596059) (lf 8043645206227906461748) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 1117018066141347924) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 7305604284502109274124) (lf 1892553) (lf 1892553)) (lf 123154631229498))) (node (node (node (lf 188423) (lf 8043483061248158040088) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 1008906379203444790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 137997836746760) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 747682205907861530) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 8486511163792654336024) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333661712) (lf 8456585274) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1098995421161226388) (lf 1130507971080994852) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162391) (lf 11811815472) (lf 3162391) (lf 3162391))) (node (node (lf 12282175639) (lf 94565114003500) (lf 12282175639) (lf 12282175639)) (node (lf 32438948806682) (lf 8855464086054305038408) (lf 32438948806682) (lf 32438948806682)) (node (lf 1859683) (lf 1130534361642156102) (lf 1859683) (lf 1859683)) (lf 3187075)) (node (node (lf 12953313433) (lf 8486457135990288580660) (lf 12953313433) (lf 12953313433)) (node (lf 125907840344261) (lf 8486529214475047567450) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177957) (lf 8781442889593360089100) (lf 16175177957) (lf 16175177957)) (lf 105561572507659)))) (node (node (node (node (lf 155659) (lf 1008922873824018516) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 1035926878798266420) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 1035951066711900256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080995317645164718) (lf 6272631656766815633428) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 352267) (lf 8855247886883911794712) (lf 352267) (lf 352267)) (node (lf 95669055742090) (lf 1080969471201902650) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 1130500273425743892) (lf 7449731147) (lf 7449731147)) (node (lf 69826908110942) (lf 8781505953182282924068) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 3422773267) (lf 8043591149838238384156) (lf 3422773267) (lf 3422773267)) (node (lf 3959840803) (lf 8855419045659984740416) (lf 3959840803) (lf 3959840803)) (node (lf 1646745) (lf 1130507971483648042) (lf 1646745) (lf 1646745)) (node (lf 3309863) (lf 122059079008326) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 954857687458938924) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015575691422) (lf 1117012568046256204) (lf 105015575691422) (lf 105015575691422)) (node (lf 15906676933) (lf 6272631650169745866760) (lf 15906676933) (lf 15906676933)) (lf 94565113888779))) (node (node (node (lf 1597579) (lf 136354475335776) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 7379562420672666271798) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490512009) (lf 125352782151780) (lf 13490512009) (lf 13490512009)) (node (lf 974947) (lf 130851816718356) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 1116998270905221144) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 136353132675130) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 16442900502) (lf 62128917192781) (lf 62128917192781)) (node (lf 3252619) (lf 122056931524646) (lf 3252619) (lf 3252619))) (node (node (lf 46732801187861) (lf 954848891365916700) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 1080969472141819968) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245001371) (lf 16443228222) (lf 122610245001371) (lf 122610245001371)) (lf 3178821)) (node (node (lf 1946370068) (lf 136350985437228) (lf 1946370068) (lf 1946370068)) (node (lf 6644392003) (lf 8855419056655101018196) (lf 6644392003) (lf 6644392003)) (node (lf 15503777959) (lf 855758701360300040) (lf 15503777959) (lf 15503777959)) (lf 900819990092513334))) (node (node (node (lf 9463472261) (lf 126452293746699) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 8043699250522946633782) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 1130488177992351752) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 10066984982) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 8043735262827291246616) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 123152416636986) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 16845586458) (lf 1794259) (lf 1794259)) (node (lf 3326221) (lf 122057199960106) (lf 3326221) (lf 3326221))) (node (node (lf 7822122132367603810436) (lf 8486313016404165951532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855784546461073558) (lf 8412697192288196706376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967070927) (lf 138001460625470) (lf 14967070927) (lf 14967070927)) (lf 3211601)) (node (node (lf 1302683) (lf 7527172400960118521908) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 1117019165652992084) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876169) (lf 90169349013516) (lf 1876169) (lf 1876169)) (lf 131948912001035))) (node (node (node (lf 1237127) (lf 8855139800492854706200) (lf 1237127) (lf 1237127)) (node (lf 1450151) (lf 8855464076158700388406) (lf 1450151) (lf 1450151)) (node (lf 43985633050636) (lf 1130488178260787212) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023655) (lf 111061009776666) (lf 2023655) (lf 2023655))) (node (node (lf 1140957193) (lf 1008889887871205400) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 7822320312737077985344) (lf 12953460911) (lf 12953460911)) (node (lf 2023647) (lf 1130525563267301412) (lf 2023647) (lf 2023647)) (node (lf 3293463) (lf 7305793455477668479024) (lf 3293463) (lf 3293463))) (node (node (lf 1253401) (lf 8855301941074556616748) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 8855473093253559795784) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 138003608223824) (lf 7181492323) (lf 7181492323)) (lf 109960223064075)) (node (node (lf 12953297049) (lf 8412697181293080428596) (lf 12953297049) (lf 12953297049)) (node (lf 125907840311429) (lf 1026940570264436826) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 111060070252556) (lf 15906676909) (lf 15906676909)) (lf 981894678989979720)))) (node (node (node (node (lf 548899) (lf 1008926169741606923) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 136351522471988) (lf 6644129827) (lf 6644129827)) (node (lf 15503777987) (lf 1080987063388291168) (lf 15503777987) (lf 15503777987)) (node (lf 1974385) (lf 7453232284685629177876) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 7822239225953552613400) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1008916274136809530) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1103489670777962516) (lf 13893198023) (lf 13893198023)) (node (lf 17249018097) (lf 93469628776486) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013707411) (lf 810733703289798684) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 8486511185782886891584) (lf 12148170899) (lf 12148170899)) (node (lf 15101239449) (lf 138000118448170) (lf 15101239449) (lf 15101239449)) (node (lf 3260715) (lf 130855440597066) (lf 3260715) (lf 3260715))) (node (node (lf 85232590831888008332066826) (lf 8855419034664868462636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532528) (lf 8486529206778466173004) (lf 532528) (lf 532528)) (node (lf 61029808365639) (lf 765686708812726280) (lf 61029808365639) (lf 61029808365639)) (lf 94566456066059))) (node (node (node (lf 7158066364012550996100) (lf 125351439925259) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 8412580088802280210486) (lf 11611185315) (lf 11611185315)) (node (lf 1646729) (lf 1080990361923174502) (lf 1646729) (lf 1646729)) (node (lf 811059) (lf 8781650059574266019860) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 8412616101106624823320) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 1035944469373550650) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553310987325458780586000) (lf 1130511268676403222) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3350935) (lf 882796791798988838) (lf 3350935) (lf 3350935))) (node (node (lf 99516071190675) (lf 1117018062383251484) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680279) (lf 8486421118188385828936) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126021967331803290) (lf 16845946950) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162439)) (node (node (lf 10537361557) (lf 136350985601068) (lf 10537361557) (lf 10537361557)) (node (lf 14161584323) (lf 8486511196778003169364) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 909801896888844296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1080963975187660854))) (node (node (node (lf 10000375941) (lf 16644137066) (lf 10000375941) (lf 10000375941)) (node (lf 1324087979878400006) (lf 8265096208204882935862) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 927853687049044106) (lf 1130500272620437512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 909809593470238742) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 8855392002071987912728) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 136354743484474) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 1130514567479771162) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 8781505956480817807402) (lf 3260687) (lf 3260687))) (node (node (lf 7822230220957885309060) (lf 7379517379178834346028) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220062870) (lf 981894678385999944) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510329936) (lf 1130512371275055172) (lf 6510329936) (lf 6510329936)) (lf 3211615)) (node (node (lf 10671579287) (lf 8855337974269622157364) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 116556689129556) (lf 55531042021381) (lf 55531042021381)) (node (lf 1117024664420122824) (lf 93467883945996) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 16644137018))) (node (node (node (lf 40133852209157) (lf 8264916047727113371672) (lf 40133852209157) (lf 40133852209157)) (node (lf 1351817) (lf 1035927978309894198) (lf 1351817) (lf 1351817)) (node (lf 129756131049668) (lf 1130500272888872972) (lf 129756131049668) (lf 129756131049668)) (node (lf 2105593) (lf 91270471270436) (lf 2105593) (lf 2105593))) (node (node (lf 5435957257) (lf 1117018062114816024) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 1117002671636152384) (lf 16174686381) (lf 16174686381)) (node (lf 2023575) (lf 16443031590) (lf 2023575) (lf 2023575)) (node (lf 3244315) (lf 909823887121399856) (lf 3244315) (lf 3244315))) (node (node (lf 10268893333) (lf 8412616112101741101100) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705567) (lf 136352864485448) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 6272523563778688778248) (lf 15369789603) (lf 15369789603)) (lf 1080947482513244184)) (node (node (lf 15101075613) (lf 981883683269722164) (lf 15101075613) (lf 15101075613)) (node (lf 8412634141899923931268) (lf 1035947769519194202) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929895) (lf 7453340366678639755276) (lf 62129856929895) (lf 62129856929895)) (lf 1035937874518523976)))) (node (node (node (node (lf 1204357) (lf 136354072715354) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 981884780365168694) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 1080987064327864416) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129789599792) (lf 96766955749396) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 42334217805837) (lf 900803493190123544) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299309604) (lf 1080973869248479290) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040714439) (lf 137998642053140) (lf 16040714439) (lf 16040714439)) (node (lf 17248952513) (lf 7231916401692590342182) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013756563) (lf 1116998271173656604) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 1117018064799170624) (lf 1482805) (lf 1482805)) (node (lf 52232909905995) (lf 16845766704) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244337) (lf 7305793463174249873470) (lf 3244337) (lf 3244337))) (node (node (lf 120407060603027) (lf 1117015864433705004) (lf 120407060603027) (lf 120407060603027)) (node (lf 140750441922736) (lf 1117019165116121164) (lf 140750441922736) (lf 140750441922736)) (node (lf 61029808136231) (lf 107761266884616) (lf 61029808136231) (lf 61029808136231)) (lf 981883680853491723))) (node (node (node (lf 2483101701) (lf 136354743484427) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 1116998272918487094) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979639883) (lf 136354877915238) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 7453223278585886048278) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980775231620) (lf 1117002668951797784) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 1026940568519524410) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 137998776270870) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 909818389563260966) (lf 3260681) (lf 3260681))) (node (node (lf 99516339658901) (lf 1035913684658733084) (lf 99516339658901) (lf 99516339658901)) (node (lf 531458844581576726) (lf 918844283602698312) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332690034767) (lf 2056272) (lf 53332690034767) (lf 53332690034767)) (lf 3293511)) (node (node (lf 86321998758028) (lf 981883680853540916) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1008922873220038740) (lf 15235342531) (lf 15235342531)) (node (lf 16712081639) (lf 82472767504396) (lf 16712081639) (lf 16712081639)) (lf 105557411708939))) (node (node (node (lf 13221666949) (lf 136355549110384) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 981884781439172662) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 1103489669972656136) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 6272640667264605274138) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 8486484142194890063896) (lf 1302663) (lf 1302663)) (node (lf 1369155863667154988) (lf 136354877718586) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 46734747664404) (lf 1130496975964553252) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195157) (lf 1071950177185169450) (lf 3195157) (lf 3195157))) (node (node (lf 84022336846697872777953286) (lf 900814488306401324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 1117015866312753224) (lf 32439015923739) (lf 32439015923739)) (node (lf 794704) (lf 1130534361507938372) (lf 794704) (lf 794704)) (lf 3244399)) (node (node (lf 14966841503) (lf 8855355988668131672116) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 8412724223781565628506) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320979018) (lf 8191120057635816423436) (lf 60480320979018) (lf 60480320979018)) (lf 981890277923356683))) (node (node (node (lf 9740205138888510980100) (lf 1116987275788779544) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58826892337187) (lf 1080963974583681078) (lf 58826892337187) (lf 58826892337187)) (node (lf 129756131000460) (lf 1130512367516958732) (lf 129756131000460) (lf 129756131000460)) (node (lf 2105589) (lf 104464611000356) (lf 2105589) (lf 2105589))) (node (node (lf 11879456909) (lf 1117019161626460184) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 1117004870659440704) (lf 16174817457) (lf 16174817457)) (node (lf 1843413) (lf 1130512369261789222) (lf 1843413) (lf 1843413)) (node (lf 3178789) (lf 12751339582) (lf 3178789) (lf 3178789))) (node (node (lf 10268893321) (lf 900814491930394668) (lf 10268893321) (lf 10268893321)) (node (lf 11732696719070832541726) (lf 136352864649288) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1876069) (lf 630578719991365640) (lf 1876069) (lf 1876069)) (lf 85765799510027)) (node (node (lf 864778000343957648) (lf 8855446060660679245876) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1630279) (lf 1117024663613866074) (lf 1630279) (lf 1630279)) (node (lf 61030076833871) (lf 8781532961585907662860) (lf 61030076833871) (lf 61030076833871)) (lf 1080973870792310856))))) (node (node (node (node (node (lf 548869) (lf 1080976068271767563) (lf 548869) (lf 548869)) (node (lf 1008911880117485712) (lf 1026919679543509044) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 98531217785703672605851654) (lf 8855464099248444571744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584177088541540430) (lf 7453160227091591118868) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1138699) (lf 8043591147639215128600) (lf 1138699) (lf 1138699)) (node (lf 10994736881380117200906) (lf 1026926274868150330) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7449747535) (lf 1130485979774369812) (lf 7449747535) (lf 7449747535)) (node (lf 69826975227967) (lf 130852890460196) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1543675923) (lf 136349643423768) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 954868682575216704) (lf 3557187619) (lf 3557187619)) (node (lf 2040033) (lf 1130534359494672422) (lf 2040033) (lf 2040033)) (node (lf 3211559) (lf 130855037943876) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 8412670155297269645356) (lf 1269787) (lf 1269787)) (node (lf 105565935550622) (lf 954875279644983372) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789637) (lf 82472499068936) (lf 15369789637) (lf 15369789637)) (lf 94567328596012))) (node (node (node (lf 1335431) (lf 1035951066443415563) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1080963973643714614) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1035953267077333092) (lf 13490512069) (lf 13490512069)) (node (lf 16175177905) (lf 111060607123476) (lf 16175177905) (lf 16175177905))) (node (node (lf 81000834017453136196747268) (lf 8265006119719660945432) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577771) (lf 1035940071326974010) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 1130494776001740822) (lf 62128917192783) (lf 62128917192783)) (node (lf 3195139) (lf 108862791794726) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 954848890023739420) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 136352327614528) (lf 99517816152213) (lf 99517816152213)) (node (lf 51683154083866) (lf 138000521101360) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277119) (lf 8781541996272953114686) (lf 3277119) (lf 3277119))) (node (node (lf 981871590588432522) (lf 1117019162968637484) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 8412697198885266473044) (lf 5033746499) (lf 5033746499)) (node (lf 16040911047) (lf 130851011411976) (lf 16040911047) (lf 16040911047)) (lf 136351521865739))) (node (node (node (lf 2483200005) (lf 1080990361923141643) (lf 2483200005) (lf 2483200005)) (node (lf 15369412773) (lf 1117002670965063734) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 1130480481410842632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 107762206408726) (lf 2023651) (lf 2023651))) (node (node (lf 253959) (lf 8855355973274968883224) (lf 253959) (lf 253959)) (node (lf 12819226795) (lf 119855223881786) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1130496975293464602) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 108863060230186) (lf 3244301) (lf 3244301))) (node (node (lf 117110136348821) (lf 136349911859228) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 8855392028460266979400) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424664121374) (lf 1130511271360757822) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293515)) (node (node (lf 4228112407) (lf 8265006135112823734324) (lf 4228112407) (lf 4228112407)) (node (lf 46734412128323) (lf 1026937271729553492) (lf 46734412128323) (lf 46734412128323)) (node (lf 16712081637) (lf 7453178237092054122508) (lf 16712081637) (lf 16712081637)) (lf 9060565050))) (node (node (node (lf 319495) (lf 8264843990133075312664) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 1117015865104793654) (lf 11879637157) (lf 11879637157)) (node (lf 43985633099844) (lf 1130525561388253192) (lf 43985633099844) (lf 43985633099844)) (node (lf 7986798647) (lf 8781397861293667696666) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 1008889886529028120) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 136355548889146) (lf 11879702701) (lf 11879702701)) (node (lf 1728711) (lf 1130512369127571492) (lf 1728711) (lf 1728711)) (node (lf 3211543) (lf 130853695766576) (lf 3211543) (lf 3211543))) (node (node (lf 12282159251) (lf 1080958476085575724) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1117018065336041544) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 138002265931850) (lf 6913040483) (lf 6913040483)) (lf 3219847)) (node (node (lf 15100797081) (lf 8855392017465150701620) (lf 15100797081) (lf 15100797081)) (node (lf 125908377215173) (lf 1026940568922259546) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177933) (lf 104463000387596) (lf 16175177933) (lf 16175177933)) (lf 918844284475113544)))) (node (node (node (node (lf 286731) (lf 1080980467862077524) (lf 286731) (lf 286731)) (node (lf 3422855203) (lf 1080962874132480052) (lf 3422855203) (lf 3422855203)) (node (lf 13490512067) (lf 8855473106447699329120) (lf 13490512067) (lf 13490512067)) (node (lf 131957436039342) (lf 6493992585651732906004) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 614411) (lf 1116991673835356184) (lf 614411) (lf 614411)) (node (lf 94569476931722) (lf 136352327270458) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 16442884116) (lf 6375989319) (lf 6375989319)) (node (lf 69826908110910) (lf 7453367401470543560740) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 5570256915) (lf 8486313007608072929308) (lf 5570256915) (lf 5570256915)) (node (lf 3959840787) (lf 1117012567240949824) (lf 3959840787) (lf 3959840787)) (node (lf 2039961) (lf 1130511270018580522) (lf 2039961) (lf 2039961)) (node (lf 3162411) (lf 130855172161606) (lf 3162411) (lf 3162411))) (node (node (lf 32437673615379) (lf 8265123224305089069100) (lf 32437673615379) (lf 32437673615379)) (node (lf 1581121) (lf 981896877409255500) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 90169080578056) (lf 15369543845) (lf 15369543845)) (lf 94567328989228))) (node (node (node (lf 1335443) (lf 136354475016203) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 7527136373262611120182) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646789) (lf 1117024664284954724) (lf 1646789) (lf 1646789)) (node (lf 974931) (lf 7453340371076686266388) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 7527172385566955733016) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 112158642372666) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 16845553686) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260675) (lf 130853024677926) (lf 3260675) (lf 3260675))) (node (node (lf 83417800140907063963435012) (lf 8265123215508996046876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152566636692) (lf 136352327778368) (lf 134152566636692) (lf 134152566636692)) (node (lf 120410684874907) (lf 16845881406) (lf 120410684874907) (lf 120410684874907)) (lf 3195205)) (node (node (lf 1946370060) (lf 94566456573996) (lf 1946370060) (lf 1946370060)) (node (lf 3615931174303144902723) (lf 1117012568583127124) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 127008828350631) (lf 8781505937789120135176) (lf 127008828350631) (lf 127008828350631)) (lf 954863185889493046))) (node (node (node (lf 10000343173) (lf 131948912394247) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 1117004869988352054) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416439491) (lf 1130493675550572552) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056403) (lf 130851950936086) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 8412670144302153367576) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 1080987063388209210) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 1130507970409906202) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 130853293113386) (lf 3162383) (lf 3162383))) (node (node (lf 7822230220957885309074) (lf 8855247897879028072492) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161190) (lf 8486484168583169130568) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967070879) (lf 1130525565012131902) (lf 14967070879) (lf 14967070879)) (lf 3244369)) (node (node (lf 1302679) (lf 8412616116499787612212) (lf 1302679) (lf 1302679)) (node (lf 55530505183301) (lf 1035944470984310868) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040049) (lf 91268860657676) (lf 2040049) (lf 2040049)) (lf 131950724382778))) (node (node (node (lf 1368199) (lf 1116978479695626264) (lf 1368199) (lf 1368199)) (node (lf 1368201) (lf 1117018064128081974) (lf 1368201) (lf 1368201)) (node (lf 130305886871749) (lf 1130493675819008012) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781943) (lf 10335420442) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 8486529178191163850776) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 8412616123096857378880) (lf 16174686383) (lf 16174686383)) (node (lf 1826967) (lf 1130534359360454692) (lf 1826967) (lf 1826967)) (node (lf 3326231) (lf 882802289357127728) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 1116998272247398444) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 1117019164847685704) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024067) (lf 138004682096720) (lf 6913024067) (lf 6913024067)) (lf 112159246352395)) (node (node (lf 15100780697) (lf 8486484157588052852788) (lf 15100780697) (lf 15100780697)) (node (lf 125908377182341) (lf 1035947768177016922) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906480301) (lf 9395896332) (lf 15906480301) (lf 15906480301)) (lf 1008916276754251848)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035947767908483083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 900819985864540214) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 136354475098208) (lf 15503843527) (lf 15503843527)) (node (lf 62129856716849) (lf 6494019607249497178132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1663115) (lf 8412535036313332006936) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 1026930672914726970) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1130512368053829652) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 7453250308979743342630) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 819740902544556060) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1117015865775882304) (lf 12282388643) (lf 12282388643)) (node (lf 15101141145) (lf 1130525563669954602) (lf 15101141145) (lf 15101141145)) (node (lf 3309867) (lf 14898937936) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897477251082) (lf 1117012565898772524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575601) (lf 1117018065604477004) (lf 12953575601) (lf 12953575601)) (node (lf 61029808365607) (lf 96766150443016) (lf 61029808365607) (lf 61029808365607)) (lf 94567329153068))) (node (node (node (lf 1089541) (lf 1080989263955099748) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 8486367065097252634678) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 136354877751398) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7010456384819777716246) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 8486403077401597247512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 1080980466318344250) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901283135817486237712) (lf 1130512368188047382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 8191237165519779430438) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626131) (lf 1035913683316555804) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 918844282260521032) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 16443326538) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211591)) (node (node (lf 10537361549) (lf 819754095341912116) (lf 10537361549) (lf 10537361549)) (node (lf 15235326147) (lf 1008922871877861460) (lf 15235326147) (lf 15235326147)) (node (lf 16175128805) (lf 8781650052977196253192) (lf 16175128805) (lf 16175128805)) (lf 136351656763446))) (node (node (node (lf 11074117765) (lf 8456585227) (lf 11074117765) (lf 11074117765)) (node (lf 1324114368157466630) (lf 8486457137089800208438) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 981897982156300426) (lf 16442785800) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 8191264178321450680342) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 1117009266021662744) (lf 1302667) (lf 1302667)) (node (lf 62125695672337) (lf 125352782102586) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 137999044706330) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 7305793452179133595690) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 819749697295401004) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8412724213885960978504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794718) (lf 134703328395332) (lf 794718) (lf 794718)) (lf 3277151)) (node (node (lf 12819095707) (lf 1117002670830846004) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 1117024663211212884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076801067) (lf 7010528436916257636364) (lf 61030076801067) (lf 61030076801067)) (lf 9060728890))) (node (node (node (lf 40133852274697) (lf 8412490000317058220056) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450121) (lf 136351656525878) (lf 1450121) (lf 1450121)) (node (lf 112713499443340) (lf 16442818572) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056411) (lf 7453232293481722200100) (lf 2056411) (lf 2056411))) (node (node (lf 5436219409) (lf 1026904286380720152) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 900825487046672448) (lf 132504104607917) (lf 132504104607917)) (node (lf 14161600663) (lf 16845684774) (lf 14161600663) (lf 14161600663)) (node (lf 3277083) (lf 107764890763326) (lf 3277083) (lf 3277083))) (node (node (lf 10268893333) (lf 8486403088396713525292) (lf 10268893333) (lf 10268893333)) (node (lf 11732417495893935570974) (lf 109959619362888) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15504007363) (lf 76974940848136) (lf 15504007363) (lf 15504007363)) (lf 136349643497496)) (node (node (lf 12953264273) (lf 8412724202890844700724) (lf 12953264273) (lf 12953264273)) (node (lf 8412670170696942895236) (lf 1080983764853407834) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574827) (lf 855760900383555596) (lf 69826572574827) (lf 69826572574827)) (lf 1035937874786959432)))) (node (node (node (node (lf 1335429) (lf 119855828156506) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 1008906378532044854) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 136354475262048) (lf 40136939708425) (lf 40136939708425)) (node (lf 7583957040) (lf 7453277320681902964756) (lf 7583957040) (lf 7583957040))) (node (node (lf 80999653353768227677749252) (lf 954846689523875864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26391299309580) (lf 136352864206906) (lf 26391299309580) (lf 26391299309580)) (node (lf 16040845519) (lf 1130525562193559572) (lf 16040845519) (lf 16040845519)) (node (lf 17248821441) (lf 7453277330577507614758) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161240211) (lf 1117002669220233244) (lf 14161240211) (lf 14161240211)) (node (lf 3557179428) (lf 1026926276613275712) (lf 3557179428) (lf 3557179428)) (node (lf 52232909905947) (lf 1130507971886301232) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309873) (lf 7453367415764194721854) (lf 3309873) (lf 3309873))) (node (node (lf 711654513434574986) (lf 8855464070661142249516) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 136353132920908) (lf 1597507) (lf 1597507)) (node (lf 531485236082262086) (lf 108860778528776) (lf 531485236082262086) (lf 531485236082262086)) (lf 1026919677798285323))) (node (node (node (lf 4630585349) (lf 136354743804004) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 7822320307239519846454) (lf 12148121765) (lf 12148121765)) (node (lf 58829979607107) (lf 136355548889194) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007267) (lf 91269531746326) (lf 2007267) (lf 2007267))) (node (node (lf 139275) (lf 900803496814116888) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 1035947767908483130) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1130525562327777302) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 8191264187117543702566) (lf 3293449) (lf 3293449))) (node (node (lf 117108525703317) (lf 136349911695388) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642841255) (lf 8043735289215570313288) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 16443490398) (lf 69825498701915) (lf 69825498701915)) (lf 3342663)) (node (node (lf 1302559) (lf 98963160514612) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8486529211176512684116) (lf 14161633475) (lf 14161633475)) (node (lf 16175128777) (lf 7453160222693544607756) (lf 16175128777) (lf 16175128777)) (lf 109960491499578))) (node (node (node (lf 13221798021) (lf 131949851967499) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 1117012566569861174) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921925) (lf 1130511267736879112) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007253) (lf 91269800181786) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 8855419023669752184856) (lf 1433735) (lf 1433735)) (node (lf 1369155862660481040) (lf 126452293746746) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 5704810516) (lf 1130500274499485732) (lf 5704810516) (lf 5704810516)) (node (lf 3227925) (lf 107763951239216) (lf 3227925) (lf 3227925))) (node (node (lf 10256524826167014998022) (lf 918828887084318764) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34088820293674) (lf 1008916276150272072) (lf 34088820293674) (lf 34088820293674)) (node (lf 1843423) (lf 1130514570432561222) (lf 1843423) (lf 1843423)) (lf 3285391)) (node (node (lf 10671595673) (lf 1117004869854134324) (lf 10671595673) (lf 10671595673)) (node (lf 125907840311491) (lf 8486511200076538052698) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320978986) (lf 8781415867995595816972) (lf 60480320978986) (lf 60480320978986)) (lf 105560230330379))) (node (node (node (lf 9740205143286557491204) (lf 774702707247513624) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827831877675) (lf 136351656689718) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1130514566540247052) (lf 1695823) (lf 1695823)) (node (lf 2105581) (lf 107763145932836) (lf 2105581) (lf 2105581))) (node (node (lf 1187977) (lf 1080947480969691160) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497320592) (lf 8265096213702441074752) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1745097) (lf 1103492970520854566) (lf 1745097) (lf 1745097)) (node (lf 3195173) (lf 130854635290686) (lf 3195173) (lf 3195173))) (node (node (lf 10268876937) (lf 7822338316140471222316) (lf 10268876937) (lf 10268876937)) (node (lf 106115691372719) (lf 8486457149184428113996) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778798148) (lf 81372987424776) (lf 6778798148) (lf 6778798148)) (lf 864776894657298443)) (node (node (lf 1008893188419813520) (lf 1117015864970575924) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 56629748359235) (lf 1080983765792981082) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826438324303) (lf 7453376395475658784780) (lf 69826438324303) (lf 69826438324303)) (lf 136352864723016))))))
set_option maxRecDepth 524288 in
private def p33731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x417e048804d0169417656f85f715b124e633b8bf115b6063449c505b80da414c82bc1790109414e026804f037926ae6a28d110922076c3cb9003207e1e2c81c86450c9a16d40368d1d0cf619e433b862b1a2a03dc30b8bf115b62db481b841d01a6343c0be89aaa07f1e2c81c86450c9a16d40ed87971a8a347433d86790cee414c7ee8fab2006415c6398d1101de12443158d150c2e2fc456d903f206d416601c900500fa095c35b80150d4a1cd4203505783b61e5c829841b0f16351482b8d1c934b268c4d485f71349415e81a905581ee03bc640505388361e2c0ed87971a3a351421a9049200240d2828c48d0922357a827c6ad0322412a35ac73f01961ad436c50058e0a1c3435286b30d6e1cf480250498f16411c81c86450c9a16d40ed87971a8a412468e504d8e120714356904b8da6032a824c67b0cf218ac822504781220b1c14682a904f1411680086772006331c6888d1518a6124430b8bf115b60644821c0cb0d9e1b4c35286ad0d6e1ce4802d00500f941063b18738a07f0b1c685503783b61e5c1c4838d071e0cc417187190d4a1b3c38280cb04b240da81ec70d0eb21cf281ad0390c8a19342da867b0cf218ac81a503b986a2b6c13f82dea073019c0348cfca06b023433b9035090e185c61a8bf115b609fc16f87190d4a1b3c38280cb205e40de0c88cc4a06b340c6b0902f09221c34359873d081540ce12b903184120a42817c21104ad40962ce9024a05b03d4693502b84fe2b6a812c3a70819406e2e884189ffb00bc1484fa380ce09547d382091a120b1c14849b383ea15424d5c053010923ee6918f711a411e5e0498fa28f1735141658ffd1fba40943c581bf07120e341a282631a3a0e3c0468c79052e06fc33d86790c561e5c30b8cbd038209ac66b8ceb1f9606a480d4797934a26cc4d5478f91f624142fd88fe8f1735148128ffd1fba3eac165806f03a20e241c6834504c6347463c838f0cee0a5c814847f090e124c3c580e903f615446b6478b8f2e1e3c2fd878a936717ec4d95029811a0a5c0778008a04f3dc46b150259ffa3f747d58d0aa047121c68a5021820a042c7e18cc6a03f334c7b88cd4a03b01e4001815c85c30b84065501b81de010c80cc09f05b61b1480bc7670e35403e80780caa02b1d8c37450138dd240463b186d2a01f1b54806cf6302b93ff61358ffc85c31b5c170900b8d661c7a804d00719b2072465150078382071465f5005800e101a004c67705b63e8438c800900ca01a43528ca9196e1c3c7b882830bb232e2801c08b011a331a800c0f701e631927fec2cb01223fcc03781d107120e341c7834501f603a47f28ffd195e347466681c1011611fc0328fa101ee34f27fecd1d1ffa338a7ffc09103763e5a7fec2951a153fee3b286e49ff301e40658f9b9f361ada7fbc75f0ded3fd60e8838c9fe708741484ff18b2610327f7c331071e3f8a7f6c06701963e84369838f0d5a0e14384833104a93fae7d3838f06620e127dccfb90e093fa60e0815c9fcf0b2c1a94fe5836e3f2a7f1c2db1eda09527f0c7650e093f7e3b386f29fbb19ec15b82bb012a0b1c7edc21705213d3622e86771ee211c46b28d5d1ade01a424183a1083a3f5c6b884970aa2154c7a64fd98eca1cd27ebc48300d2071406586d30d5a1ce42024fd58de63f4e3b386d09fa307447e7c2c11f9b0e5c1c44fcb8cee3f2604981a29f231944322806d00de0d4c7c84fc78d4a1adc03c4fc581961b4c35686e902bd3f0e0eb8f869f8304440b54fbf8dd61d7c3854fbd82ba01e47ddc6e51f731d9435b4fb78ece1b727d5c0951f553e667cc8d6e9f6b1bb410882551f671acc3864fb18ad217727d7cf7109f53eb638680cb0d661b5a7d1c6771f453eae163828c9f53024c7d140c7818e3e9e10882549f4b157c2a84fa38232069a7d0c2db1f3f032c7cec7191f371d943674f998cee03dc16d87190d4a1b3c065848109063e4a7cbc05501693e5633b848f09163e4e6b28f711ad53e4606e80df07193e3e0688f8d81a60e327c5c6630d1d3e2612383289f0f19dc1c3c093034d0e161c380e307090886167861301ca0e2210fc21f044219627c2c16506a53e0e055847c9f0306340d64f7d8cc23df27bfc2d307213df6188832a9ef73d7c01a4f798cca1a42317c6210d05130e01780310af50a261638288874b14942bf85810c5e0e9402585a10416130a7bbc2c505151cb62f583e908e9130e25f84c307ae005c39687650d453dd600e803107e53dce193811502953d261dc8f489ee3025c24a83b908b50ca633083289edf05d4088814a9edb1c147b5c7650e313da606880d50aa13d9e06a80e503fd3d96038866d083105fe03580ff02fe02127b1c75f0dd516ae20c85a30b5619627b0c0db01c200d27afc219043619627aec0ff039e05e40fe4f5b893e03a27acc48109713d5e29f85589eab03fc0e7817903fd10c607f806b030a10c40424f53830214627a8c1751e9f04440a64207819e03741014201840e03441004f4d880a12d47a5c7350eca1d2a7a4c097092a114a7a3cc630a42319a7a2c1fd03fe3d0e34f86829e83133c26886570c820ca479fc24f047a00d279ec64f0c821a0a79dc43b0a493ce6164828c9e6f17bc3414f35823e0682265c4c9099600d2799c30b06d20d7a798c21d058a0992797c2d505393cb625584af1721) (ReplayFast.packedGroup 6 0x2692054c78b1a8a347405486030d5a340433b8f7119fa12446538065132219443228353070a07442fe838f01ce0b1c4d98cf1011a032c3678d030d4a185c38c82e28d5b02a46a28d1d0f1619dc328864500ce3e441a98f8f0bfa036407382c720763dc422d802100620e7c1d98fc30d5a32dc65a8ca909221674817870d0d661cf4203841b083e312c0c280848d5b400c33b8f7100ce342c69a8ccd042212442ce81c104ae1c2435686d31a7a40fe07b80caa077180c69c50378842359a81ac3b308f940a6072838ca02f19dc7f5cf711ac11aa6108806705061c3c38886a50d521c643838feb05b5269606586d30d5a1ba40b1475d8e22405c16f4603815232bc3c580a90bfa039c0e886450ca20d4c1c2875d0382072433b8ccd0c0635023aec78b015217f416386450ca20d4c1c2838f03a235142468d1d1a1640a463c8fe5199a35143c580a90bfa0b1c68585d90eba12340478d1d0cf619e43158d3d01ee185c4d2502b852a31ba0bfc04f02fd404601d8078936719dc0e081c9198a3414301c9b31f9517f6328864503a20d4c1c640a98f16351405485fd0c0634d47cfc59d19ed30ee680859d1abd17f62fe875c97371d9c36248199f3e0b7a3aec78b19ed17f66a2878b03b61e5c054881913261d7480186770bfa3dc469c45fd9a8a167410880671a3a2e6c2fe82830e1e1c4435286a90e321c1c7d38331070a0e3c16e8c358c2e35822fecd450b3a17f42fa85fb1a3a19ec33c86770c5635845ff8ae901ee06447f64b9b9a8a167468e867b0cf20a5467382750c56358480084870c2e26942fd827f15d1269610880670cee2fdc57089a503221a9406587190da60b8c356838f0e120e144d5c3311f4d264e33b8cc519aa16747b88cd29033076c3cb80a90f16351440c8cc50b3a13cc66948199a8a1d740ed80a91a3a1e2c1b389931031264607b8d0290331e5c80185d91032341427c8cfd0b3216542ec89909033123433b81c50a422fec2fc8bf70ba220642798cfc903319dc40c83a7088e1d0c35486d10eaa032c2a280eb01e6154c628905b1ea9264e6a2875d0bb202a41b3859b0b2e264c4c8c9910a461a4431c835d15c92696367870f0196064414349918cee26424d1cd6109f235b24c9c0a91a8a1d742ec86770a4226465fd85f917ee173c5fc475d83b61e5c80180a91a8a34743c5867719e2331c033859d1a223dc427c89911a26345c24681c50a42032c36786d10da61a9435486ad0e321d0c384875d04aa0cc41c2838f05c617e42fa8bfa8ebb19dc2ce8d111ee2344c246867b0cf2005422385f50bf618ac5ff42d780ae02d2054c1db0f2e351468e878b0cee02a47b884f905ae180c6788d17198e344c249808f1322019c27c8d17038a1d740658fa10da60e3c35683850e120cc412c475d83b613e468b8521038a023c033875d0196264607b8d148ebb0a4c04780670da21b4c35486ad0de61d0c384825904ae0cc400880151f1e0e340ca844101b206a422e809d017631ca301c095058e0a34823842d1fba01b4026905685af076c05484f90f2e351468e878b05ae180c2ec8991198a1d746824991811a019c108902f05061c1c4b1c7670e211d766a2878b1a3a02a40ed82d70c061764246827b011a19ec33b81c50a4220644c982b504ea400406586d30d5a33dc384902e8c0702340ed84f90cee3dc43cb8cd51a0235a40e282110926258c7f642d7811a13e433b8f710f2e180c30b82d70eba33546808d69038a019c81784931f59210e80887088ebb19dc2ec8d6d0eba019c4d188188ebb12346b6808d0eba1ab4384902f1a051d7636980cb038a335a301c4f90f2e264424685d90c061d74356870910863414427c067205d210e33b884f0b82210c4d28bee909f19dc4278bf7134b40bc4d1c5211989264604684f90cee3dc43cb8cd51a0235a4033902f0926071438486ad0da6032c4b1c0f71acd02a60ed87971a8a34743c5867b0cf2193432285b5135602a44c8862b12c5264633b861720ba0b5c13f8bef011a40e46818d6119ae40bc248904f0e11258e8158c34815326ac3c590390c8a19342da81db0f2e351468e867b0cf202a4662902f0e0a1a9438c862b19ae03dc30b903a815319ec4d5827b13220ad4113824312c6023481f878b2072191432685b51a8a347433c86770c56268c4d280a90c2e41746818d61042240bc24882750e0e40043548fed0e22064414189a98bee2fd2054c09103b61e5c33b8939186a2fc456d8c3b0152416c05985ff2002115c0739036934b023433b8d6720a2340407b861704223fb45f8819115b5268e33b85d916d62b645f78c21031a161449b83cf01662e6a4c8c78b0c8a19342da8d450cf619e431589a492c734746a2905512c6121c2488d6092c73f744d5808d0f1640e4322864d0b6a076c3cb8d451a3a19dc4d180d301aa0e244b181fb052e15444c849a39fba26ac81f878b0c8a19342da81db0f2e34746a2867b0cf218ac81a89a5052e31f46368c810c2e108449c905b188d26460468c7118da320c826902e92c719dc4c88963134626a42fb903693571e2c81c8d451a3a26ac8238cf11a22314c24880f3209231cc8309058a0c71b3c3b286c2a09326ac3c5904718a63444824906188423452823c095058e0a348238fdc935740fc03689ab012a0b1c14682911fba007c82bc0f920ad)) (q (ReplayFast.packedGroup 6 0x42c620f8406a03b039407185a98b52184a7dec063203a1d643868255002200147de501d80c61afc376901ca15f124c7ca484390860962856c67714c20dac50e50ab81960dec36a90a98ebe1c9a7e3cfc70d9d429e160863c9fa7005c0658fd30d4d42963ac871699bf337c6848fdb812a3f6a851d0a319b5423e10b908ea1470d6c68c50998386022c84c50a1842e0ada84fc72b0e7d0a9604882a505194276161909b8c4a183a84cc37703261ca43ac86f8a12f418c06550958da2032a7eac35b01963f540c950939a120d6c68f5091812a0b12847c09505460a3a845c06301da422a846c16f1921422e04f807b21132644363508786b60a02842c1d721070b041c4508197ca10ec5ca507f811a0a0283ec36b072141ee15e8290a0df1d7c38a50318ea61cac3664ff3813e249e38b87590d950b5e04880fd055a0b5a469cfd119910b1610e82c5052121ae43581270256249a435c8d3025a21aa7cdc41f19a13dae322864f165305ec27d4a8b81963e6c03d4a798dae032a52ecccf0f2e32c251cccaf0d531e5c666430d860a0c820d1c30d03461aa466649b7893a13ea354c6a91a5d26be1488d0c8d531e5c33c89af0d5219443228350935f194432283510f970e3c4db87cb15c91aa61ce86a892cb1c3c7b582da8dbb0c141b246a9936e2a2a16ec0671f4e09548188cc6834741ac837830d03461b7466482dd198a019c0618fdd012202a4835838f1f2203ec0e8838d01d20cc424c8cd519ae023c07b86a905b6331c38e82910ec608244abc70904a90b760618fdd012241ac7f982dc8dbb41ac328864501261e5c36e8fc3005e0d4c14882dd1a390c360d18fd1061a19443228965199e255c1788a5d136d255e4b28ccf061a194432289af06e629744ab49b7936e0da41b98b28936f29e41b58a3892cb1e5c18686510c8a0d444b282f1135e26dc4ab49658ca219141a8830d12ca28e459489b786e634ba4b2c6510c8a0d441868d2f06d60da453c430d8ca21914572896505e22a2c7e88ccd0f2e0d4483e41a383463f444db41a3936e0c340d18ccc8f970dbc51247c784ce0d3a0d1cae50ca219143cb8351144a068c83d8a8a83471f1c3e5867715822b9433d82ed05fa0bec0e68ae103463f9407481f5159a14fc6a0849708f234f42568aa8936f0c344db8ccd0f2e2b9432886450cf20e741a88a8b20fb289483dc36f1a5d41e617186150c1126de4db8ccca0ef076c1a949b785263eac8108d1c86eb024c1ba46dda0d618f60eb838c86eb0a3c146802f01c63e1a187c209051d0c3618783670dba0d94186830b060a0dd43cb80930c7a19dc328864506a226dc19581cd0226069a1bac2930cee19e433d8cc7012a0a3c1468033043a039c15e82c908b633146648cdb19aa019c12a808f091a1c343ac86d719ae18ac07b861701960dd46204a5d84da0d3a36ecccd06ce1b741b98369165229740e68fe518f20a646714a5d8cf241da36ec79706ce1b741b58a5ca0ef09cc1ce4a5d8f2e1b7404986770ca219141a88a5d147207340d181f514ca41c629f8556a0db07347f246dd8ca219141a88a78861f0d841b1830f06160c1413d86dd20da0a4c6678c5b20e231ec07c81b720bd41c614c829719ca09c468f46dd8cee41c466780930f2e32c40e681a71fca044c63d8c9301da05bc36e479783aa1e5a36ed07500c60a4c03c86b70d721d943b387050dba3e9c67c907718f60a6414b8ce504ce347a83bc0930cee41cc649812f0352068c0d280d1003a02d2839c0930cee41ca83ac0930cee00e401d8c7b192641ce08981b9034941c613d906da0da3332837c1d1071141b68108fd11a3941ae1679069858202a2810c1d70f2e194432282d301520b3c1c683531fca09ac4d2500186160dcc1b04fff81f63ffa7fac6dd0ece1ae27a3ccc70bb233523a8cf4718991d1e085860281870b4c05482cf1fea3eac16e82d301520b3c328864506620d4c0ed8389071e030c38fc49d05cb169c30940c38f2e400c81c82e501d6030c07780f71a2a415406d8499093e40046818c8119ae35b46b38d611f4e013405c83a70a421c3422e87590e8e1102172d0390f2e0b6c38e87630e120b9438f8fa719ed1c7e81c8cf104aa082c13a8cdc85cb0b6c38e87630e121aec81c900305ca3e9c12a8c531a220014830807c85cb0b6c38f87590ea240e46628cfd18a20b9430a860f08fe127c7d081c51a090b9668186770906108440c84bb038a154c68282e1893e154216ec2d301520b3c834838f03a20e341988263068a182c3098615093a127c135826f20020b74172871d0ec61aac37482e100ca345c81081c902c50b8603282cf0c26127c24e8499011a0b8480481c91f86358c6338ced1ad20414106803d074e005a16ed00105ba32f465b871d194a312c21080690ec600f435d807ca0d30e141318220a0cf03e482f506582263f0a7cbc0d101ae3e5a82bc0e520ab184c2e0860e85c3182c309861508fe0b82827c0ff03f94036182831e8c03403403386d50e16032c300825aa09b032c7e98710a0571d9438749a5934a40ac63950498cee344c7b88d109fdb0254163828d05220a4c1048feca08f210c7d3503b8ec61c22808cca91916314c7c7c16f02b926ce07980ef188d269614d829719b926463b186ba8d6719dc6318f7118c11ab603390108d4b1764680460380ca) (ReplayFast.packedGroup 6 0x19dc33d81e7012e126422b845b073e0ecc23e80fb216a03a4863c2c91a29079e0318d131ace025416480f503cd42d60458fd781ea10847eb41e78522108410b8ce9019600f485a4009839a002407a8cd7001203d40f380e501c619dc0e881d3218e405c86c90db21ba43246a78d691ae20d6c2a150c9a1ba436400480f5218e405c0e8867721be2b0456390e10d164322870c1e701c6039400480f5218e436c6b750df83a2002407a90dd06b6353286ec1e7001203d48488d14a1b742cc6b050d9a18e002407a90171ace148400480f503a635b2342c6850c7135466608d510216435e1ad8198a1ab1b64065501d8bb2148c572901d050d434e65f8521197143463b186aa9f2719dc7c950cf8cee35246a78f710a42352a866d0490a42345a864c5d91a9515263458548a18f073c0e98faca18b032c85ac6cf0eca1adc03e504382de057a004c1e704da0022811c0631f35407634390c49fe3068c7a38cda888f17642234f9b9f36032a7d6c3fd0c8a193c27d4f9b8d9e1d9435b80631f2b00fc20f807c996b116c689495793221d3a2ebc35b002600540cc843f050d002668e81e7203a002219dc06320850cd635a840a801307340f39091200606fc03186770f163eb46a28009091a0cea004c1d31a8a00243458d40801307340f39091200606fc03180cb0daa1d7c393833506f2073c6a28d0b039a079c8489003037e0d6c0d1827f00110cd60f390910f16073480181bf01ca035c03186771fe20cd466d90a3039e074c6608d7102163e5406586d10da61d9c3b186f30e7206642908d6b1ee2116c6b2839f07660df6202841f1ab90cd603181cd03ce1e2c8488ff1200606fc07280d70cee431c4ab85d90bae0cec06586d30ec61ce41be833519aa3dc422d8cd314d30e7c1d98f9b08090df619d868b0bf6074c07280d700c619dc6b48f7108b6358c1cf83b314d10cee33b849321990cd61ad8677158e07340f39091200606fc03186450c9e032c36986d50ec61d7c39c872706fa0cc40e781d306760cd428f8faf1ad10cee0f38cb519710cd619d83350c71255e80181bf0cee19143278cc72046073c0e980cb1a2e1b543af875712ae42d2863d003037e068c3e58331218e408c0e787471951431e0df867706b62b94343868b218e432438887670da2032c866c49103a6356a865cf711ad1432614282d515c2173c57150c78cee2b04246852301961b443b38711050e431610a82130c713fc68489003037e19dc7d6c1d3199e35446868d4f039e3eb465880cb02161b443b386f30e863fc42ec8521088e0eac5fd8199075a1a141ae86389fe306fc7d680cb0da61d8c39c8ff10662180a828d0511aca12246b550b18d9e032a856c00500f9079e0e781e6a157084429e501f8cee122c247901e9f3b3e7417150278b4e34827d6c6770916123c6a58f711a913e6617a828c9ab7409c6b44a69a162356a50fc6b72159255e34585210a91224e2ce902e8bff167485842dd86ba1a1416e433986720ccc31c45438bb22b0229ecfad04ad079e0f38cae85bb0eac1d6863883cf1944322815719ee14f44ab836706ae079c19b82dd021606fc03181d31a8229a41058a1e83cf33dc29e8957066e055c328864506ce0d5c16e806301e6150c0f381d31ae2022c4498d1706b628ac2ff8a24912706fc07280e301ae19dc148828d00660a4c22d8fa1091a35a20f3c063066e03cc2a182dd011607340df80e301ae079c449868b092642aa449cf9921460a4c146454381ca038c309860f0b2618541bdc89304b10b760e681bf01ca038c06b854305ba1c1438487650ec61c64392837b0d16336c3078615135e332407982e294d3038c0f3835b19be342c8478ce283cf19dc0f38a1c92af255c69749af81ca038c84d48939eda0b8a29ec157039a038c29e81d3112617f4667489381c6055c29e889319ee255c4d7810b011606fc07280e301ba018c33b8d4d01ea121406586cf0da21b4c3b287670ec61adc35386f30e861c2412b85930c2635442ce8d491ee2352c2908195035229a41cf8007215b106420d807c94d3034406b8063002e110401b803908ba02dc63d4a1f922e09524abc15701c617f248bc70d0eb21bb40b148938bfa353a29eccf702ae1944322836706ae14f40e98d408bff06fc07280e31126096438687590dae032c2ff90551ae1224e07280e30b2617ec3098d708f7708441ad82930501150e0e98cd88a7b0cdc0ab81cd01ca038c322864f0a7614f42a1868b19b6431430945438f7614ec0ab81cd037e018c33b86450c9e13ec7b88cd50916150c06586030da600443b189568a87073407a8cd68a7b055c29d90ad037e19dc322864f0116042c29081e706d6063448b81e314d214f430184fb01ea3dc46b341e78216022c0df8a2b0a8614fc3018a1f03ce14144498077142d2c4633b90ad06d20dbc5634a338cee28cc5888373150943162d384faa17b018c85e50c386b60dda860c9910e3926be07180d7041208444d750bf89d63522040c063010142f601e8078a177164c30950b99a32423c67750b78cee1914327808d011e42d67d78d129ff3018c7fc4fc780c63f1a859c5b10c2541ce01c803b18e241cc6444ff181ca038c06e80d70cee352c7b8845b1a9200cc1cf8ff104c932d607280e301ba035c03186771ee2116c65b8033073e0ecc1328cb50b26))) (q (q (ReplayFast.packedGroup 6 0x14f221cc6790cf6185c3158ae90bf62b821bcc5b50677167456c42a5857a0a92011c0231a810bbe2ce840c8317250404f8439014b062c00b4023804632d405282ef06f20cec07a90f11a990cee0528023196a0bbc1bc8d45215e0714045806301961b3c36986d70eca1d8c3ac874b0e721d8419d878b1a3e433c6a6835986b2185c28f86048677008c857808b038a029465a82ef06f2351403180cb0da61d8c39c86cf0eca1d2c19d8d3d0cee3dc47b58ae50b36147e04b80630cee108487485f50bfd0cee04581c50a3e0d7469e86771ee2166c2ca833a8bff12dc22e8405073e11621bcc1c501160d6c1bc80f301ea09b46934379a15e018c06586d30ec61ce41368d450d1634f457286771ee242bc03186790cf618ac57485f50c2e439c690433b88420cea177c0a5196a008c1bc82ef0bfe03cc07a8d4d0582349a2ffc023196a02941bc82ef012e19dc073845b07660e7c85781c50116018c06586d30ec61ce483480231a8a018c8678cf90bfe351a177c0970cee039c22d83b3073e19147b8864d0b6a09ec85781c50116018c1b3835b05a20bbc06580f5202e35bc3458adf06fb167468142ef8c8a19342da837d0d162b7c57285f505de2ba21bec6d30ec61ce4857806306fa35921bcc3790e4e224e07980f51a9a3f446934727814a008c1bc8677196a3dc43938937215e022c0e28d4500c6032c36987630e12224c0548cf8926f02a46a44727804642bc04581c5014a0de46a2806301961b4c3b187090cee32d47b889370e4d3e562ce8fd119f124de04581c500c6032c49b8cf69ed719dc7b883591a691c9e3938d60926f166c36987630e72167487447d786620e32393c00900c6340c6a682110b3a0e34198825a8b373f446a443798046191433b8cb51ee219342da80a5038a022c1ad8d450d162b7c1bc80f5126d0de63458ae50c8a19dc7b8864d0b6a2b7c2fa8ae90cf219ec31590af00c6032c36786d50eca1d7c3a5872706f20e3c34586770fae025c004867b0b36115c22d80e9127b0ecc49cc0fd08f9166e34586450cee3dc432685b515be42bc06a8d350b3a340c57285f50012108425d85531ed608121acc0630842025c33b853f080a12d41cf845d08b1029633b8cb51ee20024322864f014a0d648488d0d059612e61c6834509f50d6601180a51a8a32d404b90af038a022c33b8d0b06b2039c16382bd08b6433c67c8d1f0766167407990ed1a8d0d6668580231a8a32d42cd8677012e0a44019845908ba0a3414986451ee219342da90af038a022c03186790cf6032c36787650d861d2c4a090f308e20a94059862b127a14fc1ac8939097224de681859d1ac10d662fb85f920ba063449b40a5996a025c01190af038a022c0318677014a039c22d83b306b2424415f90cd1a1e342401f841f01e643121acccb5012e19dc05280e708b600cc1ac82bd051e3e54079902c9f2b008c3228677196a3dc432685b5012e116c1d98457215e0714045806301961b3c3b286b719de1a2c49ec6790cf611f431580b3127a06345728adf0bea2ba2677c0631aca3e546ae4359996a025c33b80a501ce116c1cf90cd216a3452052c0230b36029484890cd0a3e424468a8d190d1619e433d835904da18ac8758d0886b3424468a90af0116071403180cb0da61d8c39c8d1906b243a42cac595128b166431c459b81e603b407a8d151a4e0a9464040a58046191433b8cb51ee219342da8097215e071404580630cf219ec06586cf0eca1b0c2cd868b19de0a3414882930066116422e80a5031a2b9456f85f515d218ac15290f3128300e405140a588ba0a4c03180cb0d9e1d9436186450c9a16d433c867b014a43cc15280b30c5624f64a289410bea24f2879cc8118e231f42108f4d8b3a0cea677c023215e022c0e2806301961b4c3b18739219a33c42ce90e91a29166e04b808b001219dc68c828d05220a4c019821708b233bc22e8f4d007a028c64245978b36165c31c50f19fa21e2a875c61715d1287e0318095058a0a4468080270066082410b8ce9019600f4367853d0eca164c50f8c3aa1c7018c7d350d993221c4a7b6c2e31eda3e9a864c48100c60e9c21084068047008c6a04f9b9f4e1c148028c758eca164c38c90e30c150ce607980ed18e9008e86c82cf01ce036429086770046433c6a58d4d08b60e7c85a4023a1b20b3416180e701b2147c29081c50046022c031867721920ce47b8845708b611741cf83b321d6164c304861521e2349c6b08d5901e6123c7cd50f1838a022c03180f5090a42d40658d550d9e108c3b290ef8e9612da875c1c5011643ac6938d611ab203cc24790ed883e0cea875c1c50116018c07a8485216a42ac67e433980c6359c68080f5090a0844065853d0da21b4c3b387630e221c2414382550ada0ce2864d0d90592037c29081c5219143a603190e78842102a872c013080942b603190aca1934324824402380463502871c61505c53f5e84b809e8047008c0458677196a025c24c845b073e43641678d4d1fae433a86cccb50932415265ac5211a71008e290867706b6436401380230052037c07082911969437e07d80e8a1b314840c8808b06b643648668095058a0b24148820921be438604a82c9052200cc33b849908b5437e0318d5f1ace340424e80f5090a184c86ec5930a7943661ad81912193123c290808b0012) (ReplayFast.packedGroup 6 0x32c36987630e721084554c3a708091f5e01180a5092e1f5c69c8023093e191424d864d0b6a35142ec8f9f15b11f5e1098023093e3514052849708fe039c045800900c6064406586d30ec61ce43848cf704221674864825b0fae352a052c023093e084c0528aa921221e2c6864aa98046127c33c867b014a18ac2108d45092e126c23f80e701b6061c32686450b6a0bbc1468293031606444d18aa78b3a10e467949a3a0ba2b6a0c5c08b00c6062c691861710310bbe03180731a1233c42ce9044814b02948488d0a814b084c011849f1a8a125c24d80e701b6002432686450b6a02944d182ef154e0a947e88d0c954f084c7e88c7a85df19ec04c846108f20bba4d1cd131876352c146905d07120bdc56d42ef95522abc2fd8aa6814b11fc0458191031a0bbc16280a5054a342a052c023093e351424b847f014a31ca177c023093e351424b847f014a344a162c039074e118405086c70ec61ce417742138046002410980eb01e603b407a8d2706f20d6c6408091058a1c3c1d29017134532d619b85d91449268e38783670a7619443228d67134641a46818357066e427451285d91add1c3e24d8d60858b008c0048677058a3e921d2c06f057e03a2162c023092e0b121bccc81054a3452162c21301ea03b40798023093e30d46b38d2719020a9468a835b0bb209b41fe864d0c8a0de46814213804619dc162835b042610dc7b88497196a42ec1d28d610e0b121c2d48f92874b025c33b8023092e116c1d98f711aaa0e7c22b845d086e14ec0458cfd218e17cc6b08211007e018c211807d0d6e1ae43b287670e0a1c3c3978257050e0f642b683a4a18f19dc7b884371f26121c6b050bb996a120c69e4cb58cee008c0048213092e15442a9809708b60ecc1cf845708ba3dc40e1808b00c6032c36786d30eca1d8c3a58739196a355480b90b9884612d249cc0970cee116c1d9802908ae19ec15f893901d13cee2ff84ef196d32d603182ef080a107c6ac42138046084c65a8f3b215942ce16690b29e77008c1098cb5090208562758d6084270b140e180230116018c06586d10ece1c441098f3b042a42b62758d5e9e77084c01183a919f616a46378f3b0bfe357c27c8cb8a1570afc84d4f3b8cee008c00483a90aa2154c162808b0386018c06586d10ece1c4436787650e960d6c29d8c6f04220a1c21d85ff1e76418430486151eb241a64d18cbca0c3018c86e4f3b9aca13e466045ff8386022c2ff4cfb89d635921d4c49b093e3592109c2c50116070c03180cb0da21d9c3888cfb042a084c2f986d30ec61ce436787650e961adc1ad80230a76359c21090ad050e09b469184390c2e101c25b83a91e7540760318945800e01f210ac35b01164072109ccfb07fa0b1404581c300c6032c36887670e22084c6808c3b2155084e2f9864507fa19342da835b0116148c2ec828715b208541098944a04b127c2d44cfb9a720b1404581c300c6032c36987630e721b443b387110de6008c00486770bae0bbc61a8fa498e3018c61a840d0b26184c6b74c35893e35ba177c06318e10b160e1802301160bbc21b82c50b2e438461a8f93090e405a61ac491090635ba2cbc4372092120c68a42c58cee125c04b845b07660e7c01480331ee2018c2cb82c521c20a4415e80cb0d9e1b4c3b287630d6e1ce46778cfb186a33f267dc063080a103420f859d19f5165e33b8497012e116c1cf843700c6412435a859685df008c39382ef09d64142177c1c30046022c03180cb0da61d8c39c82ef2122344c6738ce989d63442673d091074e165a638c4210809165e031906108090bbe834808b0386008c57480a505de31bc2cb8d5f09f217fc65c45978046070c0458c6f0a46165a637c4eb19f9165e03180cb0b2e037c2758c35812a1b4c3b187090d9e1d9438c86b70012018c6908c3505260a3c0178209042e09546738331066e42f465b816d02d530d661a82de8b2f025414682910526082410b84eb0da61d8c38486cf0eca1bf40318ce7007a08bc12b82550606165a177c08b0386018c06586d30ec61c2439c83fd0316340461d8257002a10320c5c08b00c6032c36987630e720e9c0c584050842340a0c5c3a700c6032c36987630e720bba052c0950116018c0658023057a423c152828d05220a4c10480a509d6357c36887670d4e1b3c3b286c30116018c6738c7d007a062a052c08b00c6032c36887670d4e1b3c3b286c318de00f42ca8d0118e20e9c052459580c61652637c6d10ece1a9c36787650d86022c0318ce918de0e9c01c80a5814a027a574c08b0386018c06586d30ec61ce46898cf1204a344427c8ae8a04b018c812506980461c9c6b59069216b12046b750699a3202541628d070386022c03180cb0da61d8c39c90331aca13e42ff8cc0a0670e9c81984211add40ce0318404a05b1b4c3b187090d9e1d9435b8d19012a0b14683800900c642e415e820b217a0a4412a816d004e00bc198833702d63302393c49f0e4e16a616685a88e4f1c9c2758f6b996a357c2408d60996b12242418d668e4f127c0e1808b00c6032c36987630e721c243938cb51a2224dc16490ba996b127c0e1808b09f20b946788ae98bfe32a2172c2c905c924de0318cfd1a22025416490328e4f127c03181e7074e103420285930842431c3094605893e42722ffc10b0b370cdc30145958b3a)) (q (ReplayFast.packedGroup 6 0xeac27584508e43025415e80e888a3427404581c300c6032c36987630e720cd479d8cfc8813025c22b433580c6108419a43ab8386079c04580630936125c06586d30ec61ce41d58cfd155234021d5c08b0386018c06586d10ece1d0c38886cf0eca1b0c24b849b01ce036c01183ab08420ea46af8409088a11042ec800708a10eae04581c300c6032c36887670e861c4436787650d6e127c24d849700460eac6af84090db3407422043ab8116070c03180cb0da61d8c39c86d10ece1bcc01183ab06b643940cc43ab8116070c03180cb1e9a40b20f3c0230116018c33b81e70756207c36c8d4f19f235240e280711ee2352c84e8d4501961b3c36887650ece1adc3a18893073e005480e841b0e41207e33b84850902356a36cc3ab03ce008c0048677213a1a1403886d91a0a341c3458ac710460d6c67887d7857a1eee08180e88db319dc7b8808b0386018c06586d10ece1d0c01186d9103e1eec1ad8ac70fae070c04580230da21d9c37984f31aa11eee36a875f0eae1b443b387430386008c04587bb2059207e20d80710116070c031839f002a1c8686e84188db319dc7b886d10ece1d0c011808b0e421b641ad8ac71a8a1f5e22387d68db319dc7b880710daa1d7c3ab86d10ece1d0c0e180230116002481686d90d16151c5aa881f057a287c17c8441095a2ffa40fd0490882109422f8d0e8d0b19dc32686451ac635942da868b17ea2b1c5fd881f0bea0d6c5ff8d11057a0be2312c06301961b3c3b286b700fa001429e42f9812a0a3417c80e8875b040c0ff43ab83ce008c04580630cee036c073847f0c4a353c6a481c51ee212746a58d4501961b3c36887650ece1b0c37987431126001c00983ab075a06644a28d0d06ba17643428bfa928b0a941468c7b052611840514893888e11046868461054a31ea3ebc68b1ad11eee33b867b0db21a2c2a384a908822e3c82482a508f11b666b48d1708820a942308c828c4b079c03180230c4a11fc04581c301961cfc36c86d50ebe1d5c3dd81c308fe17fc2a484f3197d1cfe36887670e221bcc0e1808b1f2640b42eb873e8f77070c23f8d050a92341a39fc6d10ece1d0c37981c308fe035406d802301163e4c816844106b6117422f8461032e357464281a900b202da390c6cf0eca1adc80e46d981ce036c01186770c9a19146b18d650b6a1a2c5638bfb17ea0d6c2fa8d111f322ffa312c1c308fe039c06d808b093212746af8cfd01961b3c36887650ece1b0c37987110e86102422080070bae114668882a5051a31f414980a28813035406d808b08ba117c2308d5518fa0a9402c8d110f7602e20f3c08b00c6120c21081e7213a11446a781c5081111460f3909d0842120c04580630386102606586d30ec61ce419ac3fd080a102c1cf83a71e9630ec6b541e78842120c045806303ce353c67c81c5081235142ce83348813039c241808b00c612646a586b521920b362c986250c15079e24183fd0116018c0e181e70942032c36987630e721b443b386f30d9e1d943a586b70386035406d84210906008c045800900c619dc202839f000e004c22c807b032a11740b681a9096a084e2a981fe83cf12640e184210906022c03180cb014b018c36886d30ece1d8c3798739080a070c011808b00260e9c0cc835b03cd008e1098893014a008c2d482cd0f161022166cfd10811008e0118009059a102405486510c8a0b041c684ef06a50b36052909d059a10241bdc00900c60b3c1c4838d0c1e184c1c783310c2a164c2d3902706f633f2204c2cd0046084c85f42cd859a1f5c109840901523532204c2cd0cee029439084890812107c81b809708b60ecc6ac4409814a1f5c166821308120b3c6a644098012018c30786130c2a164c6a68d2708a20e24204838f0db11c8616687d70012029410980631a9a0b3c1c4860f0c260e3c30a859308a2349c20686d98e7e0b8c395872088a30e7c1d38f4b1acd10e606586cf0da61d943b186b70e72251420242cd8fae19dc0118009014a15442a982130116018c241842108a20b346a2878b1a3e185c25d874f0ea61d8c39587390db2102c065819108710b36166901688a3108424187d70cee008c00480a50aa2154c109808b00c641746a28aa70322032c7cf8450954f19141fe864d0b6a2a9c640505d8842120c0319017059e0b246868cf904224174202839f074e3d2c6a5505d8e6a1cf43b287590e961c3425d82570c2a164c30447d784da1f5a822c3450719405e241860f0c261854620c59318811f5e10987d71f2b3f446a6437d89220ff4031837d073e0e9c7a58c3b206e102a7a5c67715cb025c22d437d8922018c1be840c8faf084c052909d1a8a3e5403180a5004619dc00485510aa60ff484e8d4508421f5c22884910c8a19342da808b15ca3206248905d1883102c7a584ba88a312441fe86770d9e1b4c3b287630e961ce425a8405081611741cf845118751f5e21083fd014a42746a284910c8a19342da8677004600242a885530116018c1d384050e6a1ce43b287630e961b4c25d84b508761f5c572c19101951f5e30a8ae50bf2268a052c023093634d469e82130046127c6a2849708fe14ec04580630cf219ec0528c810c561f5c3c58d4b1a3e176430b8ae11882064406586d30ec61ce486485990d213e7e36987630e722aa621080631551320613687d6955f) (q (ReplayFast.packedGroup 6 0x4244052878b097319e433d862b058a108404580630cee032c36987630e72351430b8bff17ee17ec20542dd8046022c0318842858b19dc8498d2b15822b1c2fb8ac2814b062c0738009093e02941bc9045200d029624f818b01ce0ff400486450c9e12e4052418b88420ff408680230c9a191433c867b058a18ac2da818b03863514177861705ba347a177c67717fe2fdc2fd8bf085bb018c67982dd0b3a40120c5c10d058a02a408682c50316022c03180cb07fa191432685b50cf219ec31584210b2a0bbc6828cf91a0e125c1ad8f9f1876268a2cac02305de33e43428d0685df022c312859d1a89062e33d810d01ce036c0c38421058a0bbc1468291042e0aec14980330116018c06586cf0da61d943b186b70e961ce42ca8689031640cc6b5468988420ff433b845908ba11c425b861719dd0bbe1fe86450c9a16d433c867b0c560bbc68c459599e6337c695820b0b290b160738421021a0024031849f058a07141bc8d051a520e241c6838f06620f8c7cd8d1687c7039c06d8291051a08241498fe2858b0b1400480e7014a0e3419884990116018c06586d30ec61c241f190e31a010f8e0458063155d0b16052810d01160b121d5c6b70eca1cd420242c581ce036c210800907120e3c162828d0526018c06586d30ec61c247d082dd8012039c1c6833101b63e8c67942c580c6342467880cb0c4a31d436741e78ba22a4a086c00903ce0afc086847f058a0eac86d8d45091a0b721d5c2c508fe122416ec9391acd0b1623f8483090e12047c990b31272357a086c2c5021a070c7ca410d9fa2043416281e7057e424401183ab21b6353439f8d150cee0b721d5c70f075634541f18d4d0a861a1633b835b0d162b1a1f1cd6f075712746b0410d83ce0afc0458009021a0e341988747021a079c00482bf071a0d141628cbc821b0b140f382bf0046022c0048063021a032c36886d30ece1d8c3a187391a9a0eac4498d4112721a2481b83a707c631c21d5c08b00c6079c15f82c5021a426c1d580ca821b022c031810d01961b443b38743058a079c011808b0dfa350424b8c3507c6359a086c2c503ce42440118063021a3534045806301960b141d5c0230cee1a1416ec35b158e1a2c6b7410d811619dc24c8d671a9a043468a42c583ce0afc03780230116002433b83ab05ba070c0e08fd102060de465880e909f2024404b87c31a9231ec6a5818905890b767e883ab03ce208c16e85a90e7e42fc6a7473fa122008c00486770a8633ec49c8ce906b62b042a4c5d92159150e33b8d631a2e35c47b8835b0a8635a216ec08b00c6079c41180cb0da21d9c3a19091004619dc2a4873f1a1a35146a48f7105ba352a411c3ab03ce4244011808b0012018c210882301961b443b38743112634346a283e31272352a449c6d30ec61ce436887670de6079c011808b0012018c49c84050d12004c86b4823a156079a39fc3ab03ce0afc848806f0046061c0048677020603a43e188230d16428a2a4c1e7057e426c1d5cfd10755111e24e8d3487c70e9c22343ab87c60eac0e18379093635221d5c3e303ce42441d580230116018c33b80cb0da21d9c3a185491a1a35246a28f710936352c6a782dd8bb2224c56082dd17f515260f390910756022c03180cb0daa1d7c3ab83e3004619dc39f8549154e0d6c5608ac70bb217ec55f85ad1ac6125c6af4aa79a2e126c68843e387c6070c69743e38756008c045806301960f8c36887670e862a9c6a78d45092e352c1d38892954f079c045806301961b443b386f30d9e1d9435b83e30842008c37e835b10870664001807c8dfb424468b84970d131b4c3b187392122339c68943e3875634bc045806301961b443b386f30d9e1d9435b83fd0a76128421080db004619dc342835b158e408c549819703321a2c6ae81a9020a000c08483b300f6328422c816d00ba0f8c0a646858daa1d7c3ab80230a9240b21d5c1e72122008c04580630cee127c24c849d06f202941becd491a22358c6af810d86b62b0456380cb0bb61a2436887670de604340cc4379838607146a740a58116018c06584990842029469741e79fa2079a10ac8430195079e0f38d4d03ce008c004837908fe0df484e8215092235ba1bec47f0cee0df48578d7109221234865868486fb11fc84e43798386079c045806306f20eac84e80cb0da61d8c39c8d6f06fa31bc1bc81e70756070c0458063213a032c36987630e7235bc1be853b0bfe41a21d5c0230cee193432280db01ce126c24f8497186a1c3c6818d670b6a16745f78abf17ea17641b585f715d22c2c5f882f705190de60e1808b00c6079c1bc909d01961b543af87571ade35b40e180230a910de60e181e70046022c031867701b6039c1d580cb0d9e1d9436186b70dfa35b46b7868b158e0d6c68a8379211e0a44146803919d6007c0178209052642f4117809f02da0c7409381a902963272228c35b1582043e56381990bb61a24086c10f021a18e21d5c0e70386079c0458063093212746b38d61074e032c36987630e720b3420641e788a20eac67c81e70046002433b8aa70aa242742a98d45217e19dc326864507fa108419a859d0b6a1cd45fa8bef0eca17dc3a584ba954f008c045849b093e125c6a48d451a9616741d390c91126287e39b89458ece1d0a1d5c3ab08a311fc2418487090242747c943ab83ce) (ReplayFast.packedGroup 6 0xf8c6b58d01097232e464d8211011a180235ac7971f591a967f28c848c030cdc0b7860114e91a2668c859d19e1165e68c8cf119521a2c19b8a748a3f03d423f80230346018c66d85972122400c7a38497088e032c36786d30eca1d8c3a587390a3d165e0118cdb084203d423f81a3198a16742cb8f47092e0eaa2cbc02300c60a9482c8c6c8757008c66d8cc50b3a0ff4322864d0b6a03d423f8063088e3364345884d01961b4c3b1873921d10b3601180090cee0b0c18782cd199e353404981a7004a1eec0118a5d199e19dc0498009034e044c649816f20ea018c23f8499093a352c6a483a707550b3684e80230c8a193c24f849d0b2e0b342dfc43919ad165e011849f088e127423f80db061e0b0c0318543011a032c36787650d6e16fa166c023093e127424c86450c9e0b3466a84398f2e13ea166c2cd0046127c223847f01c2036c18782c3001219dc21c8797034e00bc2cb859307c5165e328864506a2099221cc023093e111c23f80d501b60c3c161843907c6117422f84610b263344636860b00b20bd405c42cd8046127c223849908fe036c18782c3001219dc1668d01097233540468596859b008c24f844708fe0c3c16182cd07c51a1604981a7004a1eea2ebd043193916fe011800900c619dc6698797034e32dc0898c970b7b00ec2cdc16f00f1165e3cb81a7197204142cd43ab88420eac03d45959fb21ada2a3c023001219dc6678d0d094b024c25245438046002433b8cd3094a344225cc023001219dc66a8d13094b3ff40d34447838e072c65f879719b110e6047842100c60f8c06585930d9e182c3b2861521dd0f8e031808f0d6a43221bdccf91a8a19dc32686450b6a35242ce8bee8047008c187c0f51a790bbe0318f6c8047008c69e42dd962228ca162c6771ab5079e03183e2832f1a94683410d851e0a4c40c40a580c6032c36987630e121b3c3b287191f4e41841b790788047043401186770ca21914052847f0906121c240881f1f261c141bd81971ee213e46a58d01058a1c9a0cbc197090e120c2408f9308fe008c33b8d491abe025c22d90e10b2e0ecc1ad8d550846079a0cbc487090612047c9881f08fe008c33b86510c8a183c1649049032e3dc427c8d4b1a020b161ab8cb906b60cdc50e41978902120c2438f9308fe183c16490490c12008c33b8d4906b62b0c25285c51525062e33b88fa814b04340c580a9021a19e433d818b0c5602940118677058a065c848843905ba185c1be8ac30a860d6c67442dd8316065c848808b00c6008c052810d0cf219ec31582c50872070c06586d10ece1d0c38886f30d9e1d9435b81870cee0b720cbc2c5021a19e433d818b0c56029401182ef061e070c0e0819706f10c3e0c582c5021a19e433d862b014a008c0458063088e351467c84390c2e165404a8593103214f4149830e888f062c045806301961b3c3b28719058a043433c867b0c56008c33b84470c2e2ffc561836b05c5111e0c58023014a043433c867b0c560b141778d0709e617fc66044398cee35146a48d0d0c2e3dc434242dd9f26346485185d705ba2b0c255844086fb19dc30b868b17fd0bbe32686451aca16d42ca42c5821a19e433d818b0c56029401186771a3e34846958f711a4613ac694868b058a070c045806301961b5c3ac87610daa1d7c3ab86d10ece1d0c36787650d6e008c34585470c0e12bc25686d8858b2fec2fa8bfe831702940c582c5088e16a2162c10d058a0dec00482cf071a0cc40458063093e127467e8d63038a3fb406590471a210b16690849d21660dea0c5c0a50046022c0318677031642442d4849f093212741bc837c831702940c581c303820de46a4819789f232c20c5c0a505de10e4011808b00c619dc0c58d4919f23dc41728d4b1a1a032c10886d120c21d9c30986090de61d0c06c80d30c2a20641498297052a31ec6728057017202d422e81a9088a09fc0cb418b814a17cc011808b00c619dc06586d10ece1bcc0c5835b15822b1c0cc801109722afc2b682c48973169c8308cfc8317022c03180a505de032c36987630e1210e425c8d11031601c42d3841b084610641d88d0e89730b2417286130b2624da21cc0230116018c06d80e7093e12741bc8cfd1a92032c36786d30eca1d8c38c87090872164c305861510320b8c1498b11051a0cc47d38d10887333f4031902f126d0bbe2f9810d0046022c33b8d1f1a42070c7b8849d05ca348c8598d09212633cc1088ac1158e41842ed8abf058b198c2cf40a5821a008c33b864d0c8a19e433d83fd087218ac052878b1a8a16d42ca82ef19e616744d48bee814b043433c867b087218ac05284210046002403186770b7a424416284b906f235142a886170b2a154c62044b9887216f48488023021a12e22dec10d0cf219ec21c862b014a0ff4011808b00c6193432285b5066a032c0e18d450b2a347a19ac6d30ec61ce419a45958c2e0bba21cc0a50842008c33b8439059e183c30985bf0b7a2d4a21cc0a50b52002433b843903860de42a8855320b910e6210808b00c610e20c5c08b00c6032c36987630e121b443b386f30d9e1d9438c86b7004633c4686862500fa164c00180050c12066412a861506d20b8a052c10d004619dc33c867b03164244052878b0c560b142ca81c306f2351468684970c2e1a166a585d917ed1656011810d0316))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c10a81c7088e13ac65b4215858a02940cb810d0cee024c00481a702260ce43cb8457014a0b140cb810d0f2e19443228357042a0b9424690b485cb0dd40478677012600240d38113020a0ce43cb806301961b3c36987650ec61adc374872705ca0cd48398ca70b36322219ac08f00c6032c36987630e121b3c3b287190d860a4c01181a305be3e842fa8b110a7a096421d800504160cdc0518ca5055231aa172c0631956323436c8cf2842b19dc0498009034e044c08287970a3e0f8a086c02319b616fc6648cd519a63314047848d021a071c22384f91945043607980950046068c03180cb0da61d8c38484f319460cdc10a82550bea08240864197814a0b1401181a3032e42442df879706721bf42df8677012600240d38113020a1e5c1fe90510046068c03182e5011e032c36987630dd20c3c19a85d92086328219ac0632086322a187c60119810b960318d131972326c046816f1f89065e0528023059a0b9422383a9032e165a172c2c5014a0b3433b80930012069c0898105005e1e5c19c82e51f4a1ad416642e581ce0a4438742cd80463332052c2cd0b520b341d482c5059a0cd405280930f2e002419c8677034e044c1d282c9020a018c1728cf1194e3224680808d02de057c37286eb0eca1d7c35b86d5061e032a172c2cd0cee00241628335014a024c3cb8339034e0094089803105ca182480d833285cb0b3433b8009058a0cd405280930f2e0ce40d38113074a0b2408280630b260b94817808d04221c3483087590d7e1bb41878cb9066e058a187c481061d0e9630985a719fa0ea4199ccb70872325a172cc8b087232a2052c02319aa334c66284eb0046334c1728cc70422068c2ed808f199203cc0318677088e336480f853d0196418405286d30c121d8c30a870910323e9c13f866706662b1c28e8638866b0b342d482cd074a1e5c1d482c5067219dc0498009034e044c82a82c9066a115e6808cb9193610e619b816f1f790ea601180090cee3e94223433980123f9419c4335874e12240478677012600240d38113020a1e5c03180cb0d9e1b4436987650ece1d8c35b86a70dd21c2419a83a9194e410c64443a98cee024c00481a7022604143cb80630422005c01d8c87066e3e9a19ac677012600240d381130f2e322c654833519e10e96166802319aa16a416280231992002433b8fa50046331482a82c9198e0844244808f01e6068c0318677088e032c29e86cf0da6164c3b287630c121c643a587090c2a0b7c171825519ae09fc1b78421096e10ec563430f861e340c65e8c9d066b05bc35642cd893e0b343cb86450c9e26da166c023093e111c187849d08fe018c66a8cd719a6023c55742c58046068c00480630cee0b341628ccf14ba351404981a720ea00c40898c9302de0cd404685d91a963dc422d8d4908fe125c1878d4d1a9e10840e48a8a866b0b142a382bd1a190b1616680090cee19ec1d482c521220afc34285bf012e115c22d893d07490b161d48023001219dc19a82c5012e3dc422d8cd30062069a162c335059a0ea401181a3001219dc32886450872024c3cb81a70d0a0d5c0828113057a0b141f185490f2e344c65481c70a3d0f8e0318cc11a32341c0e383371f6a1c9a162c2bd0cee024c00481a7022604143cb80230346018c22383e30a3e41241628d011972326c108868b066e05bc515815d04fe1bac4ad875f05d61c2c53e85f504b5147e33b80930012069c08981050f2e008c0d18063011e12342ec8cf1191632a40b7833702ba1bac3af86d5019603b47f28c7287c7008c2238677012600240d38113020a1e5c0318d191ae21c9c04690af0dd61d7c36a83e3019510e6011800919a616fc03880950fad0cd61d4867700123e9432282cd0c9a0ff42da83a9004600240318677088e0cd421b809708b600c41cf83b31f0e334466d8cd91326107c248868b080e213439c87630da60c3c06543358c8a0ff432783350872150a1f1c0ed0d490cd616683fd20a2008c22383a90012018c328864501ea0f8c3cb868506ae0af428f808d066a032a1f1c0f507fa41440118cdb198a33542ce83e28d0b19dc34245bf80463fc21d4c26d0751150e0118cd68753008c1d48597088e039c06d82cd001219dc2a18cd70f2e069c017810502260a447f5830f0e1d165e07380db0046068c0048677186a125c66b8d67034e176401782911a29150e32283fd0752008c32785be8a3f191432683fd0b6a345c3448596875309b4011851f0752111c16687048753039c06d802303460ea427584970a8617646af470581ea11fc07380db0012018c33b87050f2e069c017810502260a4438784371ee2412467e8cb7192e023419b816f201d1c3e23f80230346018c387808d01961b4c3b186e90e4e17646808cb90db2326a393c0631982328436c8d068e1f11fc07380db00c601cc25c8cf11952023c19b80cb20264042382c0f508fe039c06d80230346018c33b8cd319b63dc47a38cd5211e0a94146808f198631b414980cb007a118483180a28a3f0b3428f826d032f039c06d86770012069c0178291022604143cb80230346194432283570d6a125c0cb86fd838e330465c86018bb232a20cbc0f508fe008c0d180630c021a2404680cb0da61d8c374819700c616746608ca10db30cdc7c7460187fa191432685b501ea11fc07380db00c6) (ReplayFast.packedGroup 6 0xa4c14882a5211e40e47b5821503ce0b146808cb91ace31fc19b810b01e2180a162c6050c8a19441ab903901160a9404a82bd052208241468293211e0b1408582e50a420bc416e42e59ada358c6768c83074e010c23080f101460b3600b90d10d8d0b1633d84790cee434c65e8c6b08c22a945c783731499085600481a718c5079e01780270ca219141a7817d02d5069e0048c65189e311c021846101e2043684b80a281371934322809b018e3fc40e181c106f2352c67c8d0d1a8a32c427c85d90b6a35241bd859d03222b62063c0c7199e181422340c78c0a0de204dd0030012031c0868ff1034e085405286510c8a0d5c1ad809b1a0232e46b580670422042c19b8a2b144a17ec48b825a81370d6c328864506ae19dc0f3810101360b14560830f0bb20cdc68342c586b6079c080809b09d6148486983371a09026e1ad86770f521eac50e8a25087a0c3c2ec843f0216341c10885ff02c61bac374875f0ec61abc38a86f5002e0a040c9803701360a4c0d480b51909085600480a50c8a043432685b5034e3fc432880c706ae0d6c10a8d01197235ac61d8337144508560d3810d1fe2194432280c706ae0d6c13b81e7801231446258cb518d1069e0868ff1018e00246298d0d19e232a4033810b066e058c375875f0e1609c466e820b04a9062e3458a60821b0b0c063871f0c8a193c30284fa818f342c063810d1fe1043e17680e8821b09dc00486770c9a19146288c5b18c631a41ad85d915821d4427c85b506763182063d09d199a127c69c8d41093a40e423f81031a16400c290810d0ece1b4439b87550196031c2a285531eaa10d482d40c78a42127481c847f0012319463083a7018e1512086c521093a11fc3a1810d021e35346a483a70882118422f8c7b1a8e0134218410f8de6148433b8450821b1c443798521001219dc6288c5b04220d6c0878286818f12c420240a584ee316a011c5211a8100260528fd10012008c16280a48013029401180092122031c1728fe51fba0b3401180a505ca1e2c00480c701260b2c0378fcb07120e340f880e9093e0d140868cab039234a2063c0a500460024165838d068a42440869009204a16fa011c0a5001219dc063809700461e5c0d3803108b6039c2fe4023818e025c0c5810d0182029401180090cee33146648215198e0b1c1c4838d05220e3c198803303ce116a10ac18b0046332466280c7014a02a408680c1014a0024167849907120e34307838f0662185417740c7818e062c05282150151065e3af86e0818f062c08680c1014a008c0048063198a332406380951f560b1c148829307120e341048fee818f008c66a810d0182029400485bf198e0b3c1c4838d071e0cc417780c70c2a1c34307860b0eb212742c9873d19ae4324669410d814a065c08682e5058b0ccc3c5410d832e062c052810d0151065e0528197058a3f4419c42cda042030a0cbc0a5032e0024165838900de018c33b82cd01263f2c0d39065020a07c4074847f066a032c046808f09710cd6052800905960e3419880630da61d8c3748335211a057219ac02314710b967e880a4832f02943288645032e0b143cb833906a6429a162c0f3014a008c4694215814a1e5c16785fc832f02940cb906b0f2e17f405241978316008c6648cd5198a065c2408cd6832f008c66a808f014a002403180cb1fda1b4c2df8cc70ec60b3c38489ab0719062e05280230012194432282c1071a1aa41a940a5804600240318677058a02946678d1f14ba024c3cb81a7067200c408281130316352c7b8845b08b23524073847f0932125c22e85471a8a353c04681c9074a032a0c5c023014a29746678677012600240d38113192605bc162833920ea068c047818b19f2424468685d91a8a065c7fc81c9204a353a0cbc47f091242cc6a4418b811e008c0528a5d199e19dc0498009034e044c649816f1f9606a4162833920ea1ab435c87670d8a35347f28c7b08c20282052c2c5004602940c590910666065c33b8f71012e008c00486450c9e08541728cd2842b19dc7b88097001219143278359042a0cd21d2c0630d9e1b4c3b287630e961ba41d285d719790e96210837d8c2e12da19ac02300c60cd21acc02300c61e5c19accc92006336c079849101961b3c36986d70eca1d8c3ac874b0e721d8419a8a691e950cd60118cdb0922332407986790cf6125c66b862b19b20d641be4333893216a20c5c0a50046062c0cbc447092e0ea20c5c2c50cee02947b88097086e008c00481970316334c67e80f30f2e069c0898332832f0b1405286771ee2025c00486450c9e065c172c797042b069c018845b092e13ea0cbc10d086e008c0318cdb199233144c9849101e6065c7a583b319a2107c3129005001e095a0cbc023092e0eac66b410d8cee3dc4011800900c612648708f4b00620ecc7c38cd11992334c801803f083e03cc03e86b70eca1b3c065848319ad029601181a3014a043484885bf0f2e1bf4052810d212216fc33b80930012069c08982c506721e5c0cb8063042a357c65c8c9b1a2600ec0b7808d1f8e032c85784eb1ad10856052810d212216fc33b80930012069c08982c506721e5c031808f042a032c828848b091a13ac6b842158046068c848830f00c61b3c3b286b7042a17642de8c8a842b1b3c3b286b700c616f4650410d832e02941628023021a)) (q (ReplayFast.packedGroup 6 0x1d943a046a78e561d6a352c72b0ea51a8e39587328d131d643b046858eb21c0a2edc7670bb518963b3872e8c0b1d9c37f40178d62005a300c6af002d17fe35580168bb71a9c00b45d78d46005a2dfc35b03860dda2dec0671f4d16a608580651fd1166e04a8f7685130254144459780b63dca229c09708a502f604880bc8173024405c432d8cc20cb222ac09708a9116604b845884cb01bc1324291812a0a42145c09505150a3604a828c851f025414745338cee14ca29ac6770a6914de33b85368a6319dc298441980e210620b5c06d02d502160358084816f024405b40b5812202d205dc0910175164632e859089cb197c272432b8cc20caa197c661065d15260498f348343024c0d0419f8126067a0d2c093034914e633b85388a8f025483d454380121aca218c0530861148e0378f308a3f0024633451d8012319225cc00918c5116e0048c6088a3002462f443f801231521ffc00918a50ea60048c4a86f70024623436d8012313219ac00918b5032e0658efa850b259414141238bd61a0a065c37b075210fc7718ec902ea073c036808d0196382c7318d8b1b8e00ec033821101e60a5c14187130e221c5c3b187670eb21aec384871b0d96111c7d382db013e05b4091836d02d600c41ff40cb811a05d40e7806d03860d6c1428211050e1c4c3b180cb02d605b422840cb811a0d6c10882870e221d9c36887130ec61c2435d86ab00ce070c018810506760cd407980cb205e11fc2c9845b035600ec00b807d0806106c20c8dfe88b7164c23f8dbb0072005c03e84030836106471943359b0a06ac6bd4285811a374470a8297021206ac1428335032505d60e7806d02ea3f0221fcee31d9202341d4837b1d52084421f816d02ea11443b18713050e115e1ad8e6c88a31aec6d08e27088f03cc356443f8422073c036816b003a0414088843d1cd90ffe1088067011a1c4c38887630ece1aac35d87090da2005c03e902f01960ffc20d859308fe1064739443d81f602441ad833b035202dc05a81ff03fa17bc34f86830cc2197c64c886b137d0f8e07d8091016e02d41d5c1ff075607f21d4cee306f60ea41f18ec8887317bc15a43e380da05e40e7816b020a08441f181a91cda0cee04681c306b60cec0c943e39eba3d541ecc69f07390ea674b8e6303860d6c046806d039e05e40b5802f00560074082811b022238541d48dd101de0a5c02081ab1fe60a121d4c06d02f203fc0428cff07523d747aa905f016e0eae34f8f368753106c07f808d19fe06a40c986f50dee1d8c3af87310e2a0a1c1428015000a08341498e770172117419582510afa0f941ec8eb286f73bec754837b1d910e962f7847486f739b4108808d06b60a1c38987630e12019c16e8fa686f3022c0d481bb0326042470343598ac61a0a1abc1d30abe07fa19dc335050d0ce62a884cd0a6d0cd683786f686671d6439442e580ce070c8618fa70e121d8c39242dd9d52069e19b8e4a83471cac3a4418b8d8604363b286f0804734e46978023039a3f2c0da8fe5011e061c32886450f2e0d440d1867905f20e740c582dd087a10ec0d39091195e01940e382e504d226946718c9118f2011c077810c85cb0be468e41a78046061c32886450f2e0d440d1867905f20e740e68fe50cf60b9423c81a6861f0224077829b0086027a0c5c08f039a3f2c0da81a91fca1e5c0048c55189626cc6238c4900ca071c020830f013e1b143b386d103163192187c00905260a5c1ba8c5285f309dc0f341a7834e0b72172c2e5195d069e21d81a685cb0cdc67b41a7834e28ba011c02304de079a162c1cf01d1079e0048c58814b4134143409b812a3ce2011cccd1a5e34e4052809b0cf219ec011862b0a76070c04586510c8a0b146a28d1d069e079c17287cb19ee34f421d806701ee185c0c586cf0eca1d2c2ab8f5885cb0b945468b2d06e628ea172c6171a79069e0d3836b14a10b1633c839c854b032c30b8f9c8503148c31c4257893616d2011cd390136008a10ac06704ad029605282151a71029605282c920ad085633d809b014a0254164828d0522085c15d80fb004e03a424f80238046079a063c1790b8a0212052c0a501ca038c82a40a59a7233dc04d80a50cee031c24f8fa48317120481f40c780ce070c063818b06b6084410a8d6d090203fc0458d2901ee032c36887670de61c44140829320be3ffc0d48c9f0212064a0c5c2151a2d031e33b867b056e11e4063835b054a062c6938d6d052e14844b042a59906085629081e78ca2191433c834f073a0b720c5c67708c2257c55282970a4234a2063c6770ca219146398d171a2a14842308aa5171e0dcc1a78a4c814b070c045800918a231946298c5500ce03dc240835b0422032c36887670de61c441408293052e0a546238c4f0122015c7ff80fb189202d408481a90325026e052809b03a6194432280c706ae079c13b80090cee31446258c690ea2319c19b818a83cf26bc04d41a78cee289450e843b1431029600480a4818f073c04dcccd0012029404580c70136025415e828d05260a9484781c304ee0024631800918d212346288067034d031e04d8095057a0a4400486450c9e085424f849d018e079c62640c78136085424e849f012a0af414880090c8a193c0638c5b03cf079c27d4215812a0af4148802705f2183a063c08b018e026c04a82bd051a) (q (ReplayFast.packedGroup 6 0x2da382c54d099a14c236cc1d50232067a27cc5ef08f510f606a80d30c1d100608e819e86f3071c19b815c86ef13342a585308677044c0e681b5033d063e078804508ca028a0c4c295041a1c92052cec908020292065c1cf072e0812052ce6d01960624754878b031e3f4405242ad8af61962052c103055a02940df81cf03a60ddc77d40a582da07f40d48efb0422019c0e180a50676042c78887051c96121427c8f1286ef0844033835b014a0a1c389903b0eb61d72156c2110db23bea0d3cfff0376015415782ad0eae197c1fc418f9fa2084477d818f1df6040c004816d034e0ddc071837886ef05b40048efb034e084408181fd03521d9a0d3c21106b60a1c38a90a903860e3c1bb8331034e389c0e7816b0212007421e43798422019c0b6835b03860294143847f0e261c5481d8ff70eb60de40e781d30ebb39542428e5686f302440fe80e900da0de23adc3370b791c1677d8f111e12120c05246d986b61b643ae456f877a0eec32c44c1811a3f52052c08d06b60292201c337020e16f47df815c85bb0b7477d4189831210063c580f51e210fe61cd86828313062476443c786220ca21d7c42b010906260658fd103110d7621384188313062473643558072108c232807b067b4224050418f86aa37b20c4c78b1d520844046806701961d8c0ab835d03860cf46fa803900f21adc35c8fe120562e6c7db85bd050e0a0c1988189031e0a640ba80a10bae3a2c717845d073e04c426b83c71e3e017c2c783f8867b070c10887051ffe38bc01d833d00f10d760658ea90f161d8c108808d00ce0d74200828706b637d401c80790d6e1ae47f086ab17363edc2de884f06620ebc0ba8e2e875f04341d74401811a019c3898963132240ec84a80790102213c23f803f0072106c20085931bf61cbc6ff435d81963aa43c584031df50cf635b8fe1205616f442782870cce0d7419e440384220234033835b0eb60a1c0d4871312c60b5c4c8903b212a42f403c8081109e11fc01f841b0802164c747872f1d210ebe08481ab0bae065405081310ade100c26083c7075d0d561aa8e268ec708443b18e5106b61d6c14381a90e26264485e80791c7a00e43d447638ec63ef419b8efa8f530b5c6df470585260ab43828e8a8f17032c13b8da08ecf0cec0848e268ecb0bc483342c580da0b123b1c1c3038239423b0c5670b051d7e076803900f11d761c785bf066205d416e475b8eb61adc03c8003000a0cea3adc35b021a40ac3ac8011050d1d661ad81c303251d260ee87488eaf05340aa811506511d561d084048197032c771475380be0fca065c0cb1d911d4637f83f68e97127c1f1434986920d0432c4749859e3d6a3a3c09f025e1ab436340cb819639b23a1c43501091c3e387812e8e831194050473f8bd611e2158c2b10d051cf61d883f28e6b00cc1fa471786160d82387cffb0db51c0e35590ee89ef04dc11b803487c70b3c30840cb81961c3c75480f304223c446f6829700720a0c3928713214a2644365807d09561ad2142c4f70b55032e38780f31d52084404680cb03a203ec1f1816d0e063ffc0dd829303fa0e3c142470382da03ec0e880f300120844033808d06ce389c0b78e4b1a6e1c0c74180570e2e08142a9855f0ac63c447898683038a121415886fd0d5602e439a8f028e2f074402b80fb011a0e3c1cc82850d060a4c05c85eb0e2e0d241a0832b09d21ce67af82508e6b1d2c22e86ce8e67264403e4731893a1cbe1d8841887c70f8c0c0873500ae1ccc07d82111c4e0424223803b0d6e1ae48158fb705060a1c14980b503521cba1f1c1d107c61cd238bc16b0e2e17ac2c7847487c7015c3998009042234dc36f83e31c4e06a439847359d061cce07982950e091cc6084844700761adc35c902b1f6e0a1c397d00d025d1c0e1c987028e1f1c3c07b8f108e57076c394c11102d51c9e0e0810b02bd1c963ae82828e1f1c3c6d04723859e0e2238fc3b1084e0fda388c1c102bd1c3e38782950e211c5e017811b06560942387c0cb0e1e3aa2388c2751d051c3e108808d050a0d9c1c9470d8b1e0fda385c99100f11c261d883f68e0b083401e828321b201e2381c08d052a083414247019f7601e237fc3b7076a196237ec057056211cc05c46f7838a1aaa379c2cf07151bc67fd815e86ab06ac1aa46eb81de010c14d86d488cf0f3c25584668dd303bc021820b053609543838fe117361c6404f82db03520e3c7ae46e58e163d8c0b146e1a07616f236fc05503760f8a36cc28712c61c8a22bc671069d0d56084833a869b0d34325835481973b24754802301960cc410885bd0e0e258c14384571df51b5e08581628dab022480c453d80ce14f22d5c0710b551b4e03490048da3023484340c780da031a367c0f521711b1629d90b68d77022484546b581122502359c0090ea101f6031807c80f3018c03c407f80c601fa03dc06300f5064e045819284ab019c12a40a38112028a053c089014d0a0e0468282832b022c0ca419981160662203c069080d027e044809e8887023c221440580d21012206c0690819102e034840a84b7019c12d425980ce09620b1c06502c5057e032815e82c301940b0415d80ca0572220c08f0881111604784448143022405046b1895a119a143c08d050d17fe3b185fe8d5f1d8c38046ad8ec61b7a355c7652161175e3b285d68d53) (ReplayFast.packedGroup 6 0x172c01480190a160fdc66f8ce58aae1fba66fc07119bb10842118f0099af06442858cd719ba01bc014801919723a9266ec0f502da0374067807100de01b4211803f1c7e3a9c0b784830742384c20281ff03761cdc0d48dcf17361d0266cc6b71fb2101266bc06f00d636423b1c7630141334601480190b1a0fda667c5ed0d051dd609584de8ee71dcc2578774997f19ac65f4ccda1820b7a65ec6630bf21a320c8ccbd0a16064478b4aa78dca096a0c8c0e101ba154428d850102da033c038806d005200640ff81a9199a38a40dd81b50b960fdc6678f0b1c9a37bc7378f05007203b408581c1083e06543f48ff7154e0642667c06b1b453336036806b1b4633260b78e4c997b143c65e4cc38032009c2f585ef04a133067fa8078936f26dc1944cbf80de01b41888352997b15543b94cb98b960fda65bc6bd0e761084202800700f51b4e3698214831703c40e281ab0a421d040c586a8996b082c10a4cb1896a1cce399874e809b013407c8084995f3d8420c4cab893a1062653c0d501a6184a37cc3b308a51b4608183970d93157c10146a9821206ac0ca419381de412a001c35b052e1b240c9800300221aa2364c6f91fee429436486d1000a027a0ccc52103311b5e0e086d6994b03ec0db80b49947133c1e086589943112c3824c9f816617bc23c4c9d898a326e338865899330f4464bc5690afd324e2668531144a13ea646c3cf0afd322e29286330bb932266a282cf0c15321e2b3857e990b0c5409d832c8a4b14fc2924c838bea32062b685dc98fb17bc05982b698f70dbc1c94c79873a0b4c30d4c759e0e369c20f8f0e98a33644752841f1d4d1f3e74a8ea90bb23aba3e2c7c50ef5092e04880950bda092c15c47c58122025417887bf847e0aca3c3c23f065d1e0632b83288ef71dec3ea877b0a0e173c3c387cf0f8a174c3df84af012202546f78ecb052e0a6477282731d091dee628850718a207d43bd80db01b2035c04a87930f0231d462f885d071a218c3078c6710a931d6404809d18ea09fc42a4c75812202546ea4c5198a21e4c3bd885510c631c61858c6d86e62fd2635c29b1ba931a625f83cd09b1314662880d7019a31aa628c6990cb631440488093037a1a0c6368c6898df12ac30c4c6d81b2035c313838d073931a634c8c510cb61a0c04b80910b9617c43d784e308ed312604b80930a691ee625786188f6312b42aa47af812e02443d7842f08ed1ebe04b8091005a006c39f83f708ed1cfe04b80910e7d1dee3dc8c690ef631243d8477b8a0231b43bd87af0122024c0de812117f531b606b80cd035231ae28781fe98d3141c3dc4c6786e62132632c3d30afd318e2f2868298c3035c06681fe98bf179c62c4c5b824e0c82344c3030641181e303868914f1316604b809108f1314606c80d7012e0e340114bff812e024c5ff4c3b897e04ac26d4bff898e14da40ecc5118762ffc01580d702d63164287878106160d840c6881d012e024c266853910c614ec7bc4c598056035c0b5850f0f7131465ff802b01ae05ac2878c5098ab17a415b4c5384fe0d92628c7b906e6218a627c5710cb1313613f85de989715a42c045d78422175a293c53f0a4d312604b8093188f133429b4c418cc21a0a61dc091012605d40de4c358122024c0de4bff8056035c0b5850f0fa92fee25f84da97ef17ec7c54bf584fe0d7a112c223044a19625f7c0670416175a1aec3b106b92e3e24683a70b3a1032596c8fb15c92c460a0832e95d3040c56cc1d101d12b1e0818ac183a603a255fce290846388a557c05101092aa62b48582954f0f4c1e687f0954b170c20c41898bb20622546c03908c20282545c52108811aa614b86a894fb016c0a849278d86027a354c09f124e41fa143c5d90885064636480a0801712342ec80f108c20284361902b0d52110c222800b002a1eec0c882868e171c2c3634a69a112027a530c095058e03a252ec0f300f12946160838a949b04741c34a3b80ca3f1251cc20d053241fa519c0ff030a0212517c5770cde1962141c20d052a0a0a512c495144928ae27e850507e5213613f85f71da9212e2b38580908f04f41954845847e0ca2413c6990d050556089819e829f055400e814e902f17dc34747d78fae205c4228827109a023c0458528908b141c42547d78cee212c32d88450fae211a422c84d011e02344b288448faf1a543eb8682944b0ee420c4a1d8cee1a0a1fdc6950d050fc61f8802107f5286602c847107660fca4dfc303063d26de32a85909367131c272436386d60d8a4d7c3e909c926ae33884fa86a319c41a849a9848e0cba4d2c69b0d05268e1f48590932719c40b2835092cb17dc2f045298a7e14a24b1c08b011e1f0a4b0c63706c9257e163838892831974091493d8d3a1a0a49cc14509c924de2ba85730069245e263853091f7133429948d3828e0cb2449c2d5053d21ae09681b0909f197c3414843842e0a2a40fc08f0112207a419c08f011a1f2a411c2f10739207e2568468835f022c04481ae8faf023c04685e5106621143e5c5690bc51f0e25f852a8c7b0b1c31e47bb811e123435547ab8122437a3d4c059016d1e2e204903515c91d9e3c581c10ecd1e2e3c58e37039239c23c5c1c70386072c71c4767838a070c729476397361cda3aec0f501da03cc6f1475b880e1c962ca807c8e2b3fec3614713809a)))) (q (q (ReplayFast.packedGroup 6 0x9420d86a700da361c0838da3088e120c20e8d9d08b607241ac86e71f6e01bc6c880610a3e1b446c7820b0bb60e9c6d084711aee03c451d451f80d601b46c3810701ba033c26b8131035213f428181fe840f01ac012841b0d4e01b46c381071b46111c241841d1b3a116c0e4815b1b2e0d643738fb718ae079c06e80cf005200641f983f509ae16342c783f91b1e011c09881a9040e14540fe400186b21b9c7db802500d6111c6d1841d1b3a1a9c0368d87020e106c0448001032235dc22e8cfc82b701ac0368d870052006407b8a3b02b6064422e83f288b700943da4359804a01ac2238da30d4e01b46c38107094636942af851f106d0a8e02382731b1d04ce044806f00d6364406f8061004e2e6c2ed8cf90416364c6c7828b05260a8c05180ef1b2d009601280f3088e10847728447084201ac0f38d3b0266189c31486828267106c038844708421c4401280ed1bde1a9c0368e4d020e01bc7558d3b007601ac0f380df019e09cc742820b026611cc1fc82ff01660d641034133819e00a400c83f5017233f42be82930dc61a1411840258d4e00ec03c86b908b604cc3538447084201b4726810708363edc5cd803b01ba00a4012801919860fcc67e84d71bde04c467981a917dd330e06e802508ba11c46f780a1035206ac5f7c19f1cdd04ce3538447084201b4726810700de3aac35c8fb70d6e00ec20d806100520064788808f074e2fbc67c8e851d961b442c784d707ea04c409981a9063a33ec661847890b33c6c78985d91d991dae083815e894707240af445b888e1084386444780e221642238cdd1e15111e353806d00e2392442c816f00763c2c07a8cef10b21a9c03680711c9205bc083841b1e1603d4223855f1e1a0724242876b0ac634cc035845b09463b841cb875b0d05128e038806f00d6018401382d31a09111e42c80710d4e01b4724816f1e1603d4083806f1d4e01ac030802709463c340e484850ed6340c77084470d6e3416355808d01123b1c6f5827905520a22681c8590d4e01b40388e4902de041c78580f509463c340e484850ed603740678397040606a40af885900e2106c353803b00da39240b78f0b01ea041c3738f631f6e1af409890bd09ae1b44740476b80da01c4724806f1d4e01841a68ef9066e1dac80744a380e23c2c29d8159094620b267ec0cf0052006405b83f3035233f2680c0dd019e00640fe81ff016e11cc7a1415d8392057267fc2d507291d6e06f80cf005200643ad82ff0bde17b41fa4cfd89ae04c267dc0cf00320aa405a4cf9811a08442ed4cf3808206ac098418b8092062a678c65309c91fa641285188d4f1a9c3f486ee9973022403080ef19723e82377c07100d6367c6ce841d1b451a9e37784230fd21a9a677c6b700f133b614d80a28ddf33b43f480711e011a9e03887108a8b151435386ee99db108420f87e91e0933ae86a86a70a8933a6105825499cf17e42cf4ce58bf20dbc7c547e980e201ac3f484e3101f35fc4078e248fd301ac0f3841b19ca1fa47144ce599ca106c03581e708421fa46bf4ce580d6079c20d80711c4a1fa60c087e90ac619d428c4cdf8cae192c27d4cd784560c9265fc5e90d0532e606f806b004e0a4c1458cb91ae60a546ba4cb9852e0a6c6c647e989c61fa23dac06b1b4a157c3da47e98fd2138c66849af9b6a118c6be485980d601c46cf47b58f6a20de0ac882c904b1314272480f884238a2406c5bb07ed1ed62a987b48fd3009400c8c4102a11ed625185548e233c2c386c41f1e091b4601480190e19128e20d815900e201ac28f8d9f19ba128c71284e31ea5128e038851f00d6367c66e8f0d00da39240378ea7094612a425884af01ba05bc08387b50d6e1ae435f8ffb1736402c1bc8ef90fd237ac40686d1036e1c44735480d80da01c472480cf00c2006477082df052602e405a84711e12023c35581c1036e39aa3f4c06b00e2367c01d80dd004e028435a81a905260a243688ec7052e3b823dac06b00e2367c01d806d1c9205bc03c47b38e1602823d2c4c5135d1dce29685508edb17bc059847c8a3f12bc28f815910b114f6105853c8a3f106c210841d0a3e1a740358d9d01ba033c3b685030409147e20e842100d6147c6ce4771874e11023b7c4bf09b11db601480190ed9147e01480190836147c3b6c5c907ed147e20d875b0cbe1a0c07080dd00d619dc2a8851e8ed31e443d2822b10751d6e01480190bce16341fa419180d60224047876f1aee11c46d0415b9476140c3b4415983220564280841b00e201ac014801902b6367c65c8cdc82b7106c03580290032108420e815a896733746cf43cb8f6a1eca0acc1590ba60f2a0acc159094f0374067816d04090f5600a80050eb50f2e287877082b306440ac850f0ba6173c3b9877082b732e46ce41598d32064432d807100de01b40358025003205b40ac8cbf069a3e4428081510a1633943418cd102b6094c1e5841d1b3d0f2e0358d9c84a7108c0b78e4682b701c40ad8421084638c20adc07100d6360c20e8d8082b3140403580290032335c2e58cdf0ba60fdc0ac87ef101a0f5441241598ba600a400c81910b960fdc036806b00c2170c407876d0f5a1fa43f887f50b9e094c3fe84b3094e361c6ce815b02b20f2a407c4af0b9e01ac40783d5106d1ed625787b487ab0f446ce43cb87aa0f2c7e94cdf8322) (ReplayFast.packedGroup 6 0x116270ac16b09f5382e29f86909c0f08ac6c14de3933a357c5334dbb8cde15e432c4db58d12299a6cac05501fa02d26c6c3eb08f9360e1918d830b05362e09381ac9b0b19b432c4d83878a04842724d8180be35f602d84e4998717a46614d7587a60f4459b4d7380be0fda6b8c5fb0cc61a320d9c09d036535be07d80b4912304a44484d6d85fa0e726b5c9e917a6262c6b08bc49ad319bc1a94d6781c607f26b2c5cf1421358e02b80bc9ac308ac6254d5f845626fa235c3d30f9611ac14c86a6989f19b46274d5d8ada17ec2ee47ad80021eb26adc057016d356611382d3056935562b48c649aa30f042bd4d4f893218aa6a6c4a90ab9352e1dc849508a9352612182b48ff7025c01a814b0ff5351e072838a9a8b089c2c2493987d624e26a0c65f143934e600088008fb700043ed4d3781ca05aa69ac02f00620a440738ae49a1b038c0728d0c9a57061c36e4d29806200840a84d278bf62f9234bc65b0d2e1a0a691c4cf0069348616983949a3f0bd415d4d1d8cca0dbc3474d158cda16d2688c12d0619343e24c82c91a1b0a440198ae49a130d9c3474d078932183a5f7c2f117dd340e6818bd09a0b2afc6bf4d038bf22f225b6c5f70bf62db2607c5f70bf6303a680c5f70bf62f2a438c12d025621c2504c5f70bf6282267ec4d10cb1149625f852499f713440b389aa8e0703dc38143fb8cb60fea293c4bf0a4d116e24c845a99f3009c06f8290904f196c4134cf381c60812677c5f5179d33b61b58ad499cf0bc415d4cdb8c522dca669c12d0d1133461268590999318d41904cc7928604b45eb4cc58bf23e2a661c2f708b532fe1f6847c997304b41904867825604b44334cb7825a0c92658c2430b2132761e88aa899173f6c15d4bffa01a2b8a5f7c24305752ba609684de8fff00043ff4a69895e157252ec1cd040524f60e680e88c6f136c31b832090a30b24307483981ea32c227bc24509ed13060e184c08dab03bc36a48378cc6339a41ac0f5196d1ebe5ff87ae832702240c94807879e321a201c1c708050bbe07982ee8197040c0654805808633b23d0c5f7191506660e281988f3f197c64e474181e21d023c6c2c115d10d560788354818f03fc06346c582ae1b1235dc0390d751106240844086b307641ac46b581da1ad23b9c08b0cee023c66a8f7119a602346639091198a438466d864d0c8a1e7a070c677034a00c47e480e515ca075c011402981be01b4014867701c22b9403785fd00451c6e09e8f7c8e273b6c76c841f1b291c4602b825088d31c4423487130e3611743b987a10f19200e2048455098e1fee1d984e48f431c4423487a087ab16741ea47a18f421c4a3b9c7730e27022404688510e26179415088348f6b022c04686dc8f47127c16480e88f43023c04685c10fae15b42f1479f8b3a16d43eb478d8be2023c04685e30ada16ec3eb47738bda17a441988388e2721442f4878c88d31c44234871b0e26207c41447138e2211a438d87130a0a1fea234c71b08d2023c046883312ca1e542f6884088d3023c04685e1011e0224046829f0c2e11a238dc08f011a1c6c2f285eb0eb72014403896510151c6e38d88030bce20e441a808f011a2594420471b8ee61d6c2f7871a8ee7023404482a184560a823adc8330f191c6e41988048e27023c04484ab08d11c4638887a30bca1e84419879e8e231e8438887d7106616ec3cf47118f42023c64146fd8cae0d4a369c2c90c190f561ea86d28ddf127c371c1dd0aa11b4602d81528d4f0f4c55446858c522dc42fa8b768c5317e42fb8b6a8c172f341e98b9c886700e421940f981f21c4a304c4c70a65166e0ec81548a3f196437f84a78af200d222dc69d0c5511061d1845f0881111e2d38caa843b08742cd443381da29a403c411f823e14bc1c343cb844a0a421acc4970ee50d2e34d8cbe859b00ec52e42a3812e01b41a58343043e19641e0803484671824073860a840f082c12a82330c0a1c1a0c8c0590169056e1d08483031e1b1c82084048267014c219808480c3167410a40498cbe196c28c4025836e02da00cc6410c7613ea000c6a7000201ac223806d0032361c2108cc880331a9c000816f0dde01ac00086a702de315c0f3841b00de368c0998019094e158c341875b04f10066037806b00021a9c0b78d910836368c0998d8f04160124014801902b601841fa858d0049056e1c7806b00021a9c0b7841b03ce05b462b8da30266111c241855f03ea369468081c91aee056c1fc8cb91b2d056e27e8cd080c30004353816f08ba0644083816d088e0374067806b00c207fc0d4802508e611bc6bb8da101e202841d382cc804b0004353806b02de315c0f380248267000420d86d1026613f425341338032106c01480010d4e05bc2c783f508ba01ac0ad8d7701e2111c024810701be009c1c782070bde11bc1458da104e6364c1d381331b2e0a5c38d82da840f01ac00086a702de315c0f38f43004b24f4037806b00021a9c0b78d9118ae079c0368683073200920adc06f00d60004353816f1b22315c0b681e701ba033c036815a809301bc03580010d4e05bc6c88c5702da079c06e80cf00da010402480471aee36746c7815b8dfa1a0c6d18563040a0e6434e8025869a366c19b83ca8003111c353841b00da01ac0128d87020e368c20e84831b3a116c0e4815b1b2e0a8c103800100d6)) (q (ReplayFast.packedGroup 6 0x3d40798d24a22f041c0b045958b2a427288ac22b10951d8e078909d08c21d8a889c26504f144460e3876aa0f703d483d510f926604b45dd510d8cba197c384510b911e08ac47a492b925604ac48951098256240a883c8fd0256282a152c0f70549441633283730d1d440e16990928b3714dc2cd85308e6b007c39a510180aa02f287fc0ff03fd404e8098034a0df127c8374307860e0c8287ccf590766008a592c5f70bbd15ae24f90f887930a6c00a80070e0e2e6c3028805046215ac1e4857e9527044c08b8532951311341e14a37964a2a241b98a3687ab12441ea4a9184fe2a4421d8a92a1fb03b403e50fb85920a4287cc2cf0c1d43de32f8f42a1eb00bc0a550f38072027a877c10b032943b6112828aa1d70a5c16d50e9844a0a22873d0c105b5439601c807aa1c7027443e50e1833e436e00e90daa1bf07640cf50dd811a022c6e050db80620fd286cc03300620c6c37f4fa1811a0a547d050d79d4e0cdc77c50d58ba60132869c0ff039e0812868c1cf1ce5433e07f82049e030ecc78050cd8cfe0ad2865c04d04f143262f482b4999b03cc666807ca18f120425b50c580be0942861d00f006a04d419550bf828e3df285dc6530a6614dc1e08f00a173125c22950b78b9617c2846c81706ce423285ac247078d31e61b38c78a16703dc2428fa0a12715a48498580a16319dc62050af80be40da856c1cd033d42ae07b837ca1530e8c02586009f9b07447e650a780c64312851c1c90ed5427624483a708090e661cc8682a13703cc03e482d860a0d823f7c7ef1059426632a864706a542566c8859d1b3d1fbe000850b0fdd424e7b9822704f60ad2846c2d30739422e2f68cf10b21421e20485e70f1520d62418834a0ff02cc27c49a38bd6268a402c0ef100940f62ce8b8f207a096283dc423007e01ea7bac05d1eea053283cc04f010941d618a832aa0e712fc09484daa0df0b0c56342e985760ae41748290a0d3038c072860e88f7024404b847aa0cb024c04b8536a0c7289423a506182ce0d4a82fc48b0a421dc2809d0052025417632b8350800703bc00149bb86d626ea82dc1dd0711416629885370e0a07640744c8587de321282bc1d112bd04fe61a813f1d1533ce0698cf2a0ab07341c3505180ba054253fca7f165d413626783c2a09310cc6cd4f4d8ce23d32175c2b905760bac1484f3f849e3cfa21fc27f0db90a7613f829c86f7152c47d40c3887e030c1bd504787d211f2822c2950721410e1f084c909c933f63368cfc9d8b074480d820498d73b146358e78a06f025c81b503f8a7623ea7f1c19d1fc5326e2668c9a87ff0ce429a40c39f56030c14b83fe8e8301143a05039842e0a3a08cc1d5023205aa81bc3b3006940d622c857307661642634cc6917b540ce17b82ba98d32df45d28c69180140c61638290a05f40644a84fc3806600bc33b83871f8603947accf4b00450d6e1ad8f58a05b0b3c309449b8936106280bd017136929fe575836914fd409e1b58392a04b0c4464d4d999b323bbc20f8ef2a0473c0429b5021833614ca6a7cd4f08113cfe79f900f20413fbe33790050cb128f67f78a3ca04304dc1954a1786d6285a80fc03b00f540761d8900ea037034c0688388a033270413f8a10a02f310c13f8aeaa02719c467e5011826e00d2807c313062a00d2642c3e11909401618b9004a01314c41c3500789ea13a432c5005863200d2642c1471909400e0e98e72947b2a3c1b98a3c9ffb0dac3484c85990a0cb418980349ff32b8c2fd8adc9feb051c1974ff38ce2134418c86589fe31a4c7c58bf30a7e3042541c13d065d28c6541837314613fbe1b7836b14513fb60b489aa86bf0dac1af4ba396f612a45d14feb822a045c32c4fe981aa03941024fe586d633127f1c4d50a6527764ee84a913a93f6e13983289f9700ac7e54fd584ba0d4a741ce791d0e17647414fd39f5a0ca27dfc3d31f7d3f2e00d815118693f1e4d8822b14253f161e885849f8309ac1a94fbf87a22cea60ec5f518393ef62b685de9eb3042484c4d379eb234da7dac66d0cb2129e2bb84a69f330f742724d6d8d3a35b218fc22b064a0c7c09086351f3213927d6c237048a00d27d3c22706513e163388f849f4b179c23e4fa3899e28ba7cfc6651c153cd681884b4983b312c30d82951ee52ce61e983d11671303e6078f35183911ae21d846a9f3b12b42ae4bab825618da59fcbab0bee1ee42e98b3e9f37174c5764f99878a160a7cac5f71ee53e4e2f383fa9f2308ac7c7c31f0c6a16027bbc4af0aa93dce2b485de9edb0f443b74f6b82561a227aec5f10d053d6e02a81509eb3125c2044f4d899e19627a3c4ad09522d1a79dccbf1e7301640de4f358bea304a798c12b06413c6e09583249e270b542fb861a9d1f352c29b4a67982e306c5338e8f183d3c0624b84549df712b471e4ee388c2187276cc12b117932fe0de80fb01712e4e5c983cd16bd02be2f580af197d3b362e486a09d6715d411c85909d2f12b425789cc9d2315b42fa85de9d1f17dc332868c9d17033406b82049cef12ac2364d379ee2102469b84fa9ce706f407d82049ce30af41454e57878600d272ac3b308a9394e21d87a09ca312b430c4e4b88763572723c2331e3138f62fb8618990710dc6414e398c6a0c7a71bc5f70bba18b43474e338bf2186a718c5f91c5f0b5430d4e278766) (q (ReplayFast.packedGroup 6 0xf44643519f83b23f22550ca17154124b61d08cd8922b0634800487190e22454496812713d53f9e015814a99d7063438b490d81b24014486471f80be163c38f448b811614842458cea846b08d41208034921b19c47f3890e910f2434466812d110d362e0c68d8aa33b4674495c92b0252049c4f4519d91ae21bc096888ea2ab45544814f31860a3cc2513c30d0d12289a8cdcc11182e35c460f519984da424415942f385ce0bcc89d4a3589de1b6447d4a21944228d2416c36b1059465e32586430ca2195c1e5516986e63de26c2c65f1b09449e2269126a1d703bc87550ab890e42aa001c1c300051dc624487709a831a746a04aa789062a9a1d7c183075d030e7ee80c2a1cb03b487250c985ee432287ec03921f9434e0bc90d290a3126442850338bd240ca8b3c1bb22cd43760da91689f53022486e41d583aa3ea20adc41d02b54166266905885d717a417550258cc2409264dc677193536ee18b8dba88b7179c22d519587620eec27245458a8a1daa8c5c0fb0f51009607d80249ef7139c2d54d6580b63dea530c059076611c41fa4a1183ae298237ec2c91085192632486fc8c0f072c3458606896712cc7854a0f9a96245a4fdc5e9109d13661e884d90c6615fa4e9ca110ba6274c8c589fb1aca29a450751938852111a631c65d18c5464610b90faa31f17bc427518d8ae2268a8c5c5071421333e32e8ccea31317a47a15187830e0dea40cc5ed05e23522302c69d10310f261e48c390bf630fa1e4c5f70bf230da117cc3d188a17d462140438416019c14d804301121c1c1e48b9b0c0a176c1878125045d0d160ed83450e51461622b816aa043153c81051838d3e31028c0c5f90c3145c62719170a26301748984e33820608124b9d0410ea925564aa85011292048431b897292ab173c4bc895512d60f1c19483130d32170c71982d3073a05fc8bfc279059609924aac3c712aa25748bec369072545ee33a8682a2f317e434951778ace3192719c5d30b8625dc719897c956b170c55a51758bf63ef271dce751cfa0cdc71d5173893e183a59ccb39168e0f3c5c14e57828a138c72b501d893e40b26d9c9230af6130c00f814a891b01c480e41a5833e06940ec8530850f12341434db19b6611846d8517180ba34a41fb516f81320a5c6354d67803e00bc0a649e581a6359a445c05d0ea121a643489e5025204b444549e591a2049c4f2516d81f602ea57bc36906e62bda392c41f0e492a2e2458a8a99b344342418cd88e4b1c9484e4203819a035c101516b84fe3a42691c1171a4535062f48d40a2d3044c0d2516781f6459602a80b6a2c719848078f590cb14586019828ea2bf365c77284231dbd45761e084589a4f179c4d24be797da349c5f34d1f8bd2090468f43eb87d613928adc3c700b63df28acc31102820cb24c9c3111325278611f83c6925317bc15d47c786220f1c3e3839c924700c4010814a9223248c094812b1221248e494812713cd24364868923024e2782486c129025624328abc9b1133a12b44c14ac1812e125c56051559286049c50951538cfe0e728a8ce4d1c5205bc6d1505da0ba26aa72cc1cd21fd38d60ec83869b6f39646db816f1c69206617b839c887f07340ff432381120a5c40c42a1860a08ac21f827f054206ac191514f8bea1862835d06b071145362f68590a2971a746205149878a10dc83f4d45878a35128a3c3c5044e2aa28a2c48503961aaa56cc2cf15b1450e2388e26875f013c1d7428787460a1a8a0c059206d102e2c9840aa27f12541ae513d807e108c030462f8c4618ba399c03f08461cca886c42100c1431e03880e9005a1062306c5a70c19109e1d88426a137154c25a4255872e0e0a002d09b000a09522d9d041213916be2d785b30cb13ee622e8f4899db121c8254aa7883a1d5212dc33719d1004607a90a6801f040c162400d838e019419b800d2096180c81d801104b50036006800f154d1c0e30b8702963f185c16f440784aa3ee4040406181ea01f200ac59d0922410481d8407002a018256fc0f708420f5256bc55f09f5109e2138446950f0ca47be805b02990c262f482f5061129d66768b1c946f28dc56f836914e928d65388b1f06d22b5a510ca21146a0dcc5434a2186de0dac5104a23946e0dbc1b58a2294ff13c42738658947b28f453f4925960a247409689ca922b21c446c490fa00a0d42399c0f50e66243a305c60b18491d3622f890f0bb21d344a2844282a701740a9490f88be431a448c059221921a643489250256243a438c8711122245289dc55107fe03a250bc36f142d2aee52d8abb06d22c1a89cc01f00660fda6c2c4c51b0944de0a38c34a26b04f461a447b8bd60fa423d4bef8bda2fba897c0d901ae0e3489743ff8cee036c06b809701260ffa707c299052e383a62ac091012a3152710c16f1c4144ce13f8c6aa263138c1fb512f812202543bd82f1104619fc15b512d944a11e2895c03300620c6a894c23f15050fee2f483fa99e30fa467889a299f30ae415d872199f21c82893c03109a6437e29b90df0a6133462f683ef19a1449615c80fd016d448e2ba823b13450c2611f82b4824b0c240928320a24312641f1511f91d612b4464511ba23627a2884c65b0cbe1984509910917ad447607f8aae82c3058403c4fbb8b6a17520b0c1071f76058288dc3d313bd44660d487629a4b) (ReplayFast.packedGroup 6 0x3e340ff44bf897e291c5be8a9f15422d4c38bc3731ef214ec540871695432a7c1b9866509fa382c5ae4a81830e1822524c2f12196339a25fc4bf16fa291c54f83730cca4004516c187207e1a4231cc5f701b912fe5be8b4916ce291c54f8b530cca0c2c25f86390ad22dd250bca17145a285c57b8a80942f2a841b48a1714913d06112828e8b5715bc2d54f3fa01a2a7a79cc4c51c813cce06a80e503f93c0e19f82789af7148450f446388c626be4d7846108be37a24d7cf0308ca37b2013c027135e117c2328d7a88c737bc78884631e0939e682a81bc9cb743641fa41db83b613ea368c11921a10cb66b3832c821f0bec087400180021b42166c00105991e8e00087a289ab000426a4601800218026b2c0011ac908d6000823485e70004179490d80022432508c0011421395e0008e56958300045604d238002348a253c001094d39060008fb49c7700048b14e2180024502707c001215d2b660008ad8921f00044874dcd80023fba49bc001126d371e000913a821f00040874dbd8002430a6d8c00120dd35e600090589a43000481b4cc180023cfa642c001201d2b1e0008c84925b0004802483b80023eb23fdc0010ff5147e000851e90030004563478d80021e323d5c0010f5513de00084f68e9300043a447ff80023d02074c00101d100d600080348997000426547ef84e618aa3f6c5c3116d1ede1e988ae8f2334843f847778bde209a3b4c2f10fe105663308f3681bf17bc05982b881bb440c30d40cf8a1e22d2038cb491f7e2d9a037c0011fa501b60e681b503f901ae0008143202100a60179054804f36c46bc4001804e141c000802702b214ec3f7802900e201b433484fb099a1fb429f88008053142c013c027085e1ffa013c83b0ed200a41398777019e20ec178838f01be01bc0368027065e39d41458e79072e06d473e8e3b05ca396a014c7690cc21ddc113832f01ba009c06f883b05e20a2c0148cc10dbe0e5c037806b0ffe0f1c20d80710f6e1e4486b8dc7066e3644755892d1d491e4641d877705e201b47208dbd05321e426e3cd9b1dee24b477e47698ffe173441d82730eee0bc43b4806d00de1ddc41d8397069a38ec3db40cf99821ffc06e80cf0a0a07fa69cc3a107ad330628687fe909317ac8c1483b8ffe17342e2883b109201bc0358279044e212a494c5e7109d234e0a3892911a5062e6bf8d891aee36746d0818b1b492e562f3914a96ff09fc7b9492d807e24b2494c65709c91ff62f6884e8ff310dc1bb47f586d2411479947f1816624a23d6c0c100f51dde3fa87f10f5a14343bb47f581ba033c0b682050a0a1fc63d687fe8fb7051c272865706551eb63ed87ad00da01bc000834d06ce01ac2e585d30b861fc43fa884b044e3dfc13c47ad8b9e1eb42e987db16fe00043fe8d1d0bee1fe25bfc5d31a711eb62e987ac8fc717a462047db8fb6142c3f1493d80ba3ce22a4c4c70a9122361358fba90db2fd44ba481d858e465a0cbc1970c311eee23086b48f47024c49e42a5890e0a920c4c0f703111d1e3a38def01ee37823a3c0ef01e23b92387cbeb0a7e3022381c09d1b711bde14a8dcc8db702240478dc68db3035c1c446d189961392356c3d308d918067a690128baf30246198c2f18561e845f544d589aa134c01a44bb890e185c25d45a98da2054c2c844919c42366a201c07d21fa00ec6dc4401981e30521ecc21d1f560d3a166c0950f450b2604586f68513075c2004211966a2dfc1e88b94832f117c2ee419584564032086c91110da04b44464109890e1c0a03fce0f1b71000e714807f05121b64737806d063a3df4197832b103a0c540018ee505ae423c1338def1d963aac02081ab0422019c084839f1f590426084808b0bfe180437a81970eb204bc77e816d03b605aa001c32f047e3df419583150512000c77e81db02d605b43258657065e38a403f86d91cde042418e8d3b1a7a0b348748def1d9601040d580ef052e1d1a001c32b062a0cbc7be8e2900fe0a2436c8e6f0212022c18e81c30f0e0b346f78041035603bc0018ecb043a210c75580e30592019c0b58f1902da04bc36d86ad021a1aac3dd86c7032a124478880a10a363ee4785428985120cbc11f82cc85130cbc11f8e291c9a0a24772908f04ce3b2c75583d91fa2100c77e43d984e24542144ce291bde0104726807f063a0b4c2eb8217043a210c1448eab01a6038c77e8337209e39bc0d585a902da33041ec81fe8b53041c38785a8a09f01fc200832a8baf37bc714807f063a3b2c2eb81ab1cde42b408e832a998305b482791508baf0a5c0778e2900823934083809f0d8e1ab4097816d22a210d488e42cd80fe015c6b7407f865e09d41958315065e06a4714831d1b46018c01d8cc11c9a4544083812f0db6065c35e807900fe0b3405f80ed00023b946f7908f04ce02447658eab0bae3eb2660cf7d198205ec08c4cc186560c547be8cc102da46aa660cf7d103a01b47148e6f0212022c01d806306560c54197821903520c7409786db198203b40798def1dca015c133908f006a3aac76585d7873e175a660ce29063a00ec0d48e6f0212330409751ab839e05aa1e4c08d209508be1e4822e943f1dc450f909c9e97076424b8f8700623d2a0c8c479032211d28d4c5ef08f9469e121914ca34b198c70551a39f0223825eec5cb17b9453e257914ea343)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac28c84c5157e0cc41e38f7d22b60c44338879f1ebe138c19d813b0af224dc85d915d0af60ef43f186131f56154436d839f04d6009c0318713000a2b7c72e81c5002a0b8c83a82a51ba50b8e7508e9f1d261d3474e40159d6a3af43928eb8800b005417782e30e3a264481d800485df0bbc77687331de10bbe1ea8cd90072379200ac8d305c60bbc38e8edd002a3b6a469cef51dde1c94779471398a21c4c21084231dae0bbc77647138e260bbc6cc4027804e234c5cb4abf8d3a3372129c18b00f345fc001915f157e094c03c418b8316000a83ad0fd0d7e402c1714fa7807e33627bac6711f813c960ba907502d5283e2758a0e9a6f34dc01884589d87138c7ba4dab8b4629fa6d4cda91b56107c2118f249b533c846d484211e393b0667e8f4d00690fde01883f69d7f44dc0a38fa69d7717ac6204eb796f22cec2568b5c915f22ec45784ad116536ae6d5841d1b59230e45b884b11691d763ae88e90956230a74ccc43127e2b8c48a8bf89c9f46dc6c84e4382de392266dc463173d2db625984be95bf3aec75b8ec11d7e3b0c74c83a101ea1d32463cb6d19b51d7625484af118d100e3ae84030d7e402c87591bd02de39247218adf1c9d46f67128e1d15be38b2875ce9b1d2a43ac6e751bb8022429c0768deea3731a642e18454a36f3a9c2108eaaa36b05fc1974e6780ba423a732c05d07ed398e1f884b29cc30ca418984549cbb398c7308e671cba1d3473250c19cea373c14c8e9480f303cc17190c100f137f67708edf083e365a47ccbd3079a2e7a478c8f111f104a60948a7699d724fc5718ceb17f137ee23e84089bb31d5c19749b781a6038c0ff49818bd60f7c4db497f9bb237ec2ec8dfc9213262c64c89a090e72604484897f20e621ca868c2cf21a145fe01d80391b712db63428b6c88ab45fc1ce411788aa198405a814d0eae0c5408b84c304e619648d9c0c307393376540839c8e1b12bc30f44b3896633743868da2a34f138c7d3c3dd1f4d44c678c8f110bb23b2a10ac20b008608527d6c5eb109d2ace32a83c28af319542bb85791f5a0caa4c3cab304fe261a5b6cb6d16f5448e13f898aa1af12a45d04cdd99ba10746ce4a4596f6291454e8c7112f140a60739028a0df26145d98b7f15613d3e194832b00b63d3a478c84b11e12f065e4884b1781410e11791049833163c86b8328981b118c59b484980ba44c4018814c8253310c49f8bd3120204a457184df122a0f345fc8b9f0cee21223dfc7bf065d2b365348a65181a2b348d38c1888ab0bc43c3823f08aa1d5a66dccdb16ed33c649b892d0f3d015e23d83e920dd0006678847b07d217ac821847d00ae000489180b501aa2b943965023898e408c1d985369b9b28bc2538dcca3631fc406f82bd0795469e1b98cc48573025404882b89a930b4c6a451a5926e469a8a6c0cd01b20bfa865c3e913653e9e7d3832aa047131c81186089a8b35147fa508b8ae2361273bccf1134630b60a28139126d2e063b68d21193d295e2dd82430bda17348654a5394aa295c52d91a514a52d166148c2119ca30b2488c3a119b1027604e8e7691ab2f245c0880716890436086891111a93e3617a85e92195148e291827893cb27943d54eb38bda090c8a6908b1d6615cc0a28f8c847b091c11e50cb856a0aec29190caa103268c23d908119e13e9e32b8fa69fa3192c7e84ac78d3618aa25dc0f7097508f6563913704793e6634c88228db7022c36d44c989923e628d7c67b2021395e2708e568e9b12043a6432381de0c8a306c49d0c192a1e1888a8699b3108466c4725807e1c928b7c2d322dd166e266859aa153023c8544cc19982440a3dfc05d0ead02de1788787047e171422a87570f0e052417887bf016d2b1e89b8ac688ab0154027919904f102de1788787047e3fd40a48455233203ec05b51638cda19548b18c84a0230aec80882b8a35b037c3f8901185ce0a423dfc23f0872424422ac845047e09e402680850f7e034c8cb41559fde115407281552021460e1e883cf11814016072900495470f441e78aa29a8b35143ed46d981b21b628b1c4150b6919be188866f04c60d4c33081671f4620ea8acc24500ba0cba846cfad10760cba7d3c3131f5a0fac6424a898bee423430d48d38aca19547d38580849f321412744d3a0d245cc70a44118aee10441ed84d31511093e6de802f00dd08f60a388d309ca093c11e514b8aee4132588c2451621413e2fb8c26946f17a482790c89447288c51b506f8ca641bc49b51418512075c0aa832aa1d3440c122823721d144ee80784cd1fc63852881c329065e050c64250e980d6321419546078926181a196c3130659438682782b4899703ec15b423d847a132a7dcc53b1f710d960c68364a1b3091c54150d787c20c4c7d64f398cbe3ce2868d0690719430e0a78db8a15f31c4569508f9fd6053226ac4d50a6109262f68f428473092411c8034a10315cc2ba8faca0df04e4272505983ae1c8a827cd5b056d2d3e29f8b4ea08b130c7f5503fa102308281bc4c31fe5408611282b4a027131427d50118c12125c7f7500f899a4082802c9b321c218227f7c4c70b353f4e02784e49fa3195c1a184fa9f5b05247d64fb9886e245a7dac92d20c2052a7d6c13b00693e3609c80349eff0e040744f79848a45627a6c4cf1c812bde05683f495430dcc7cf4a8183a2) (ReplayFast.packedGroup 6 0x93e5ab884b16b1062e1ce836703160cb408b84af22a2093c478432d9f8a312c5e0418b8316300c6028bf71815062e2c2818b07a229545db8bb5177a199c40b42fb804219543258657209a13ec1ac8551089a32fa16ed1b90a310b5e325877b000a051c3ed8ebf002a3cec08c90130a76140425f80050a021f6c75f8a671a9a156c7968ba0806f09cc01b425389223912001c4af0005045e08b899e849f21dc44b88f718e22282103ca63159230144cc8c671815045e08b8a6c806f0bf4002877b1fea2a0c88185190b860bb417d803708260784863418b980e0f445dc4037800a0ca43258ff515060cbc28c85c30cae0b4c0ba84fb0a7600dc463861b025329145b94037806e1c34094818b1592300c605837322f1062e5668c0f193241ba094ca5514c6326453240378aae00da08bcc31215e30a201bcc0708022b3c4cd8b7f1829001601b8651065208fc00240b782ea2b5a002c0050d3e00dc328832b1ffe46cc01b86511fb500de01b83c70ce20c440028fc103f20c4427e8f4e806f001410381f903d23c9401b818b0cc2349c0948247046e0914127832b1a4602dc00281f90d3e0e742839029097e3b0c00281f90d3e07ec27e814d022e00c47b284b2849f00141038129048a091c34f81fb0cc200dc6938d5b03f207a4792818b073a1854283838f0cae192c1938289190a2b5c25f83b11a960d5c129420785fa00de01b823f006e00143bd81f903d23c94103832b0cae192c18a8ad70a0e091c41d84150ba9081e00282070ef600dc02d81f903d23c942838247046e348c2ea80b78cda02da103c273006f001409482f1006d04a63e283290c96195c197869f1cc205d405bc24f15ad00de1cb82ed065e365419483131ce200140fd87c5062a192c32b85070aa60c740fc8175067607a456b837b01d2105c5128413002a32ac24d8265195e423423b8767006e17542be80b710b21f3c8988e8300ce26bc43981291baa39a476480f1091504a610382dd053217646f840b788ee00142838129181900160f38004801f19dc33d802321f237ea002c0b70a1e19a42808005078e0c441774005816e19a434c850f000a0b5c00787af194228d464989b710023372007c0b70d32140428780050eee003c19687be801f02dc00287c50cd21a642878f67136e2a041ce82fb04e6200400781ff065e0ca47cb86571f5e11da16bc5c3016f02dc188915b1efa0f1c00282d70d3a24a47a88f7485af0b5c05b90b50ba90b5e05b8005216a0f1c113866f0122025c23b83c50b0a20fa05bc0b7172a0012130cc2517ee30ca0fbc93517d62b5448a8a6e832333ac53b418b98aa1dea05bc0b70b6a00140fb818b082a0644197832b062a20ea0c8c18b0322093e330824b00b60c9c11b85a31d81092e2d682788323062c05b800504960644197832b05ae0c5400a8477077220ea0c8c005016e062c1258191049d092e00d8091012e1dec23b824b0e11093e51282f11b2a093c12382450e1211da127ca250652005423b41919fb6062c20a80b7190a2c4428c418b800a02dc0c8869d0bce42c46b681d10a32062c8148550832302dc3e28191000a1464588824f07aa09821a2c4a101d109864c085d48323170405b80050e2608dc122826106561954642823f044e16ec3368273111a0d14868843d22a606421a2d1270b7610dc2eb8c4b059f3a6453b42618cc20c9c16741f784c21dea05bc0b7000a2e5426285030cc21f148d384f10fd204ec1a281f71aca0c9c2b74345882a15e2130c5ef18b102de0028b95016e0f540fbd0810ba902de28180050f8a469c3f4813b02922e5426286611c820c9c05b81f704da098433684d3068a404c0ee838c89a7454c7ff847c83ef19b43e284c50a0609e403c82ed09a500160fb83c7062219c4002850f0a020bbe7a78fc0800b07dc00290b50baa42d41e382270cde2154625883e83ef0bbc0fb86990a1e0cb61398cdc85df07dc00285010a1e0cb42e591b905e217c441341f783ee0bb417d85e505de09cc3e2832f06520c4c28c81411b7a104c0f280e885df07dc13984c505de179451281f705e20bec05d82ed0f8a001433083290c96005430690ed19b608bc8988e871d9e37c414c91568bcb17940fb82730e273d4c197417782ee13ea2f2c2ef03ee0014262850305f60bb43e282730baa0cbc1948c190292192c32a8c85209a34dc2278a3501d2153c80942ef83ee001417787c5082a15e4176827304da1834197832922c6050428c45798af2361418a831321190bbe17785bb07e22db2177c1f704e60cbc27185bb16d907de00281f705de16d67a989a90ba90f5612385d485df1f140fb8f53065e0cac4d4824507e212fc642841509650b3e6918e41026a14620fbc0050a0607dc4d48f670baa0cbc12287c504d60cac2819163136e183a0fbc503000a07dc189832704f20b3c171c9b704c90b3e00281f702921f1464285bb082a12fc27184b283ef04ec0a487c51f123ce42ea40058b9e0bf4002418b9ea60cac32b864b165101e633684a70b6900568ac848c800b001400a8027878e0c440b28f74802b1a740028503073a07441c682cf0c5617941f880050d3a0e740fb902903a20e34167862b0bca12fc1638a370176450430a838f030205ec03c80150672062a00acd4b0965001634e839d03a218541c78661136e3d9c0ff87ab019a)) (q (ReplayFast.packedGroup 6 0xd840d68918849701ac197834502ee28f40908c69032217047f885fb05b905de0a1832f03060ca4189864b0cae050409a806b070a28f4125824f09420a1c2dd8981070232bc0bb44a19dfa12367968eb68497050c1a2832f026a0504194831300d628f41808385097e092c167c287059e07dc4848c9903b5092e197818306520c4c0a0806b07e236a42ea8415049645346de43458a06050e0a18505068911ae319856709b60f8e1f18bce87030e042a88f6901ce0bb21c0c0e301a20bb20a1c143006e020c1c082751bb10ffe4638efe8287050c03580d7019a07f20edcbd317ea2ae20a1c38100d60d141ff8845047e1e1c32b86510eae1efc090802100aa3ccc2af8563067605642998ae50a0e050c0ed43ff870201ac1a283ff065e0cac12382450a0e12846b7855f0cae0c5485685330cc2158c32886830c963ccc25f8ad7091a11aa250c1cf1e4911ae1c2846b147a1282235cd630be2421c0a188d711ea3db447043ff87fe01ac7998381068a11ac12387ff06521d5c32580210b76106405b446b868a0cec1c0837b1ffe01ac1c284bf08d628f442484a188ee3dc46d4446b868a0cec1c0837b00d63ccc7ff83f10812050c66d88d710fa23d4464846b11c1124627384f10b550ffe283834486d3159c2bf880707a22a8c525836915f10f5651e822f1dfd0e0627e834580d6080217dc661006e013408080d300090bbe07180d105fd0bb617f9112850f449c1ff803480d701ac286800284b3113c01141db90de468c451414388c624845c29073171901ae0358505000501ae00185d100d60cac18a8259047e3df43bd8245190a091c001840f02860a1c81481db02d610bc17d41db8c96195c0ee81da850f000c12c8237047e091c122806b1efa0cac3bd8c85062a050c32586550cae17141478233050e0bb413582d0850f103c21781e103e2413414280e88287195432b85d3081e1714117842f215a413421b82870a6614ec2ab919a80d7050c0018259046e01ac17783d506fe17141c08671064e091c2278fc10cc213bc27990071aa215ec119802d03e20d12227c23304e602a21eac06b0ce20964193832d84d60d3a177c06b04b20c9c338832d05dd01ae03581438ba2000a035c25907aa050c11f877b046e01ac1938661089e0cec623444f8cee328c276833b11f50b8e2fa904e82870964122823f0ef608dc69183d500d6000c2078147089e0b8c1938247044e19840a1872b2052128437184fb0c8e1242250c50b086e175c16bcc4b109630da0a1c50b1a46103c1ce867903c205d40a18647049e134c82683db09420b5c5d28983149e2e7c6388aac89a710dc1d984d3094312847ce8ba5171a14945c244a197762e4460491771821050e37f8ca309f60b84117827502851246217904c89171cac81486e309f5113e2e28002836706cc4da440397862fec5f441b3928e06cc5d2440187a62f5a1f1ca53176a3e7c5d443d585c6337412c8247065a09140a686790cc20f5454984ed211e096412380030b8a130a1eaccdd0d32089c1678359989607da196c4ff00050b8e139825885bb2fcc5fd8bcc83ef07dc6194259800610d412c42d785ae10ec4cb8beb183a2fca16bcbd3186e45dc6154287859e3ec42eb42598006174400183290ba60f1c3e28313065e096413c85c505c6099488180e301ce3c940da864b0ca2195c20784fb0a760ce421b822f050e32042ab8c10850f310c53b916915c509661e3800305e2171416985d304b10a16224844f1a6d0966117861b049f26c461f8ae714f631c462240a5885213ea01bcaaf010a013c197400587960aca001c00304ea46d4001c00503ea000c0028f7d078e00dc052418b8b9e1462052c0a50b9e0014001871b217e1462052c00313c2000c85a80030ce2001485f871b0622456c1e386610ea202940168091012e036c23b85190b86062c25987e70fee1fcc8bb87ea831719c4135828506a50296001915b062219c400290bf0cc21d447be813702420f1c38d833121d219bc1cf856f194640e411980150d321f1c139826b07020dfc1a986df03e206d41cc8157058a13bc2f8847f08ba029446381439dce3c3c6d38f071e2a03cc392412996d62dcc6628b76814b08cc6fe8c7518a202940b881290e8a40ec2de82590b3a3b1a094cc75025236746c982871b4104a642c8067028603cc35b82c91fb239ac5c78e6c814b0294094903d0e8a1b8476341438ebe25fc20f8e011bfe2a2c6e2412988860292001c00503ea0014001865106560ca401bc679037609cc8d940038f8a000c002912900060014874823f05e200cc7fa82dc8007000c2e5800313520014001823d027a1462001c0030b9e001400181ed006e146419583010d3a1f6c4948f3b030e351461589a118a62b5201bc00503da051c28c4003800a000c1958143028e04dc194877b0cc2005433487510376209c27b8ca308ee17c200ac6610baa3d348744003800a07b416b83130c960c0432b80370ef600141c790e905ba089c193826b0a321a642e1839d03c23c947d58129078a0fc400a882709f615ac23981bd030e062c00188c3118e45442018da6800716140018116831716144cc8c0518a62b22094c699073a0d9c18086572052062c1f182fb11860ee42758531118e36dc1278129065a2d8c4368a96865b0cb45b8897d183a2dda196c84b169d) (q (ReplayFast.packedGroup 6 0x3c9c79584211b5d07de3ed81770626321c0c8cc97186d05062e08432822f01ac2e78a3c806f00dc09a8033027a07dc8b0814100d60e1410383db07be045c09e8037026a081c0a083db1d7e064403583851dfe231c26c8210840f064401b8135006604f40fb814100d60e14103841b0ba6103c1178f2722c23b5480b845d047e3ca450f851b1fe108fe2268ff0847b2f4c8918ab8840f04d401b8033027a07dc8b0814100d60e1411e85cb047e045e08b820709da12bc30c82e316322d14535423f832201ac1c28ef7032204f401b8135006607dc0a0823d0fb6458411f824f044e0d62127c06b070a04d40fb832f0376098211fc7db00d60e141e88eff042313dc6808d02832305040358a3d0b9608441e28190842301ac09a8a3d0ba6285c2e58a2102821f6c14383d1032107de11f91ac832328846438a22828310540358135027a00dc2e18a3d0b76171425f838502823afc2e285c3004200c401680790a3209ac5414141804200c40168da904de01e201bc037081e04d409e803707621f6c20a806b070a0eec11e85cb028208440c8824f004644a411f88450c960bec3c385cb0fb613ac29881f716d22d5c5b18b3316ca394c5a641f7824212845f38bfb03ed0a1681f8c21184e308c3d08c0283ef2efc5e385f9178506460358135006e0eec1d887db027a093c20a823d0b960504894878702420e14011823f108a192c17d8211070a13ac29883ff070a128426c846b03ee13da0a0c135006e093c20a806b047a172c2f88385004619848bd403780d604f41c280370ba617141ea403780d60e140a08023027a04d43308191047a172c01b83f1028e19d43c38f5c806f05041428845006d0a1632b8ab2806f04d409e8191047a19d433987db0b9601ac0188033070a198414785f1143a08441428da904ea1e0401b4285870a231c1428f2b1e463b5426984ed1aea117c5488970847b175411e90d90a3106462e18577061216ec1f883c304d63fd20a0c1410ba60642142ca1705d9064609a83bf0322211411f87872252194432582fb077e34dc142900f22760bcc13c81bb23310bb61c288c709a613b47d88f2307a62cda0c8c1410b9617c401985c3026a0ecc3ed83bf00d600c41c286610ce619d450e8409042200dc07380d51b520bb4113835909d905061d983c1026a04f429285cd00d628f43ed839f070a17141178f271e46050411f8e8d009610d46d78cd91e55050651e8191028114960358a3d070a0c241178f271e563c8c20e8eb687870084018802d00f100de09a8275150600dc0688f691c290c263ed85bb0cda22345418518827b01ac09a813d049e0c2420890e907620f0c2f38474861304d403583090a4743a4208d1351d150c2609a813d049e0ec43ed84110b9e00cc87d830900d6103c51e803321f60ec4010849d070a172425f83611e3e3b4420a8ca70c2602e41618f211be63ba42308297130510ce11f91290ba23e32208c13d07871054119424f812e0ee4874413d80d60e142928523004604f42f3856a82ef2b546198a6f02ee268209ec50500d60e142918023026a14940d486a102b2310475d809b046610f451e82ff078611cc127858102da211c09e8a830cae0c5461a8e7921d214c4208853b097e09d453384af1da63bac6fb8dad052e10ca2c0c1350a4a3afc0358e8b21d20f6c28c43c3826a1604423813d0cae195461a83c321d1160609a806b1d16452c87445798ba214622b5c6231881149629285cf0a0a14922adc0d301aa1842292c55b0a1a04d42ad8a8321b2149428183f085ff0b0c17f455b80d6148c09a8e8b21d2156c422823f0cae19547fa83c3085e14622adc06b070a148c01186610c5e08cc2e2806b0d420e142918023026a198428c823d1eb9148e29185cf0a09148e03581350a46436404b90e907660e1428684bf147a06146d44525897e09d425945238a4617442e282328a4704d404b90e907661f6c28c818b0a0b170c11944f797b233bc5ea44ed96c22d945b48a4119ca2bba269cb43168e2d2c5768ce5147d12866d78f2308463caa1f1cbd70bee2f6a0a1d125056904d60a1813503021e1a1b0c31306c22f121c0c0f90a450da651e814086b3312c2c2858102520f442b38bc8868b2b546178b1d18663f9461242dd989616146ba88d4832308bc51e81911f16310c5ed8d5517490a1e55d8a3106d60dbc50d41358286142409a42618466231c4aa8e8d1daa0a646fc4211942e28841b48a2283ef15fc59c8cc507c631941084135826a143c0a14191845e30f45918d1d14e5050656a8a6f18560c2c16e4135828614340a08245048e08dc113806b068a050c25f8a3d026a06441439127005636f20c8c19103ee32745dd8bdb14b22ebc5508ab8826b01ac1a28141044e091c25f8a3d026a0d641308c2a86b30c4c167c84b155230da09ac5c100d6050412384bf068a091411b8227070a050c51e824f051e0e04167832b026a0a1c1ac8190859f28f41808315059d0e061f88f2d1e423b4c47c8313130e0d861e683d1172d0c4e1e783d11709092e3c9827f0fa905060a1850d028105de6388c2a82830ca4189830102860cbc0a0813500d60d140bb85c9097e28f4167824a85bb2b545fa89a083b7076c4c5424b82860d14035832f0652195c0bb85c9097e28f40c1830102420e141f8824b05ba061c7478da885bb) (ReplayFast.packedGroup 6 0x1542267d11f1205132e26590e0894319dc3bb448d839a38ca235c23505650f6e33883da817721f4464814f233a02ec381886e88b7310c80b8fbd1879113e2c38244889309448628d7c87db0f7c1f6892c887b24fc0968bd288672f34096893a88230eb41ce440f8bee31ba201cc9722921772200c45b08ed01fe6dc807f0536385a1ffc90b024e21f21eeced913ad0f6e18c906087ab05a40e9905c879b248c26443c3994611621e0c145127a13921dfc31902220da217fc55b05fd0eee2468c1b21ae2de21d0c4af23010da61318d6886c3016c12843599412274a1a5c09501220ada1a2d03121220d3a197c2b5212209e2196d08921f90cae7c18084862b414423e43099a0e327a17dc73521b63882179c18d0a4d0b7639a90c48287050c80842d784c615ea167c8c5119e0f3445a40b9a30602e2162d06b01ca0e14131902d21e10ab609c8e56850f005439c428586ea43b211bc26b233105560d48886806f131c2888155006e08da0cbc5f7032d09a62fc8c6e84c30f4c1e78b4a84bf16b47e842599a4213520a1c0550285091e3268590848b194c61684e4847f0fbc1f08cf0847b00740a28e78846f05544d9422185e207b452b41b385e202a2080c101057505de2f682ba82ab248c0aa41659df23bf42108d9a8287050c8b280d3052104a60e4854481871bfc035406f91c210ec464406b9ebe0ab2013c1210003432c0004015802a0c4401382630cda0d3c03586d9004e0c44330806b0cda098c1a78d6902d241ac7d1816700dd02ae73c80ab1e7502d602c9010804f198401385cb0cd202d4280806b0a0e1044874801506223df41e3850b0186008438d81db0b9e278411384cf04d60d4c1a784f306ce113c1a485650966231c09483590bbe2a5c13f89748187173c44583b304b102d6013850f047a02d4013866902c902d62808027804e02d400a871b0ce205dc2bc80c30bce0f1c188806b0d360882013c015016a08f401380150ce2059205ac177002a0f1c13580150ce2030c18889e100d60d3c36c80b482ef01ac11e8227048e0b5c1a240c38cc200544f090b50366173c2f880c30cea2872061c0150622030c1e38f7d036619ac85a90bf0a16141c2e7812102ed076e13482c5010905de113826b05ba0d3c1b381db02ee331420141db850a2f920d9c01501860f1c11b82271efa048485a90bf0e360c4403586610366174417d41b380e20b3c1308518819b0334042416584d6076a061c0c30cee00541888661036608fc1439037048a3e1412e825f02c9091618886611ace09120d9c0150ce2030c33b83110cc20bcc11f4037806e436c86f40c3802a009c00a89e1047e440414381b30ce20c4433081db078e2a1c7a7826904ce40dc061835083b700541888f4f06a506ce27f8501002a27847be8121216a076c0d9832b0ace0c54184432b95ba24ec7c08bf286132dd459d8e4b16a501c61b08070859f0b3c0ed42fb868a0bec184432994ea30ca18acc8d12422ab47c08b8c862710045d043098b0618cc2b384dd17990bee425860a85e705546518fee85db26b464b89a085c71cd437f857a85a31d744574287a16a00520a4c03d221904ee03f8e0c816b3df409d8149217e19c4188806b050e0f747d283c7016a09ac162d01b069d0a1e188806e84431fbc110832c84c3326c6a88376849f0b4416241658ce20c4403586611ef2264c0b286d920b618046918035077a13ea122cc9b1aa2166a11fcf7d002908f61e38014840f13fc2ea41f78ace16820f7c3a11f4d02ae02c80aa83b730ac5cb8c251866392c5f54189994e2b1a0bbcb6917323534605414184f63a4209ecb75167610ec5a9413784f63ef209ac901120617dc48340d9887a41a410240b991621edc45a40b79202325c47a40379c4e3c048028802802b00542e8806b026a00dc33080150a0e28f41c281ef0d3602dc2f38d2718be2874011833521d21124026878a816f01ac01b8507016e091c25f8a3d09fa0e141f883611ded02ae0558e78816f04d401b80150d360ca43288c631fea192c2e7806b0cc228f469389a506960c0432b838503de050469b836903b6174419486570cc219443258f410b9e3fd430a83f1097e3efc7448ed11e3e18843138f21047a06247744015806e141c00a823300d60e141ea40ab817203441c34015826a04f41958137065209142dd88450cda00dc283806b0b8a09d400a80d901b602dc2d380aa816f141c05b86530c1e223200ac385002a28f419a4141a0ca0ddc2a590e90772142489d413d806e141c2dd85c5097e04d427e813d21d221544088c99107d04f609e80370a0e16ec2e286550cae19b420a888d016e0cba09ec0370b4e142432b866d15ae0c54834816a822f039c6a34037826a01ac01b8522815702541c288550f261f54431885d147a213201bc037027a01ac1c281350ba2173c2e085c9097e045c0a081f70bce093c1e283b3076205dc23c80ab04c2081c11f8c87134e30dc61e8c7114e5098613a8a830265093e01b81f70bce04d4019814100d604f42e8828f022e17242e784bf0b820e143ed8177047a093c1e8847507723c746d481910b3a09bc758424f97a62f342fd8bda847b3c8c76a83d1047907de09a8037028201ac09e85d1022e17242e784bf0b820e140fb83b107e23fd413a82071a8a30cc61285fb185508fe7fc8aea840f)))) (q (q (ReplayFast.packedGroup 6 0x3a6c14d8805088e1b2c757900b163d01166e78465008a0f140cf81eb01d607bc04b8ea908ee0e8c1eb801509ae00ac00d816d0f3605440958e1283df0b4c6c8806308ca0114078808902da063c89e88390d721b044c8855317361a943a084b703520eb40df8ced0c3503ae0cf8d911b9e1a8c07541eb833e364474d8dcf08061194363874f0d6a20148558293052e39d42258eae833f373c0cf802100a239d4232843504ee3a6c40286c70d9a410435290ab1d5e111c5538ea6833f05b404f8742831f121c2428eaf1b623ab20adc09f02663a94279843504ea09dc753804d1cea3a6c6e7829b02b5047600a814e81f7022414582931fad03ae36090fc8147195432584e31ccd027e24880d501a2034c3d581031b9e3a6c04f8293052e3a54111828a813f03ec36380d101a603543d58dcf01fe364401c809f1d5603ac0c787bb01463a94754845d0df103ee07d8e1301a2034c06a87ab1b9e03fc6c88323132243940b78e3f09e60cb475340fb813e07ac75690dd1cbe071406880d301aa1eac6e7808901fe364401c8eab03d63ab424283232375027e0f584910cae146c2998491013e06a408e80d1033d027e75581eb1d5a0c8c07580fb1b9e022407f81031b223a6c0318039065a3a9c29184f31c7e15848778e5f03de0a2404f8ea3228a1b0a2b0c4030de90a260818e9b01fe36442488323051207bc0da86bb02de384a291c1eb065a3a9c75681c909ef13cc71f438388ca3cd43a0428587663aa20f7c4910c96195c0698cf505260a5c14241eb81fe07ac7528eab1b2213ac0f78ea683d73aac0f58487090613dc7574285850a3a520f5c4911d56148c27584ef1d4e38fc1c180ff1b2220d47b1855f0e4e397c14481eb03e23b121c1c0ff02da124406880d31b2205bc709811500ba138c0a6815103e20c441c145239d4603ec6e780ff1b2200e4044832301d613bc2918e3e8ab34104553449181aa33d467b832d1d4e10a4248432d81a2034c06a87ab1b9e1604754855901a2034c06a87ab1b9e040c74d856101a2034c06a87ab1b9e03fc6c88323065a1ad22c0ceab02063a6c06880d301aa1eac6e780ff1b220c8c2c087bb0b661b1a2c0c0d30ac30a4c14d82971cea210c74a45599d56035422e84650ab105266c881491ce9156672a8ea48807264487e43238ab2035419185a701fe100a191c55901aa33d467b85610b023a941ae85931b5613cc71f832302063a6a191c32301f6373a191ceab1d5e185c75681c900ca121c07580890c0e3a8c40e83231d291606755842301fe36422b0c4eb0ab303fc72744f7884e3a9a225c6fd1d2910ce2778e3e880736447558e4f08460d7475243158ad2100a184c5c317690be60f68084858b0a340738f588587170c2e78f99046606ca11dc1bd04f634aa0f9c1f305860c220f9c7f1232231f20f1c36b0b01077e4968456824717b432786450c9a194433b85bb0b92090c11985f50052008c8a180af85f20aea014c6510c8a06cc8358385058a41da007c5ed001e077c0f580af048602cc0de847901be1fc4390844b00524042057c181001f003c019803100422e02007c015048602bc01780b3001e19748d78563024502be05985ed08f2003c0578c5903c6112c3b683e91ec20c5401481bc83c707cc0f185ed0cba1e2c50e85611fc608ec67c400f8b9213dc7f480b30cba172c3508f371d8a003a1e3cd0d1f0d0c2e345855883130c2c0c48b2315ba0dac61e430b83120e4c591418983122b720c8c3d10ee906260c88c390b9206220c8c615032106260c88c3703122f342e88c2519322dba0c4c189032306445399043187906260c8830b0d3a0bdc2f48d410312353c21983c7182110ce32f8f43004640a481680a883130c2c2f482f70d3a463c32783c71822174428a818909aa079a1e3c19114e60c2c61e83730cca35047058bf28617269c0c88a73186e2b741858bf506e630f20c8c3c703da182c0c8830d15b9064661e8433182206448388bf2832310cc0c88b9d02423df48838bcd182213fc6a68b6e832304847be9107179a26cc1e283e903223092219c1211efa441c27e8bcc878f00545058add060a24ec1908433024e184a1a2c2331d9d085e18883c7042e19c41a246138a0623f2306ccc90bbd182e00a8a0a8beb19742c8867b0cb117c62dd82328bcb163c1f845d7802a274a296c52d217104ee271905080ff01fc09d45bd803e43d22dacf191b4e108478745ab806a24b47ea438188c62022110c5bb10322fbc178824304420e02250cb7909422a7428788bb000627542d5830c89432bcc1c98a9d0b962d945bd836b15e6000c4ea850f117614045a3812b1876335c26f8b5112f2128459c45ab825614045a340cd80360332126c9bb138508ee126823b00690576083815c8b4745fc03d459d96de2df42fd8b748b3701a40478489209502d602f80b48b0b36846d285211b1116062fb8e370d26148441645798bea03722bbcd2b188d156e115855a8ad708ac3b0455b802a26e22a5c87d04fe228a240c48108be1b3a246c48d03790fde00e83f688a7328c22945459b1239bc2108e6a8a4f37ac6bb84211bdd14964918fb48a47071c85344f785e2090c3f8449fa21621f212bc49f04ad13b6017801d04a11376753848f1d59135604281331fa5092e125885489a7257c84182b684cf099c15b4497892e) (ReplayFast.packedGroup 6 0x4601f8d9100720044752805d0352001c00581b51cbe03ac71f81751d56084c07d80c108ba28aa07dc4f31c9d03ae08581c100161bc47558d91007203b43618a8d01423aa422e83b3145500fe0088ea5013e00fa008c011019703c475540118352001c2a9809f01960ebc0088eab1d4e106c2418382819706a40058d9106aa3aaa060d0e501da0cf2051c7150e4d001e003850d1d56001c051842f1d49028e00380a3086a3642051c00b013e028a003c00b013e001c75280111b22060475580a3a0f61adc7ec8ffb154e3a9c2798e3f0e4e397c0da843e8023060c83c40078302004404f803f000e0fc400585190b8e01161688eaa807f060c09940079b223aac00580451d4e20d47b180f50842120c051805d00220604003814d213e06ec36090e51b9d001e22e80a3008a3a9c02e80110016027c84e84051d520e7c0038a1908de3484732807b1b9e15d435c803f1736397c050872703523d4471f40a380220fdc7a98cf519ee19a42c38fea808b01740088cf519ee1c241d883f308ba011472f80a3018200bc08a81111c7e032c2b88cfc81970ec40058a250832126c3988ea901ce11fc75687270a421b9c4a2844505221f3a060c01502a5028e008805d07620fcc384873f0146004402e87090b0e33d467b84f11fd5028e008805d0e120ec4660818102a10116008805d0e12024c089893707620fcc2f58045037216ec896404580ba1c241d883f30bd600542d4403f822606d452e80030b51004627f8eab007e14042818010807f140c75584e31d4a011426b800b013e22cc83c8d91007e41ec35b86b91ff6189469c83d71d4e004c27588bf09e63ab42a0815f1c7d011604f841d08463a9c1d78d908023138c752800b08ca373c0268d91084622f2005ceab002201147538483001605b404f8cf519ee028c2a9811703fa03ac0658e4f018203ec0b6809f0022028c08b81fd0196030434f838f19ee33d400580eb008a3a9c1498f4505620abc74d90e70291045e008800b02da045c02685d309fe00548ce814f1c25045e0e78e3f0022002c0b68cf71b2205bc2b18e1322ce3ffc0ac810989fa053a065c0a30aa600440228ea70906002c0b6809f19ea33dc0f480eb1b22393c07a80cb01f745b46b7845d00b212d475289730e9d032e67b8cf5013e05b40058011014607a40758d9101ea1a7c1c780451d4e120c03482b11e8a39d415582af019503ae07c83ab20cd028e00880451d4e01a4005816d013e07fc10081bf039a074c1c78e5f1d5a022c05190670eca0a4c8598e9a81470114753809f02da00440ff81cf1c7e073472f808b03a206fc7b38201136e120c034800b19ee364472780f502de384c8b38fff034e11743028e9b02123abc82586112082102a008c0451d4e120c00581bb036e384c72f80a31b22393c0b7803b1c7e00440e280d789de3ab2008cd9101160042065ce9b1f423a52051c16d001601b621a804c808b002c0b68045085a0132022c00b02da027c67a8cf71b2201140368e1322ce06ec7ff85ef06ae028c1dc84951e8a073459640a39ffe0e948b3406d81d63642022c00b013e33d467b819f076205b48b381bb08e63d14072842501463dea005c16d19ea33dc0228ea5001638fc03680d701ca074407d8d9102de384c02e84e301960ec42128e651eca106427385711c763fac09d40cb808a3a9407d806d039a397c0e98ead01ca373c7538e4f01963aa4082c3b3165903ee0228ea502da027c09940cb88c235ea036c0451d4a07ac00580cb1c7e01946e780f102da027c67a8cf7026636440b78e1301f63a8c08281fd1c6601b40d4855f0ac6397c3418ead0216045a082c09f02da0114752800b1c7e04cc6c8816f1c26138c08281f5023904160f5839b001638fc67a809f02da011475280cb026636440b78e1301f63a8c0e380651b9e03c467b81ff035206d43418e5f021604147568117890a130474a82bd054e0a32082c0f10112027c2758ea70906130474a82bd15823aa484b8a8c81f70b0412a40cb9f9e0d32005c4f31b9e073c0b6800b03d605ac015818f01e23a9c03481cf02da1ca470980410232397c0d5816b020a00bc0658ea30386130474a82bd01f5032e0e7816b00560e5c08b878c8017373c0228ea503d6002c0f781a91c260104078808902da027c67a8cf70266364403184f309d213bc2178ea71c9e3ab426e87631d52025c1d9828500c23a8c0ef81cb00be1aac860892680c3073c065834909fa161c030845d07e10a160d48dcf1c2601043388cf519ee0af41128fcd1d46072c07d41ef9c260f6c19881cf02da027c0fe838f072e3a8c8c290ad062e397c0d5835b0a8e3a52005c3db039e07ac0228ea51b9e05b404f805d0266084c0f78093012a025c72f8e951d52002c0d481fd02960e5c18891848017364401c80f1151a002c3638eaf2082109c7538e4f2139084e6c8803900ba33dc1da83b707660ec48128ea91d4e393c88c8f6e83df01740e78fcf03bd07ae0228ea502da027c09980451d4a09e42c7805f1b2207ac00a8dcf02da027c21791711c2605bc71f81cf09e63a9c241806108ba118414283f480c300e403086b9173603c405088390352084a0f5c16d013e04cc6c88e4f04f21c7c271819f9c2603ae0b784f6808b373c078816d013e1194022841b083a108c7538d9104ea021413b8e750042)) (q (ReplayFast.packedGroup 6 0x174c56885cb15a22b2454a85c3159614048d0800a81bf06dc4f2406980d2256206bc1271265032e4478501111e174c44080d70196222206bc5cb111d032e26c888481932dd409e8d5d16f901be03789008183274c2fd8a14814f15cc2c840a38a4e15140d5880e813f2324871886e80f725a44da836b12dd01b632e8c4e80d3156c53740618a060f3202ec5f70629011e8ce90c2808b1974124403f816608ec06f4013a12a369a005cbbb00262bfc2e785c30b96002c5d9401397760c241c7803f00262ee2020c1d121fd00fe2e78bba80272bfc5588fe51779002e5da8bbd1772004c4c2800b1775004e00a911513c5002e5da85f90cc634247cc4007800e384c0098d91007600fc0058eab01ea13ac756870100b9004e01f8013000e384c005809f08560614218804d1b9e118c23b80150146220c0d481ab025a397c46081cd0a92135201fc041007e06a40518dcf036e106c727905314650106755804101ea03dc088404180263aa4753909d213e1b047558041000e384c005809f203e36440bc804508be04cc75240458082004c7548ea7213a00fc0d480a31b9e1cdc4a281b71cbe417c06b403f80823a9c0098ea9000e384c0058eab007e3d546c88e4f007603d407d403f9d5601042a9803f02f2056a01fceab00263aa475384891b22393c0098ea9000e384c005803b01ea00fc03d8ea50d821a9425a845d08c2462c6e7404180c201140038e131c7e041c0098ea91d4e0e9c2448069011e030484e806d0dce25145cd87710886146c0238ead0a42397c06481a9036e373c02080a101de029c2ed8e9b0526082413e8e711d2903260e6841b0342007451940479d4e004c75483a7091238fc02280c1081a01b43738945088615b43b8851b0dda0ccc5cd8fdf0b26027c0e98047059a3a5406480cb203a3a8c076919f1cbd03b61c785f30b7e199c2d040c983a6027c1668e95000e384c08381a901da397c3ac80c91d4607d437740ed8352001c7098093036e36c46e78e9b008203bc05040c983a6027c1668e95000e384c08387590e463a8a023cea700263aa41d384891c7e0114060840d00da1b9c4a284430ada1dc484e8061000e384c0838069011e3abc2cc82751cea011c2ed820f01920a0472f40cb83a6027c36440c980d2004c754808f000e384c08383a7008e176c0e989450ee2146c20d809f01921b240038e13008e3edc5cd800b035206dc0978dcf0452029a064d0551f92007417c406d80263aa47538e3f008a0e9c2448061000e384c0838069011e002c88b84a30e4e44441988ead1cbe3a8c13a8e75008e01b422187450bfe083431e8e9480db027c0498749002601b2060c0071c26041c0098ea9074e1224005809f0e6e1cec4a28f630886445c251872722220cc47568e5f1d46024c3a4806d8c7a1f3a030ce3f1d4e004c75480071c26002c6c8803b1c9e018484e40459c7e011475540618e76427c7b186c10f5a1daa022c45d00263aa4230845f1b9e3a9402c80251cbe011407a8060808b070475380131d52011480a859a808b07040038e1300161daa009ceab00263a94005806d0d6e41ec6c88185008901b60098ea51fb23fec5538ea709d601747564045808a01b46e7404580263a940038e13008a06140608ea71d56028c0788465154e120c20e81a90356410472f874f21363962060c0cb09e638fc2758ead01823aaa022c0990112001c709800b1b2203b402283b909d613cc7568e3f020e072451d849323263aba022cd9100263a940038e1300163a9c62885a30d6e3f647fd8755019213743b58432802701140098dce8183121406041119b2209dc74d40fb8b2a01ea075c0ed0f65028e75580f1000e384c020800b01d636440518ea90e162a32051c013014503ae21880a39d563a9400583551b2203ac0518ea681d71d042ac86c6814703c40038e130082002c21584eb09e63ab471f805d020e1b9c5cd8fb70e8202840988ea508ba135c029873c80bb001c709800b09e60172022c47100b20ecc0058a2b085e286417d85030b920112009c42f000e384c0058013014613ac2798ead1c7e07243b58f630d7a439403040139d56004c030c4311b21004e07880eb1d4e120c0038e1300820ecc005883500f63fdc35b86b90d823f645cd86a5080a004c07d8e3f09de3ab40308e5f038a06ac35480a10a361174713406187663a9c07580f10016001c709804100f61b0435284830d6e3f64202801301f638fc2778ead09d201a40448097013e05ec08c806109322b6408840619d4e120c00580071c260104078807b0d6e01a40448eaf00c204468a28ea280c3002c0038e13008203c403d86c10d4a264404f8cf519ee018474d84bb0326150445f40fb801620d47b18483012e001c709809f0e4e44442518e5f1d463ab4560852d0e920b0422e8eaf06fa3a6a075c4311c9d028e275841b144a0ecc04f8ead01d6028c02980850a062032075c0eb1e92146c75580071c26002c04f848509e638fc09484b10182373c0db87a881d711c47558dcf01e2121427b80c18112001c709800b020e072451d40a39b2213ac20d80071c2600ec0058e5f018211742388eab01f6373c0788e3f0356028c05040c1944a3d241bd860907e23aac2dc85b7077501768518e3e807f41ec4ab8480802300540a54007800e004428484fd0239004600881bb1b9d) (q (ReplayFast.packedGroup 6 0x27ea020d11d03cd001632f84c50ce200140168011012a140c02880c300821e7c7af8d5120fe140403583bd04ea09ac1a984b309de245c0648188808302542818011005a001433884c50cbe010404b879f018600546d984e4812f19c4028c05103cd010604a8503000613f404b8679104601040f340978a06004401680050ce2131432f879f018636cc41240958022090404a826307b5025604a80970bde001462c8f38812f1314002865f012a28bc3388011005a14041fa84e5077e01846b240958022009613a81e68023140c27f8095002200b426280250cf61394057809714c2008c83580290b8241a204bc67b05e20aec02681e6804b025c2f78011098a1394002802d078a1e7c2b284fd0a0215fc0124097812a00143cf85a50022140433882b9012e0ad417880b501620d9c1a740d995ee139205ac0050f3e169433884c50cbe20941f583db0a3d02c627e8393162e2bd46a68afc812f0254002879f0b4a131432f8dbb2062115a04ac005002200b428085d50bd20bd415a82bb009a079c33884c50cbe1e7c112857b0dfe1392048c6710cbe0b8c3cf4011802217bc27e85010bd201e202cc56f043e16bc2bd40118022007c02a9010802300b40028671098a197c02c879f0122004410f82d680230044002805921321e7a048c00500b21e7c0089099002a248c0dd826d0575016608081e6802300440a2810102ce0ae40168501000a131432f81e71b9a175417a832e802313f40b4801100aa0eb415d401182ce0042016c1230bda14042628243005a0fbc27e85c9199e139402a8ce70d4100b600281230f3e15cc2f68243057233c40b3835107b6333c13682430aea40c48664025819e30246a68b96800b001418b80250a02140c27f84fd0bd202d468f80550fd1001618b8025005a0014280865519a2081a016c4c50bde02c41f5805b2021001627f8025098a0014029817f09c9001618b80250a0613f432a802d00b202d433f8005047a283c11b809101b23452048c02100360c6441182f1103a11aa03cc3bb0aba305c60f8b911836103c5ae4005862e009401680b50cfe016402f84e309fa140428186510ce2131432f8201136e070c00283bb05a645442ae861f11d100b627e850106220c0426284e502420eec2ae832113fd009627e80910a0633cc2808091004a17a4016850309fe3fa42f680950c1e175418b8319006a105412f8078812b00942f68317232e024401685031fd2074c3d588010566140427f85e9063200d432a86710aa245cc04a833b188e0ee44464095862e0c6401a86550ce2465444640258ca2009442740918ca20094427802d062e0c6401a802506221944262850301221fec0d2814b1ece070c8ca812f0672337a048c2f1005a0c5c0f884ff0bd2194401281e10122140418c80350caa19c4262865f073a0d2419f837f01d2104c66f80db0ba9024632a85ed005a0c64328823f196100b604a84fd027e20643288025231e140401684ff07ea018604b80910701009627e867f004a24b41a5839b027d009633f83110ca2197c281802507f2037c03089b7232e132a06fc6510cfe197c012839907f2140428184c509fe037c27284c9232a03bc1a6909104d64332077c69d071e19fc18c8317068613bc00380ef1cf207140d583bb06623b2c73782e51df906ae1548a4881bf197c33f8651004a0fe418b802d07320c6432a8671098a06ec19d82b707964244073834d170213cc27788fb08120ab2012c5030cfe080406f8025037606ac071816903a2465c133834c804b140c100867f098a13248ca81c7025e00940d5c2051c66034c0d540df862e140c100867f0ca219c4262865f202246c48b380df232a071a09fc13f0405071e8018fed1ce5071618c8e351fda0e1a080c04d020202120e1c169068210420c2c185124107065a9814913ae2a7c6c5891e837319741f6858b0c0106ae8cb82b6834f4674190419f991e32443414197a01a056a0c9c27b06c9063e63c868e830b23244ef8b8d1b162ab20c1c17f01fe0fac0424165947a05920c0c015142505ee26389b314c214da06dc0db094e095a0bcc05f050d057e6438b9717d630ac7258c3281bf037c0db8f3282b7056c45088a30a1614040a484d9113d056e2e588a282b344540a9c5cb019d052645c88bd117e052434c85c30b9e22dc25086631511052645f88bd0292198c3f64149917e22940a484a10bee1a3c1b5889c829b173c25041498b9e22f209ec1231f59037e0e680de826319dc1e3412f83a20f52094c1c121dd04760eb8a4c80a301440ed40ef98920962013c0cf0b96009c2e484fd153e2df45a4830509420c7419083dd0b7606247f281f915e9009e2e484a116fa2a7c5ba83050bee047448f8cb906422d2401380ee823b17242508b7516fa17dc54f86190776003c2dd897b022f45ac0c44113a04e2bd2067cb670b9e044c5778003139e2a5c182832102262bbc00189cf16ce045c5a0812b019d045e2808b6682272a5c2508b6716d20dac5b185f70b863e2c5b0411193fe03ee08989d301f604444fb8569140217dc06e8c970bde065c4ed411593fe04542e189f8822b27fc50089c70b9e27f47f280ec8227173c4fe40fb81f6044c4fe89d313f204444fb8c1d1295044e2e189fe8223172c4ff40fb8b9e27fa078cfb10c32117c2bf40ef8b760eec72340ed95a2) (ReplayFast.packedGroup 6 0x1f2c42b406b810a020c03540a38146217a035c08b011a01ac41840838cee0fec04140a990421f0c409409b813620c2051c36b0f990216045808d0f7a1b7400a879880d70d8c0764023811e02340118695010a02cc035881f0fc21f3405980a310be207c40540a3811602341b1409b8116023404a87dd10420d8c3e040958116023c04685290a5625843ec409183aa3d2432d866919be13ec22980e5023d0216414882b12ca20c2041c06b0116023440f87e110be0d8c3e6406b811e02343ad40238cb6008c035868280ff020c011807e80a7343469a83868047023c044808d0cee1dcc0118c7300a631fa011c7731f8619dc059808520620a4401180e7081102163b98797011e02346548d130d8a3d2c68b40838112023403f877306ea41b4639407f802a01fa029cd35026100be017850700a501fe234869680b320cc41e85c900b2216a017c07f005e020c40d808b011e14a44304083802a020c4b1808f011614a4280881281071e743da87c080ff00bc41788150a02258c005402f805e014a035c01508d1014e00a80530f4d0166430808f011a2592029c7b50fa500be00a84690cee209a00ec16d0b9e17242e885c1003a00bc029805903ea14646b681e705fa1a740358929104a0b74781809080b3014c0b685cf003a01fc0428c61098a00bc27285c90ba21704017805903ce40dc85689b7000a0a3426286711ece0bf41ae812f0f56020c2f383eb099211e41cc81df054616aa041c2dd204607040518082810b13f403fc16d0b9e17442e0801d005e014c02c85c905fa01fc70e8d7f01e6018c0b685190662079c1c7855f231238a47159037215a38240b8808b090a072436b82a5202a38b41e4809b1c3101fe2e7892a80b3197c647807f03ea4672029c0530b9e17242e884bf02da007401785c105fa1a7402c84fd233a341440783f106ba1274057405982da014c5408d6c80a705b42e7801d005e079c2e085d10b920bf434e81f50a321fa4494806b0e6a0b7422a402f83ce17042e885c9005e35b402981f500b201fe32f851880b317242e884bf1ada07440f382fd0732179c2f4805904f20b2c1c6405983ce0d8416e821b043229fc259405385fa1a742de814f08aa40c4494809506c100be2e88053005e35b200dc01b1fcd014e32f8058805f079c2e48053073217a41b0802f043608643cf8a7c80a707440f386df05fa09e419f834703ce17042e885c90732179c0298059829e07d428c405384ba079c27184e10cb2354402c846309662cea00ec5d102da013407f81331f4a09d42e8816d009a40cc07f8085003e0a3c099817f0b9e172400e84bf05fa014c041807f12a2260c4d083ff079e388a03fcc6b00fe049c80c4083927e242c899891880a705fc064401d8ba2013413782750b82172417e80b5003e00740108053009e15ec06180e7080202a424c8083019a35e4026805308c6013c0c280c983ea1fa2054cd6d05fa02a402684010662001c0648341200e31dc68d86e919c10326338804d0c92032451284630e0a39e40c240c995ae1fa2061c2750ba2013481982fd016a007c1478083019a09bc06180c906fe3dfa064c24f0699030e2e0902d1ad902d607f8084816317e40c740af8bce18aa04bc0cb061a056a049c02713ad01e6016804189fa00d62818200806336d4088402d89fe00142628503006200b427e84e5037a10c405980350cda0104368900303ce13ec05a83b101b10106018802d037a02cc0028221006200b40f084ff006a19b40de80b30a061314272843109fa140400280d921b605ec8ca816b20260b84661804102920eec8a840418b6a0eec8a88134806b00d4018802d037a02cc0028221005a131427f803509ca10c428081e7012d00d6262802d09ca00c40de80b3204610c41e2850103ce062405a815e805b13f427f8031098a0f040208147027204842808005006a0e1403580930bde17b489785d51e720c041dd802d0642274c71e8a14806b138c27f8031098a0f04020814702721404002807900d60bc40dd912f006a0014262865f0cda3ce418d912b044a11aa049c041006213141e081470272001405780b105e2024a058d12f094d02be27f804100d6138c2808005225e00d2049c005098a197c3368d8506360864810407989c613fc0bf8501000a28f477b8d9b00f2108c77e407995ea2df463d8a46808300c428184ff000a131427e84e30cee19140bf80410916008c3b68d36808311441b6867703520ff427984eb1ee2150c1d486b302521bec28e81a3088100d675985d4806306d40578035006201046a0905480831314272803507620f842648021006213fc05780030a0200142ea85030232197c336901303b23e1c72d403589fe02bc26284e5006a0bc402083f5048606dc0bb4041806a13fc262850109fa007c0568d8105d601e201ac0af05e2131449c80b30bde024c0208035033a31f469a8c9e815f140c002811909fe02bc00285010a0613f41c28a3d1a5e02d405885ef016612346798c8b18f902d628084fd1d9a1ff2058c005070a131427281a909fe0a4c1fa80d900a6379c1299048815f140428184fd098a139401083e1076233cc0e68a330716059425f40958bd20bdc2654041a1420aea016ca27142500465378c0917d630cc5508ad4800b13fc2818011005a140404a80050082025e2ea806b8d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x7d4190900d0242089c01f80db005a027206dc5bb1032035e0a0818881ab035c4bd801501aa275a06bc01501ae275a06cc195019d035e2e480cf04563cfa06acb75153e17a4806822705ea170415a81890b3a04da04fc1c9013d034e06b8110819b2b5411589c080d731ac03586f71bc103261858618817f2c1405f85c31601031607b8485014502fe5838b05017e3e6a061c6630bf2159c4258ce90b4102fe05f8b030bf2030c2838b04818702fc05b8b02817f173c58240bd80161dd408a404582460112028c65100a2338a05dc5eb208d02de3dc800a816b18fc32e8fba8047008c85940af804614f2054c0230bb5028e0118a78802f008c00b409f8046180a04ec3f1077601c47824097973e260c13f8aac812b3a5c4ee40918b96236a045c5cb17d102262e189ee807300e4666407f99722eba037cc0100de174c5aa406f9802143c60088e30a02172c5f6801513ea06445d8406b98d645bc14c8e7a808f1a2453d4037928624fc2fb8946800300cc01b89030002133c4808e3d120d00de0458001806e240403588ad120e000434e804711ea16dc0c4856d0bf604f42a585de808f0054065803700d622b4000815b060a179c34e89010ad2011c79e8e071b0621f411382f70fe1011e4808015019600dc03588ad0002056c182886f054221f48068d4105ee089c4708193087100064808015019604d400088f51ac2325c7d880a310f9000609a8903006e24043bc83e90002003c12289a30a9640e42dd83448003240401988eb006e00540658001024213fc0a48325229e089c8c68188806f005403f8015019600cc480804702b6152c47586dd006e10dc0c38c4711c214842ab404780d622b401b8047001e01bc40c827b0121011e02380b3006e10dc27c83c5016d011e0198047120623d4149806b006e235c480801501962324267806f07a60224048c8a3006e10dc00a8577019502262b481a90bb2160c236822d0daa1872023c8f500d622b417b8037086e235c4808d55119202cc3f8914709f100de023827b1202022448185c9006d0226023827b12021f2c748805911e9011e03588ad008e235c0198089044e432404888f505e210e415988c9099e0264356409180d622b440c80468113011c044806b103222b2044c06b115a011c47a82f11202235c00a80cb0d4e23241928c7d2339011e480854b12020054048849f0bc615b402c40378f9623d2019c015012a022404b803700de00cc43e809f09fa46740a780bb008e034c06a80bd01fa102400f8e1f1c220a2c14a8e1a8067022401b806f11c2232404b886f012a01ac456809d015223d401985e9120613fc2338148806743dc070815b031a0db466a80f908b200cc17440a98bda144402290350c9a12e46688100813b025c00a807f8196467418688a2806f025c044806b115a005433b807f1206172401b849f1a8246242e8919d029e0fc40388c94806f01fc48185c911ea005404b808911922404353803711ad01fe4838677120201ac456869f0bee0274667807f11e902768c380970112027c43e88c910de0054065886b0362235c09084c709ca14441e2809d0291025e03581f51159022604a806b115a005406580890ed221f4054809711e902a603588ad012a1a7c32e89410bd6287432688e11346164446b83c50edd028e21b809b878a0e9204bc19502b502561138091802a065c065408f860a069a046ce390b05022e2e488f5119217040c485d1100e0522044c015012e005427e919c80d701ac4834087824200fa042c5ef0c71020e7d88fb90d1901fe3fc8fb080d7409c45140598b760622017c29f1dc61782011c1af005e008c3c1402f835e008c017808b011a1df41b1877e8047008c4298059004700bc03f802280a704ac00540238046023c0448053036e37b2029c08b011e39b2011c083004600540358053204e1e12035c7bd0f6a1e62029c08300a614ec2e7806b19fe1f32041c0230fca1e54044808d0b9e224c42f406b9ffa198c041405380d606dc042806b0046196c1ba80530a5e19a47a0406b804601ac146828f01ce00cc59640838b861f5a035c08b011a39a2011c0910046020c36d8089011e02346ed806b1bea406c508406b811e020c0448023012a381403580871c061a2c04d4095812201ac01180830db60754043808f011241646fa8669012a13ec2689054812b023c04486db03aa36fc0468ddb18fe02541fd86d2812b02fc062808f0112164c2d8800d1ba10246035802301060224047808d1bb6039c36d80e50949020e043806b0046028c0418089011a31cc0488f9303e5024604680891f5231cc048408380463ea4044808d18e601ac32d8083210a0e1408e8c7d0cd60f0a041c023010e01ac0418831012a2082051c06b1a1e028c4af8053010e01ac011808b011e02246e48dcb1b861a2c28080a8814701ac686408783a601ac01184970112023c6f64085811202346ea4083811202346ef8ddd0d16375a035c01500d6003c041806b004617bc33b83fb001e02140cd84d3011e02240f980af010e37d40518e04810f19dc1fd806b001e008c042852f089a021a057c08b011a1f2436e89d2810f021c33b83fb001e02140ce865b0cd208d48d840858116022404686db1b82214482b8dcb1b86020c3458687010a028e2fb80a30fc102163e48ffd0fbd020e047808d1082) (ReplayFast.packedGroup 6 0x1a0431584350baa09bc13a8593007200346708d43195a34fc69d8d1b000e124c0e480f7015d01f600c800d009a338468d8007042a31da038c26f0169019e0058867022100fe21a80188073006421a80391a66464c010c021146500e600c8435004634ec20e84311a61006600c85d10071006662b801909d6019a00ccc5700e200e4006867d0d0218ac00c8d3b00c6108c03e8427007d01f6279807c803318ec3208cbb014a00640118427084632ca03ecd531aae108462e40718cbe1a0400680390ba217040ab8019144a19f4315842708ea197432d8071001a00e433e86810c56055c00c84271a61018e2e88022807b171401140398072003462b8d25019e008c04a803d0cba197c33082790b8a020469d86171a8601f406186b70d723fec5cd80631a7e028c0d480c514fa06ec2768c77052643ca062c67d0d02067c27780c480c7121403140c5800e18ec3218cad06a6041c0b783791a5a074437940c3819e315c0118d3b227a10bc698407d8046003433e8681071e0e743a58d3f090a018c35b871921fa01f416d8c7700760a4c7ff819e80c7018c33e86810592332c19d819f0076030a040c00d1a4a018c32e867d0cc219040b680810d6e1afc80580c5071e0e740f681e51a76185c6a182db0e9603841498d3f0a6213b424281a10592332a062c6bf2016003469280c50cb6198416d89cb0cba196c7c88b1c818b089c32d81890cba18ec321865b0cc20e4c4258367140a0d3c4df8a6e8073196c3308a13001a315c69280cf012a00f432e8279000e00e40b680810d7e402c16f8293185e03141048d5f080d00e633e8681007244240cf40398cba197c330805b02a2053c27681bb052600e463b40e78a1a008a070c00d0cfa44841ce40cf98ae34ec2108423019e34c432f871f1a65033e01e800d04f102560068d1a807b34ec135800d18ae025432e865b0baa106c68d8ce1007a08cc6a140c58cb61974617865f0d02198486287111a6211f4189409598ae16b404a403d807a196c330861714261974666822b185d02562e28067807e008a024c3e317a5009e5758ae70bee2b8a006c63b0c86009c024834f072e0032024c02704c60252013c26d04ee02542e28023004e105c0334027801a009c897810e804f025413b804902da009c69d4049812a171400681e90091028e33e865b0cbe1a04330814f0145003604a85c10019009e139859318ae001c67080f5217a1adc7f08cb4801b02542e2802304ee09b401380c50b2634ec62b800701ea10840678d331a5a169c2798d43195a121c00640cf85de2942013c027018a0744173838a804f031432d8026818b03140b480950c860da2062c63b0c86031416082bf069d031604a86430cbe198408182630b8a3e1401181fd1f9603a420b827700cd025632d865d012a09dc13985d519c2315c01e80c3885e10a46998d3b122234c204ac2770129028e8ce819e812b197432f868118ae174469d8023084610846988d3307e244fc448847880cf315c01fcd3b084234ca013ca3d1a59008e07e803f004e008c0798b431756143c0a44027807e005401185c313a1008e01180270146198c2c9803f0b9e3e644638d08804f164c07784a1118e019c13d8fbd004e028c5218ce515e1019e0118593118e128404a803f0b96033c4258d590c35009e05180ef0942009c5788fe51535009e061859301de231c25083310146198c346868f0396009c0fb8c4b2302186c0338ce91f660312061c59301de231c00a80a30cc6093434740a3802a27640138b770046025401f85cf0af21282011c0e7019e03e4011911512f9008e06781130f12008c01f8c7b0b9e128407085f90c36331416c80c306e23ecc0514113819e445407cc023002a27644a4803f0b9e38c42504023807e03e434c80030046276433185cf0162128207ec501007d008e01f850f01f2000c0a4801d094203f43c4897d0bf2198c34786190d1a072c011861a81fb056401f40f992d6039c0678015222a270a070c5670bf2198c2cf848f1979025601f814d002a03e407e80e1012a270c2f78cff129103f604a89cd01fa17b44e980f1019d03f630a90b7007d03e64ec809581f203f404a80fd01c2044c4b58d6115e1044e01f814d01fa33fc01f85c312ee3f944ae40fd8cf600fc1fd85ef094203f40898b3716b6170c3428e50822704542f78b3d007e14042878113029104562b480fd007e19ec1fd84a10bde17dc08a8b311f62170c59a8d71106e14fc50f4115807e19ec1fd84a101e317dc2b480f082272d2c130877481fb141c01f40f981ce033a079c5c3007d03be2e7803e81cf172c01f40e181c200fc33d83fb094217bc0738b3d1f3a141c5af40e781ce19fc070882306ce00fc33d83fb0bda170c46380cf094217bc71b818f1c7a325c331845f1669039e01f867b01c20fec2e188c7094219fc5bb8b6b0cc6063a070c03f0b96033c07380e10b8618a433f818f0cc62dac4bb8b7f1531039e0a6803e81c300fc0a9800313b202565bb8d6112f9024e04a8110807f2a7c5be8113007e000c049403f8006275c01f8f9112f500fe01f8b7481ab1a2409380d8807f00fc48f80d50942000c4eb8a9f1a222d245be85f7220a001452340d98a06000201fca9f01aa128400189d7007e25ec06c8b7501bf45ac02c40d981b225ea01fcb750006275c18280d50942)) (q (ReplayFast.packedGroup 6 0x1c207ece63004500a6302869d0bd200a42e4801105ee17a42f9909300e100a6014809480e3310c0388b27204e2b8a07dcf91002101c603880fb182d01c60388c4320e200ca038c0710202005407e89d2820307b40388bd315c6000479885d680e301c45718c43000a1c5c53b4071802a274c4d68071002208ac5ff407180e203ee0fa80fa80e3172460b8c43187e16ec0c483a100e103ee00a89d301f603f621e830d15c503ee281893f15c600544e9830518b6000207cc9b1135a17dc4da40e78002136407340b1942a02c450940f787763c62079ca250e5903be7f1803281c314d401940cf81c200ca063c5310065020626c802280d7274c4a889c101be284a012c1ed004a19ec17882b521220aec056867903ce04041ce85d1058e17f40d980c70465004603580fd00d602040678b1d002200cc077850918760002067c93501de033c27e806b81de0c7403580011812020458e8c3301ee03cc008870f09fe008c2aa84af003a30ba079c0ef00d603cc00040cf95aa34445e2406b95aa03bc182806b0a0630cc0198c0915aa020458e8bc505e607b449a406b80d624d428180ce81e724d409380f2819f32e45e2408195aa409c619406b80222c7419483928023005403581f503da0042035c01503da0004502802d178a04ac079401195aa000460480f7098e268433b883f002213fc49c80810ce2328403f80cf00d6403c087406b80d63ffc652817a810329bc5028305134230cc6368c2a80c719441ec8d0a8023004408188f501ee2e5c6a684ff004500460318c3314de19941b98553200228b40084063972e30cc04088f501ee42fc07c84c509fe0074272806301f630ba081c9a1020602046194103963a29bc00a8a050fea4032040c9a10e362814182900d03da2c741948081072103f627e8bc481f7131c3d8853b122e10dc35883c509ca03e60908147061a281207bcbc5002a2eac50240f3861a2b52077c0151409021e806830d044e021a006c00d02f103a6006904481c3003450e40d5801a401a067c00d1e8103260068a7e818b003487640c3801a3cda05bc00d073102d60068ff2815700347f540a5801a3d7a04ac00d0d05024600686588117274c502902f0f95020614a835e80ff00346c0828680df12cc011406387e2436c27180aa8067018c2e180950066173c5f88023011629a45ef4033801a01bc031807f0b9e172c34c8095002a008c019808117d227c404882c31e6e07d45c58d4d17c1024688a89948103025400a80630b9614042878507004602444f68abd174e3cc446d407f80fe018c2e78b0d014a2c2c04a80230a0e0204584408987c20fbc496407f802a01fc031808900fe018c2e789f100de331403f836b137902c62fb89d2812317e464383d1016d01fe031850f00fe3e44048407f8162022c05a8033005a024403f800b02561dd419283d3044e1e445c4407f816a00cc016806f00c601fc0618b3f1759030e5d580b0816b022c4c780630a16008c53485cf132902c6037902702b50246048806f204e2af2052c5c300c502562e980628123172c031408b8a0e018a03fc5cf00c702540318b8d00fe2fac019809107a6022a048c07f17d6325c5fc408b805a2eba03fc5c917fa01bc031807d1719018e0318bfd014a2b1403f8a5f011645f4587408b80de2b1403f8a5f06e6018c5fe803317f2022c63889968117003434e85e70d0602cc81982f71fba09d419a407f801a018c5fe85e7006601fc34e86830116265c05982f71fba208a045c00d00fe018c5fe8bf90d3a179c3418ac504fe35844f982171a15018e019806317d6003c04883df00de17ac1f28bf90bee265c30a8ac504fe022c2dd823319120b1468c408b804600342fb808b1e862c3c1b58bf5015f18c4347409180de2fe42fb803300c62fac0078997012215946268ac481232b140318beb0bd616441138090811729a45f1406380de00cc031808a8123005480689f280c701745fc40398956008a019c0330a1200e201fc3d100c500ce01f80390066024401f80390066144c01f88cd007200cc432801501962ba42e980a387a2008a01fc0af007e00544f9816d014600540aa803f0c6e2eba057c4fd0071028e498803f8a0e00e601c85cf007d00e601c807f815e2c3a01fc03f158600e403f8b0c807f00fc01c8b0f0072005401f8a85123627141828cb90a0202fa01fc0a3015e01bc1c9803f095e0322057c06f204e2b12051c03901da2c2403fd02700dd00fe2e98022807300e404a803f002a27cc4988ac5060a001403f4095812a2ff456280a3014b17245f540a3932e00540ca89f2812b265c00a89f3012a2fac5fc85bb031245ac562409584564034562403f807200fc52f8931002a03544f9408b802a27cc7c88996807f00e400a803f13e502061d0806e80fb1734011826900b101c62e68022807f24c452f8cd3175d00e6283850f0ba6008c00a8501007203ec497800b15d20f445ee40398a02174c0118015007200fc534801d13e100fe00a85d3004600fc00e8a69011500fe00a85d3004629a400e8191175900e603785010ba6008c2e1818b11ba0e8446f40198cc602c2006c039001a19f4340862b00e2006432e865b007e175413782750b2605f403e4071810200e400c800d0cfa1a0421a862b0072006431d865b00e1020627580390032003432e867d0cb6) (q (ReplayFast.packedGroup 6 0xc01e8031044e006c00fcf8f0021007628184fd000a00b4100400589fa140c01884c50036140413a81e70082170400f807f0bce000400e84ff000a28f41c28d9b008e138c27a8252808f418c77b81411df1007e28080410002007400d8031002a14040088227003e02340a84041802a1404018801b002213fc262844904360864020806b00c235840384041803613fc2808d3d1b0a1752018c015009e01542808069005a005401e8041006213fc0028503000201b48aa804680db04dc0698db480d3140427f803100820054027805500d201ae4d88137133901a600d80150a0213fc0188041009e015407d8061822204dc50940558a2a0422027c0790a02006c0208031002213fc00284fd009e04dc7e38a13201a2b9a020c5030a020564002850100360054018801109fe131451e83851cfa060c01680690b8213f402081131fd2020c6cd813d027e3bdc1ae8ef88083043c0888d5f133900c628180410242140400a80550212001401840578aba044202ac0050a02022a027cde30221010600d8501098a13941e2803582020042018c55d0061006e280801b0a06000426284e50b0e13fc27e87a50b920eec00284311a7a454406a811b2355006e2e48503003601042cb803507d2140427f84c50b1209d40f380c900da0624119822f04d6013a020c03507d217ac28085030036016c27f80570656079c020818904d603cc119822f009f05c400940358a0213fc02784fd077600d409c8147003600140308d3d0b1209d411c814522560322027c58f003500d600d80351ac6140c280812109fe001427e82010006015201ac2430037172402784ff0a02006c2f583e909fa46344d181890c8e418c03890130a761cb421b8128803713f4035801b0069022e1c28a3d1df901ae280806b01b1022613d817880d713fc0b68501000a000c00d85bd0242015488085ed028501565f7811500d5006e0a381210a0200b400280710b7606242b681150035013e002817480830014262866d211602ac05283270635007e0a489ca803701c44a889c101823132002c08b0b96140c045801b07d20f9c00080410ce20014084801d00aa0eec7658d3d049608fc2c380b48037007c00a8671098a013c04484e5003609ac29240898116007c0008041003a16ec04880a70112013c00a84c509ca052c00d8167016e243a048c4fd011617ac27f85f1045e03da044c67b048d01561ec8223051d013e27f808b0b9213f400f85f10b7608bc78380f70bd60cac079816f1b4d007e04585cd0122022c0448055003e17ac6c6401f89fa00140458055009e007c14783ef077605147658d4b08c6025a044c089011502462e4808a8083022c002804109fa024402a811f024602ec0bf41238b9205da048c08b008202261f788248083022c33884c5023e140c09184fd0f4a01042e484e51d160eec0448a330a3a113c0484123824604e4020418389fa08020bfc5c9077504a66ae8557183d048e281811f011600540a585c9025211ec2f58e7709fa089c0288122828b3c146d181411e1504a604585c9024213f40028015025205140888f9d142505161868969151e33fc573411f8b9a022e00a808a811b047c046408b8a02022a094c14513bd022e09484fd000a1314045812112a20c344b441778aba05dc4ce4129800a131427e850102fe022e0c18129142a155c838853b018e10dc0454183802204440ca80ec82ff140400284c509ca0f14176411f89fe047a0bec1370ab905ee0ca801082f30624038822f1f7905de58b8cff1835036e00a89ca80fb01f400840338172036c01940dd802a00f206dc0db01ba371a0aac1551e21057e2848108828b0c3455641098a0e07d40af8015028a141c0fa8015015e00040b2801d02ee08bc11981091c5905de00a8165064a0c344b485bb019902be283869f10460d9c00a803d00520594186832115d6009c057415f83ea07ec1ab40b1816203e4115815e822b045419041719e0e05be0a08f0e808b011416741658a0e005427e81f503f246720afc07101f20a740134159803a00020abcdef1dca0a6c74241559e2e148473741538a76031a0a8c9df1f22260a0a2c50909fa244c4f4919d09b62fec0d684bd02890476058811c829305244e0414d8172031a0a4d027142905160c38032804710740114141883e008a09fc421004504f6211802280ef01dc011407580ea008a09bc4af004500ce2998032826b14e401940dd8a9a00ca06dc54f006502e62668032813f123c04f40518c8a014204dc5cb01b5021655a8ab8810713fc0c1401d802a0072022c57d017100f64e08a15007a284c0149027139500f60228011142a18540428071016200f40c48663190e0374041911a807b026c01e40dd8bde037204dc6150162011400880711f6210dc6378c970136277a042c071142a011401980110bee3ec421d808513bd01162e48a130b76011450a80710312277c09a81370222320c1bb4137895a460209ace4b006504ce50c91a482471a8404a4045942a048c02289cb204e2702091c5c9142601c409180db1395048e2e48123071e1a844a0412f9eee008a08ed02f00e204bc038902f0b760472098c5bb002104be0588fbd031104a618f8010824f201c011411f879e008a08ecf730021045618283031451044e4ef822b1305043e2548022820717240084101992e) (ReplayFast.packedGroup 6 0x4001803d0022013c0248019008e2ada00cc0110032013c01281f50002174c02040258002000c024803d004a2e0c2ae85d31e8d0096000866b000600f40148699004a2f444c48f9104fe01545e1404f8002004400c866b03ea07b401e80290d32056c0278053004a23fc43d8f9104fe23cc02ac0631281014e00085d305a21572027c001008f15742e981368023000400181f503da00a434c800b01da011c476812b0022137c00485d31726028c4a08c0a808f00040fa81ed007a011c474804f0bf2170c472404f800207d401e81ed11d2013c30c85d305a1013e00081f5007a07b44748699004a239c43a818f04fe18b459240478052000c798800a8033000400c803d0a0900660fa81ed007a00a400c8047120a23b47ce88cb004a21fc2ae8f91026e173447b40478052006400181f5007a011c027800b17b23e447ce898d004a2e1a027c0290256137c01a80a2808f000400c85cb000600a45388f6b178d006600081f5007a000c00c80390ba6170c023804900162efc5e185f9026e3c62024cbab0051011e00085c30ba6006401480031f2200f402380491e622f2c4c48127004a2e0a024c00315b62adc4b3856718ca00945554047800607d402080ed026e020478c85f90109010600180291e6205f4005401983da056c000803d03da07d434c85d30b86011c33283730082239400c88e8808f00040f6803d0d32226c00c88988083157434781370f1d00fe2878000807b07b401a800303ea062a012c0010d32009406140398b96000201bc507000100d62e98000805300042e98003002a141c0888029026e00d401b85e713ce17ac50180a3192e274a01bc001002a141c2e980290b9e024a01ac0010ba600542838111005204dc00185cb0b9e280c4f380a300021a643b780ce805f35fc09f8e248053000400a850700ad007e29f80b880370004334853b0a7e13ec51280c6802f014c0884011825605ca007c5c3000100162e780018006005400080170c2a047406e8001800a006c00789690052005c55c807105e2026c0088aeb00023e54113827b056610e404c8aad003e1ab200dc01b0003003c55c8001196e246200dc00f005203b400b831d019a0a4c2e6801a8053057c002400f860a003c1908001000a0594887400f80020c74047802f002e003c014898a805f003c00b80011a22242c014d00d04561434008801b826e00d2007c0290a1a004400b8615026e020402486188003005c002801b03ea00bc07687d515d600040078bef003e02b47ab8555017214ec06380ef0b9a04ca000c02f15722bac00281f501da005c0088001155a007c2aa853b006e14fc21b814c806f0f4c3584001803600bc55c800505e21fc411381ed1e360002017c01b010e00140fa81ed002e18540008f31001601247288b848053001400b809b00e1006e002815f003600d4038802f0052005c30a801b01be01aa01ac5bb002e18540c4822f2302116a017c029002e05f407640298b9a006a00fc0ed095a2ab200dc01f002208ac4b4898b1e62039a00bc01b0b92005c00d8005005200546b54017803617442e48016803706045738bd700aa2b9c00d802f010e0602017c02f00222b9c00a8a131f8e4032017c01b188a003c2dd8189005e01c200dcba117ae01c401a80110d4e006c00a8fc68037006c01a8005015e171404e401b974201c45eb803500221a9c1138c45000a0624117801b1f7a0bc41b3827b219a208a01ac071000a00d440c85bb011100d66228059005f26c48ba827f15cd006e0c4822f1f15001601a801b000a0604663830d15cd005e0408010800b006c002801500f1001601a801b005e001400a8148800b01c400280370bee005a01bcd1115d5005e0968325006e0dac3e88cb915d20494183860d0c6a012c2ee83a32152005c7fb90a5147218c443581990d1900de3478631197100160388947123200dc1b5882d03c638dc3498187086e0012017cbdb1572409c05f401b806a00fc00d803917b62e945758b2f007a26d403882d5009e00bc00a80b1008d00f65758015142a4034113803d05a601c46aa80110bda16ec06b82b4807b0e545974039802a01c401c801b007a409c556403d807a0044078803e807b00fc2fb8039007a006c02089df155a260c18285ed06be09ec6a4861a808317dc02086188073006c01f80bf15fa2a3c00a89cb1e62000403885f70c323bec01c8517162d00f601e801b15fa00fc06d8a8f201a08ac03e403d80e23c4c01f4027814615fa00dc015004e006c043803c803701c400a8027007e00d402e827f023a01840348b2f00363cba034c0690ad204c2034c027007e17dc6264061822e01c202ec071006a03e401f8027136a25bc00a895103c601ec05c8e37086e054c349404f80e209fc80b907d12dd009e01a803f009e25a40138e2f151d013e007801115d600fc02e8070807f00d462280351656409c5734035807e172401a403f802a00fc4e58a8f009e00fc036896f017e01840348afc80db00fc00a89cb00da2a3a03cc9cb017e24746888a8e80db17240bd406987a6040a030c3c50ed900fe01f8bdb204e2ae201fc5c9007e004202acd111285013e492830c808f037c00840418b9a00e2018c13f1c863892016c1550b0a04fc7868e6b0a423c2200ec023027a367a00dc22b0261001629d80e080071404002801d09fe)))) (q (q (ReplayFast.packedGroup 5 0x9c0028035001e011c00d8029009201140318f910ace010c632807f00d1012601a812e808f005402a8359026e186200bc111002e1a22013c037006a011c002802702fa30c2013c037006a00140248085011205b40138003008201fc041895b14b6028c2b540839abe3dac4c6407f800601fa024c0470092003203fc00f006e00542f780b3010646a423c913907ee45c42188e0f04ca01fc13c4089806a022401f88f6811300fc001808111b1009e01a8085002a281c2b380150006009c4f54085806a003c0428003007e234404088ee810f002c0be8bca810b003c00a8c27141a000c5e780a30ee900a601f8028803f0204531401b803e006a008c015002202f2028c01100a1020e0088cf280ff0044246407d80220bfa03dc0111c6501e60088e8a80ef004417740758022434a038c0111fd10006335800080db004458a406b802202fa034c01115f5019e008838880c7004458d406180222c4a02ec0111155016600888a680ab00444e4404f802222a2022c0111641010e008896c807b19d4000400d8002174c000850f0022000401e80010b960004006800300aa3c1402285c3009e01bc13a8042809f2894275804f08ed010e7428055001a000c78280450eda06a4026826f04ee37bc0038ee502ae010c3758ce918f621fa02ac00300aa38a42188da3007600042188da3035234f400686750b960fc422e805901d637ba027c1b7009d0166239809480ab000400a8d3d00a63c143398055001a172c2e18a250006011423b80e91eb5015e20c80031a5101560908015001a032c69e805300de013413a82771bde09bc7428ee5000e010c3448ce880a704ec8b880010ce6161c055404f82aa0382006c0110002005401a800d009e454469e816d0006141c6948fe90cea0254029858d22e1014e552806e801b000400881cf02da141c6798fe90f5637bc7198ee50006014c0d48669009e368c01a807500ee34f427484f3028a0f1433a803907e2117406180a1001a031436386c31d0a055c76586af205608341418c970461014e008816d0401013e0008507000205b486a804f04de001a027c01121a639340b690cf03a23bf419b8fe901fe33cc3d18e6f0216074c78b81bf009e3a141388aaf0e8e10ac04f8f0a809f0cdc372825a809304dc5d14047800600042e5800b1816028c00085c3190e304a020c001002200f6283820080530804008c03f0002174c2e585cf0006004400a814f007a38a4020813700522adc56980a3192e2b82014c03d061a00a2020c003007a00dc0148637001500f600085d30b9e000c01b800f00220054033886910e20434012c137230100660518c868023) (ReplayFast.packedGroup 4 0x1c1c5cd830f1bd637a400fc0230019006e01f8040803300d41de801b0831005e004801b002e00646c7401b807e01c200cc00b006a13ac2798009007e0cc400a872f00ae10641cf80171b3a361c6d28d7f009601940e4810702c61b9c054820b041a001c8488d92802f00d401084188013002401a800d027a005c0028035144a13ac001814d04661dbc1088f06802f00d4004803f00e21cba004c00900e600fc01a8015002e00ec006806f00a600ba00bc035002e04fc0064017802e13bc0058e49001201cc01f803506620054006806f01ea014c712803102c1005e01c800900e600d4001806f002e00f41f8846f0129005e0058cfb1e1a01cc01f8035002a00340379171003213a40b480168033002c71280f506623924018870102b9005e8048018801700e4005803f002e003c00d816b0236079c26180d48037002c01f811909de13cc01a8037002e038c06880e500de00cc082802c803300b409a4017801600dc03a400b807200fc0058005006a009c0078037002e013c02c802500b9005e0058035004e000c63d889701022252005c037006a000c00b8019003e002a00cc027006a003c00d8556802f006401a8027001e19941b7801700361a4200bc015006e000c00b4019806a00dc001800f00d6010c036801900c1010e001806b006e)) (q (ReplayFast.packedGroup 3 0x29f402d802b016a059c268890f121a00644d581dd00cd0016003801703ce00fc01a8015000a014c03740058012001c6bf803d1b1e079c00b8005007e00d40018015007203f40618011002609b410e8d971b260a544a68087025621e2009c007000a00fc13c807700f500460038017000a0024008827900fa004a008c009000e363c00b8005007e000c00a826d1b2e08746c98295002221ec4c4812b129d004600a8003007e00448c0887f131a2eac4a94011807e00d4001801d026e004443a4007886200d4137800704ee005c00d80211dc2007c76f4021835200d40108e81003e39fa010c03f006a0134005833119d2) (q (ReplayFast.packedGroup 2 0x14400380790022000427380a5000636741988d7f09e6361c08384eb1b4a07240b186e7173625145128da10352003422087410b0a06dc6bb400380060ec402f8753037235ca008c005006a000c03780110b1e0fda008c01500de17942c7805f22722e041284007807e002c01a8005044e014400180151a52) (ReplayFast.packedGroup 0 0x1b800f000a09d40148009001600d4002803f044e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33731 : (runProg 6 (evenMask 217) (s33731,get4 s33731 0) p33731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h92 h93 h94 h104 h107 h108 h110 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s33731 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4510 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z807 80),(R Z5402 u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1771,(R (R Z5837 u60 60) u127 127),Z1771,Z1771⟩,⟨Z2842,Z7019,Z2842,Z2842⟩⟩,⟨⟨(R Z166 u20 20),Z4787,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1044 u23 23),(R Z5509 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1981 7),(R Z6084 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R (R Z7524 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4899 u60 60) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5612,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6428,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3491,(R (R Z7741 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z5260,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨Z1585,(R Z5713 u117 117),Z1585,Z1585⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6740,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4647 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5425 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z5853 u117 117),Z1825,Z1825⟩,⟨(R u116 Z2905 116),(R (R Z7128 u28 28) u92 92),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z269,(R Z4820 u93 93),Z269,Z269⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5531 u93 93) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2024 u104 104),Z6168,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3315 u127 127),Z7587,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z440,(R Z5010 u60 60),Z440,Z440⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5644,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,Z6508,Z2310,Z2310⟩,⟨Z3551,(R Z7771 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z647,(R Z5301 u60 60),Z647,Z647⟩,⟨(R u1 Z1663 1),(R Z5750 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z6842 u28 28) u92 92),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4691 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),Z5448,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,(R (R Z5870 u117 117) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2952 121),(R (R Z7228 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4849,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R Z5562 u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z6232,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3359,(R Z7624 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z480,(R (R Z5053 u117 117) u127 127),Z480,Z480⟩,⟨Z1379,Z5666,Z1379,Z1379⟩,⟨Z2411,(R (R Z6560 u28 28) u92 92),Z2411,Z2411⟩,Z3661⟩,⟨⟨(R u7 Z716 7),(R (R Z5338 u60 60) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5775 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6920,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨Z88,(R (R Z4731 u60 60) u127 127),Z88,Z88⟩,⟨(R u84 Z950 84),(R Z5487 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,Z6004,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7324,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4881 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1206 u23 23),(R (R Z5581 u93 93) u117 117),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u108 Z2166 108),(R (R Z6362 u28 28) u92 92),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3417,(R (R Z7690 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R Z517 u43 43),(R Z5227 u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5693,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u80 Z2490 80),(R Z6636 u104 104),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3824⟩,⟨⟨(R u80 Z787 80),Z5374,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1746,Z5820,Z1746,Z1746⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z6982 u28 28) u92 92),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4459⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4548 u60 60),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z811,Z5409,Z811,Z811⟩,⟨(R Z1789 u43 43),(R Z5841 u60 60),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7058 u28 28) u92 92),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4793,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5516 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z6120,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3230,Z7531,Z3230,Z3230⟩⟩,⟨⟨(R u1 Z392 1),Z4926,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z5625,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6452,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3501,(R (R Z7748 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z602,Z5274,Z602,Z602⟩,⟨(R (R Z1603 u93 93) u127 127),Z5725,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2590 116),(R (R Z6769 u28 28) u92 92),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z4205⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4659 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,(R (R Z5429 u60 60) u93 93),Z869,Z869⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5857 u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2922 116),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z287,Z4833,Z287,Z287⟩,⟨Z1108,(R (R Z5538 u93 93) u117 117),Z1108,Z1108⟩,⟨Z2041,Z6188,Z2041,Z2041⟩,⟨Z3320,(R (R Z7591 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z453,Z5018,Z453,Z453⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5649 u117 117) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6524,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3611,Z7786,Z3611,Z3611⟩⟩,⟨⟨Z652,(R Z5306 u127 127),Z652,Z652⟩,⟨(R u1 Z1674 1),Z5763,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2646 116),Z6848,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4702 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),(R Z5453 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1898,Z5960,Z1898,Z1898⟩,⟨(R u121 Z2956 121),(R (R Z7250 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4857 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5566 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6252,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,(R (R Z7646 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z486,Z5196,Z486,Z486⟩,⟨Z1386,(R Z5670 u60 60),Z1386,Z1386⟩,⟨(R Z2427 u43 43),Z6576,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3670⟩,⟨⟨(R u7 Z723 7),Z5349,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,(R Z5779 u117 117),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6929,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R Z5493 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6028,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7333 u28 28) u92 92),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4886,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R (R Z5585 u93 93) u127 127),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6380,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3425,Z7697,Z3425,Z3425⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5233 u60 60) u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1554,(R Z5697 u127 127),Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z6664,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3895⟩,⟨⟨(R u80 Z794 80),(R Z5380 u60 60),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1755,Z5825,Z1755,Z1755⟩,⟨(R u126 Z2813 126),(R (R Z6993 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4584 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z5413 u60 60) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R Z5845 u60 60),Z1794,Z1794⟩,⟨(R Z2876 u127 127),Z7089,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4798 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5521 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z6132 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7546,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z415 65),Z4949,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R Z5631 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2279 108),Z6468,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3519,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z615,Z5287,Z615,Z615⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5736 u60 60),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2611,(R (R Z6808 u28 28) u92 92),Z2611,Z2611⟩,(R Z4246 u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4671 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),Z5433,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1859 108),(R Z5861 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2941 57),Z7145,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,Z4839,Z292,Z292⟩,⟨Z1121,(R Z5544 u93 93),Z1121,Z1121⟩,⟨Z2048,Z6200,Z2048,Z2048⟩,⟨Z3325,Z7597,Z3325,Z3325⟩⟩,⟨⟨Z462,(R Z5034 u60 60),Z462,Z462⟩,⟨Z1341,Z5656,Z1341,Z1341⟩,⟨(R Z2342 u110 110),(R (R Z6538 u28 28) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3635⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5310 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1689 65),(R Z5767 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6857,Z2658,Z2658⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4711 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,(R Z5463 u127 127),Z915,Z915⟩,⟨(R Z1918 u117 117),Z5980,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2960 121),Z7259,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4863,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,(R (R Z5570 u60 60) u93 93),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6264,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3384,Z7652,Z3384,Z3384⟩⟩,⟨⟨Z490,(R Z5206 u60 60),Z490,Z490⟩,⟨(R Z1390 u92 92),Z5684,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2451 u127 127),Z6600,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3694⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5358,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1726,(R Z5783 u117 117),Z1726,Z1726⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6965,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,(R (R Z4413 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4750 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5498 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1957,Z6052,Z1957,Z1957⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7367,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4890 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),(R Z5594 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6404,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3441,Z7712,Z3441,Z3441⟩⟩,⟨⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),Z5247,(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1563,(R Z5701 u127 127),Z1563,Z1563⟩,⟨(R u121 Z2535 121),Z6708,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4002⟩,⟨⟨(R u80 Z798 80),Z5394,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1759,Z5829,Z1759,Z1759⟩,⟨(R Z2821 u117 117),(R (R Z7000 u28 28) u92 92),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4633 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z5420 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R (R Z5849 u117 117) u127 127),Z1814,Z1814⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z7108 u28 28) u92 92),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z247,Z4808,Z247,Z247⟩,⟨Z1082,(R Z5527 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6146,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),Z7575,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4977 u60 60) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5639 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2294 108),Z6492,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3545,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z625,Z5292,Z625,Z625⟩,⟨(R u80 Z1642 80),(R Z5742 u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2630,(R Z6834 u104 104),Z2630,Z2630⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4683,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z5439 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1876,(R Z5866 u60 60),Z1876,Z1876⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7185,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z296,(R Z4845 u117 117),Z296,Z296⟩,⟨(R Z1127 u94 94),(R (R Z5549 u60 60) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2054,Z6212,Z2054,Z2054⟩,⟨Z3352,(R Z7613 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z473,Z5048,Z473,Z473⟩,⟨Z1359,Z5660,Z1359,Z1359⟩,⟨Z2347,(R (R Z6548 u28 28) u92 92),Z2347,Z2347⟩,Z3645⟩,⟨⟨Z683,(R Z5325 u60 60),Z683,Z683⟩,⟨(R u65 Z1698 65),Z5771,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2694 116),(R (R Z6891 u28 28) u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4722 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5471 u60 60),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R Z1922 u117 117),(R (R Z5992 u28 28) u92 92),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2964 121),Z7291,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4867 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1202,(R (R Z5577 u93 93) u117 117),Z1202,Z1202⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6284,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3390,(R Z7662 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z496,(R Z5220 u60 60),Z496,Z496⟩,⟨Z1459,Z5688,Z1459,Z1459⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z6612 u104 104),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z3756⟩,⟨⟨(R u71 Z746 71),(R Z5362 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z5787 u127 127),Z1735,Z1735⟩,⟨Z2735,Z6974,Z2735,Z2735⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4779,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5505 u117 117) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6064 u28 28) u92 92),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3195 126),(R (R Z7502 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4894 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,Z5598,Z1224,Z1224⟩,⟨(R u107 Z2233 107),Z6416,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3447,(R (R Z7734 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z577 80),Z5255,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R Z1577 u23 23),(R Z5705 u60 60),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u121 Z2548 121),Z6723,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4044 u60 60)⟩,⟨⟨(R u80 Z803 80),Z5398,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1763,(R (R Z5833 u60 60) u117 117),Z1763,Z1763⟩,⟨Z2830,Z7008,Z2830,Z2830⟩,(R Z4498 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z808 80),Z5405,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1777,Z5838,Z1777,Z1777⟩,⟨(R Z2848 u23 23),Z7024,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u84 Z179 84),Z4788,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1046 u23 23),(R Z5511 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1984 7),Z6092,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7525 u28 28) u92 92),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4901 u60 60),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1239 57),Z5614,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6432 u104 104),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3495,(R (R Z7742 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u108 Z587 108),(R Z5266 u60 60),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1600 u93 93),Z5714,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6741,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4648 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z5426 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z5854,Z1831,Z1831⟩,⟨(R u116 Z2909 116),(R (R Z7129 u28 28) u92 92),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z270,(R (R Z4824 u60 60) u93 93),Z270,Z270⟩,⟨Z1103,(R Z5532 u93 93),Z1103,Z1103⟩,⟨Z2035,Z6172,Z2035,Z2035⟩,⟨Z3317,(R (R Z7588 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z441,Z5013,Z441,Z441⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5645 u60 60),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2313,Z6512,Z2313,Z2313⟩,⟨Z3608,Z7775,Z3608,Z3608⟩⟩,⟨⟨(R Z649 u93 93),(R Z5303 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5751 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2642 116),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4303⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4693 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R Z5450 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1894,(R (R (R Z5871 u60 60) u117 117) u127 127),Z1894,Z1894⟩,⟨(R u121 Z2953 121),(R (R Z7238 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4852,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5563 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z6240,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3372,Z7631,Z3372,Z3372⟩⟩,⟨⟨Z483,(R Z5054 u60 60),Z483,Z483⟩,⟨Z1381,Z5667,Z1381,Z1381⟩,⟨Z2415,(R (R Z6566 u28 28) u92 92),Z2415,Z2415⟩,Z3663⟩,⟨⟨(R u7 Z719 7),Z5340,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z5776,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6923,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4732 u60 60) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z5488,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,Z6008,Z1931,Z1931⟩,⟨(R u57 Z3029 57),Z7326,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4882 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R (R Z5582 u60 60) u93 93) u117 117),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u108 Z2177 108),(R (R Z6364 u28 28) u92 92),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3418,(R (R Z7691 u28 28) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R Z519 u43 43),(R Z5230 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5694 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R u80 Z2499 80) 108),Z6644,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3854⟩,⟨⟨(R u80 Z788 80),Z5375,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1749,(R Z5821 u60 60),Z1749,Z1749⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6987 u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4462 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4551 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R Z5410 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),(R Z5842 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7062,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4794,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5517 u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),Z6124,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3231,Z7533,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R Z4935 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5627,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z6456 u28 28) u92 92),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3503,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z606,(R Z5275 u60 60),Z606,Z606⟩,⟨(R Z1604 u127 127),Z5729,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2596,Z6773,Z2596,Z2596⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R (R Z5430 u93 93) u127 127),Z882,Z882⟩,⟨(R u108 Z1853 108),(R (R Z5858 u60 60) u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2928 u104 104),(R (R Z7134 u28 28) u92 92),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z288,Z4835,Z288,Z288⟩,⟨Z1112,(R Z5539 u93 93),Z1112,Z1112⟩,⟨Z2042,Z6192,Z2042,Z2042⟩,⟨Z3321,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z456,(R Z5019 u60 60),Z456,Z456⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5650 u60 60),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6532,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3613,(R Z7790 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z657,(R Z5307 u117 117),Z657,Z657⟩,⟨(R u1 Z1677 1),(R Z5764 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2647 116),Z6849,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4703 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,Z5454,Z908,Z908⟩,⟨Z1899,Z5964,Z1899,Z1899⟩,⟨(R u121 Z2957 121),(R (R Z7251 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4858 u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u71 Z1172 71),(R Z5567 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R (R Z6254 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,(R (R (R Z7647 u28 28) u92 92) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z487,Z5201,Z487,Z487⟩,⟨Z1387,(R Z5671 u127 127),Z1387,Z1387⟩,⟨(R u107 Z2428 107),Z6580,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3689⟩,⟨⟨(R u7 Z725 7),(R Z5350 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,Z5780,Z1720,Z1720⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6931,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4747 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5495 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6036,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),(R (R Z7355 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,(R Z4887 u60 60),Z334,Z334⟩,⟨Z1212,(R (R (R Z5586 u60 60) u93 93) u127 127),Z1212,Z1212⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6384 u104 104),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3427,(R Z7700 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z540,Z5235,Z540,Z540⟩,⟨Z1557,(R Z5698 u117 117),Z1557,Z1557⟩,⟨(R u57 Z2515 57),Z6672,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3915⟩,⟨⟨(R u80 Z795 80),(R Z5381 u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1756,(R Z5826 u60 60),Z1756,Z1756⟩,⟨(R u126 Z2815 126),(R (R Z6994 u28 28) u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4587 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z828 1),(R Z5415 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1802 107),(R Z5846 u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7097 u28 28) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4799 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5524 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6136,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7567,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4950 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5632,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2280 108),Z6472,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3521,(R (R Z7756 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z620,(R Z5288 u117 117),Z620,Z620⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5737 u127 127),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,(R (R Z6819 u28 28) u92 92),Z2613,Z2613⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4675,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z888 u20 20),Z5435,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u116 Z1860 116),(R (R Z5862 u60 60) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2945 57),Z7152,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,Z4842,Z293,Z293⟩,⟨(R Z1123 u94 94),(R Z5545 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2050,Z6202,Z2050,Z2050⟩,⟨Z3326,Z7606,Z3326,Z3326⟩⟩,⟨⟨Z464,(R Z5040 u60 60),Z464,Z464⟩,⟨Z1352,Z5657,Z1352,Z1352⟩,⟨(R Z2344 u110 110),(R (R Z6542 u28 28) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3641⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5311 u127 127),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R Z6858 u104 104),Z2659,Z2659⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4715 u60 60) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,Z5465,Z932,Z932⟩,⟨Z1919,Z5984,Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z7262,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4864 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5574 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6268,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R Z7655 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z491,(R Z5207 u127 127),Z491,Z491⟩,⟨(R Z1391 u92 92),(R Z5685 u60 60),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2454,Z6602,Z2454,Z2454⟩,Z3696⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5359 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1729,(R (R Z5784 u60 60) u117 117),Z1729,Z1729⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6970,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,(R (R Z4415 u60 60) u93 93)⟩⟩,⟨⟨⟨Z141,Z4773,Z141,Z141⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5501 u60 60),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1969,Z6056,Z1969,Z1969⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7377,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4891,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),Z5595,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6408,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3443,(R Z7713 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),Z5248,(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1566,(R Z5702 u117 117),Z1566,Z1566⟩,⟨(R u121 Z2541 121),Z6717,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4022⟩,⟨⟨(R u80 Z799 80),(R Z5395 u60 60),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1760,(R Z5830 u60 60),Z1760,Z1760⟩,⟨Z2825,Z7001,Z2825,Z2825⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4643 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z5421 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R Z5850 u60 60),Z1818,Z1818⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7112,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z259,Z4810,Z259,Z259⟩,⟨Z1088,(R (R Z5528 u93 93) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z6148,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3304 126),(R (R Z7578 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4983,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u93 93),Z5640,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2295,(R (R Z6494 u28 28) u92 92),Z2295,Z2295⟩,⟨Z3546,(R (R Z7767 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z629,Z5295,Z629,Z629⟩,⟨(R u80 Z1652 80),(R Z5743 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2631,(R (R Z6839 u28 28) u92 92),Z2631,Z2631⟩,Z4272⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4686 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z5440,Z897,Z897⟩,⟨Z1879,(R Z5867 u127 127),Z1879,Z1879⟩,⟨(R u121 Z2949 121),(R (R Z7205 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z297,Z4846,Z297,Z297⟩,⟨(R Z1128 u94 94),(R (R Z5550 u93 93) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2055,(R Z6214 u104 104),Z2055,Z2055⟩,⟨Z3353,Z7615,Z3353,Z3353⟩⟩,⟨⟨Z476,(R Z5049 u60 60),Z476,Z476⟩,⟨Z1360,(R Z5661 u60 60),Z1360,Z1360⟩,⟨Z2401,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2401,Z2401⟩,Z3647⟩,⟨⟨(R u80 Z689 80),(R Z5328 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1700 65),(R Z5772 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6895,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4723 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z943 u23 23),(R Z5472 u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1923 u117 117),Z5996,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7310 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4877,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5578 u93 93),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6292,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3412,(R Z7668 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z499,(R Z5221 u127 127),Z499,Z499⟩,⟨Z1461,(R Z5689 u117 117),Z1461,Z1461⟩,⟨(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),Z6620,(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176),(R (R (R (R Z2479 u16 16) u44 44) u64 64) u176 176)⟩,Z3757⟩,⟨⟨(R u71 Z748 71),Z5366,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,(R (R Z5788 u60 60) u127 127),Z1739,Z1739⟩,⟨Z2738,Z6976,Z2738,Z2738⟩,Z4422⟩⟩,⟨⟨⟨Z163,Z4781,Z163,Z163⟩,⟨Z1023,(R Z5506 u60 60),Z1023,Z1023⟩,⟨(R Z1975 u110 110),Z6068,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),(R (R Z7512 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4895,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1225 84),Z5605,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2241 107),Z6420,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3449,(R (R Z7735 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R Z5256 u60 60),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R Z1578 u23 23),(R Z5706 u127 127),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R Z2556 u117 117),Z6725,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4064⟩,⟨⟨(R u80 Z804 80),(R Z5399 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1764,(R (R Z5834 u117 117) u127 127),Z1764,Z1764⟩,⟨Z2836,Z7010,Z2836,Z2836⟩,(R Z4499 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4539 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z809 80),(R Z5406 u60 60),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1787 u43 43),(R Z5839 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2849 u23 23),Z7026,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z189,Z4789,Z189,Z189⟩,⟨(R Z1047 u23 23),(R Z5513 u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1986 7),Z6100,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3228,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3228,Z3228⟩⟩,⟨⟨Z387,(R Z4902 u127 127),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5615 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6440,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3498,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z5270,(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5715 u60 60),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6742,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4650,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R Z5427 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1846 108),(R Z5855 u60 60),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2911 116),(R (R Z7130 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z271,Z4826,Z271,Z271⟩,⟨Z1105,(R Z5534 u93 93),Z1105,Z1105⟩,⟨Z2036,Z6180,Z2036,Z2036⟩,⟨Z3318,(R (R Z7589 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z446,Z5016,Z446,Z446⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5646 u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6514 u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3609,(R Z7777 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R Z650 u93 93),Z5304,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1668 1),(R (R Z5752 u60 60) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2643 116),(R (R Z6845 u28 28) u92 92),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4306 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4695 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),Z5451,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1895,(R (R Z5872 u60 60) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2954 121),(R (R Z7248 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4853,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R (R Z5564 u60 60) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6244,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3373,(R (R Z7633 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z484,(R Z5055 u127 127),Z484,Z484⟩,⟨Z1384,(R Z5668 u117 117),Z1384,Z1384⟩,⟨(R Z2423 u43 43),(R (R Z6568 u28 28) u92 92),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3665⟩,⟨⟨(R u7 Z720 7),Z5344,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z5777 u60 60),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6925,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4743,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z5490 u117 117),Z969,Z969⟩,⟨Z1937,(R Z6012 u104 104),Z1937,Z1937⟩,⟨(R u57 Z3031 57),(R Z7327 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4884,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1208 u20 20),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2187 u110 110),Z6368,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3422,(R (R (R Z7692 u28 28) u92 92) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z5231 u93 93) u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5695,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2507,Z6652,Z2507,Z2507⟩,Z3866⟩,⟨⟨(R u80 Z790 80),Z5377,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1750,Z5823,Z1750,Z1750⟩,⟨(R u126 Z2809 126),Z6991,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4562,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5411 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R Z5843 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2874 u117 117),Z7083,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4796,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5518 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z6128,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7538,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z404 1),Z4944,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1253 57),Z5629,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6460,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3505,(R (R Z7751 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z609,(R Z5276 u127 127),Z609,Z609⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5730 u60 60),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2598 116),Z6794,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4666 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,Z5431,Z884,Z884⟩,⟨(R u116 Z1854 116),(R (R Z5859 u117 117) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2939 57),(R (R Z7136 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,(R Z4836 u60 60),Z290,Z290⟩,⟨Z1114,(R (R Z5540 u60 60) u93 93),Z1114,Z1114⟩,⟨Z2044,(R (R Z6194 u28 28) u92 92),Z2044,Z2044⟩,⟨Z3322,(R (R Z7594 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z459,(R Z5020 u127 127),Z459,Z459⟩,⟨(R Z1339 u94 94),(R Z5651 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2336,(R (R Z6534 u28 28) u92 92),Z2336,Z2336⟩,Z3632⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R Z5308 u60 60) u117 117),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1678 1),Z5765,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2649 116),(R Z6851 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4707 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z5456,Z909,Z909⟩,⟨Z1902,Z5968,Z1902,Z1902⟩,⟨(R u121 Z2958 121),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4860,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5568 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6256 u28 28) u92 92),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3380,(R (R Z7649 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z488,Z5203,Z488,Z488⟩,⟨(R Z1388 u92 92),Z5681,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u107 Z2438 107),(R Z6584 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3690⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5352,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1723,(R Z5781 u60 60),Z1723,Z1723⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6949 u28 28) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4748,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5496,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6040,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7356 u28 28) u92 92),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4888 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),Z5588,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6392,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3428,Z7705,Z3428,Z3428⟩⟩,⟨⟨Z546,Z5244,Z546,Z546⟩,⟨Z1559,Z5699,Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R Z6680 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3927⟩,⟨⟨(R u80 Z796 80),Z5391,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1757,(R Z5827 u127 127),Z1757,Z1757⟩,⟨(R u126 Z2816 126),(R (R Z6995 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4623,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z830 1),(R (R Z5417 u60 60) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1805 107),(R Z5847 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2878,Z7101,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4803,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5525 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6138,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3301 126),(R (R Z7568 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4951 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5633,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2281 108),(R Z6476 u104 104),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3522,(R (R Z7758 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z621,Z5289,Z621,Z621⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5738,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2625,(R Z6824 u104 104),Z2625,Z2625⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4679 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),Z5437,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5863 u117 117),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2946 57),Z7171,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,Z4843,Z294,Z294⟩,⟨(R Z1124 u94 94),(R Z5546 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2052,Z6204,Z2052,Z2052⟩,⟨Z3328,(R Z7607 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z469,(R Z5045 u60 60),Z469,Z469⟩,⟨Z1353,Z5658,Z1353,Z1353⟩,⟨(R Z2345 u110 110),(R (R Z6544 u28 28) u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3642⟩,⟨⟨(R u80 Z679 80),(R (R Z5312 u60 60) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1694 65),Z5769,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z6869 u104 104),Z2665,Z2665⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4716 u60 60) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z5466,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R Z1920 u117 117),Z5988,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7278 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4865,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,(R (R Z5575 u60 60) u93 93),Z1197,Z1197⟩,⟨(R u121 Z2128 121),Z6272,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z7659,Z3386,Z3386⟩⟩,⟨⟨Z492,Z5210,Z492,Z492⟩,⟨(R Z1392 u92 92),(R Z5686 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z6604,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3752⟩,⟨⟨(R u71 Z742 71),Z5360,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R (R Z5785 u117 117) u127 127),Z1732,Z1732⟩,⟨(R u116 Z2713 116),(R (R Z6972 u28 28) u92 92),(R u116 Z2713 116),(R u116 Z2713 116)⟩,(R (R Z4416 u60 60) u93 93)⟩⟩,⟨⟨⟨Z156,Z4777,Z156,Z156⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5502 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6060,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R Z7491 u28 28) u92 92),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4892 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),(R Z5596 u60 60),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z6410 u28 28) u92 92),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3445,(R Z7718 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z573 80),Z5252,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1569,(R (R Z5703 u60 60) u117 117),Z1569,Z1569⟩,⟨(R u121 Z2542 121),Z6719,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4038⟩,⟨⟨(R u80 Z800 80),(R Z5396 u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1761,(R Z5831 u127 127),Z1761,Z1761⟩,⟨Z2826,Z7003,Z2826,Z2826⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4644 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5423 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R Z5851 u127 127),Z1819,Z1819⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7118 u28 28) u92 92),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z267,(R Z4814 u93 93),Z267,Z267⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5529 u93 93),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),(R Z6152 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3305 126),Z7580,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4989 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z5641 u60 60),Z1288,Z1288⟩,⟨Z2306,(R (R Z6496 u28 28) u92 92),Z2306,Z2306⟩,⟨Z3547,Z7769,Z3547,Z3547⟩⟩,⟨⟨Z632,(R Z5296 u60 60),Z632,Z632⟩,⟨(R (R Z1654 u92 92) u94 94),(R Z5745 u60 60),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨Z2632,(R (R Z6840 u28 28) u92 92),Z2632,Z2632⟩,Z4283⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4687 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,(R Z5441 u60 60),Z899,Z899⟩,⟨Z1885,(R (R Z5868 u60 60) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2950 121),Z7209,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z298,(R Z4847 u60 60),Z298,Z298⟩,⟨(R u71 Z1158 71),(R Z5560 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z6216 u104 104),Z2083,Z2083⟩,⟨Z3355,(R Z7618 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z478,(R Z5050 u127 127),Z478,Z478⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5662 u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2403,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2403,Z2403⟩,Z3649⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5332 u93 93),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5773 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2697 116),(R (R Z6907 u28 28) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4724 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),(R Z5484 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7320,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4878,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z5579 u60 60) u93 93),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6356,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3413,(R Z7681 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z514,(R Z5223 u93 93),Z514,Z514⟩,⟨Z1464,(R Z5691 u60 60),Z1464,Z1464⟩,⟨(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),Z6628,(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,Z3821⟩,⟨⟨(R u71 Z751 71),Z5370,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z5817,Z1743,Z1743⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6979,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4439⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4782 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1030,(R Z5507 u127 127),Z1030,Z1030⟩,⟨(R (R Z1976 u104 104) u110 110),Z6076,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z3200 126),(R (R Z7522 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4896 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R Z5606 u60 60),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6424,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3488,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u108 Z581 108),(R Z5257 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1579 u23 23),(R (R Z5707 u60 60) u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2560,(R Z6726 u104 104),Z2560,Z2560⟩,(R Z4067 u93 93)⟩,⟨⟨(R u80 Z805 80),Z5400,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1765,(R Z5835 u60 60),Z1765,Z1765⟩,⟨Z2837,Z7015,Z2837,Z2837⟩,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4543,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z810 80),(R Z5407 u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1788,Z5840,Z1788,Z1788⟩,⟨(R Z2850 u23 23),Z7047,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z194,Z4791,Z194,Z194⟩,⟨(R Z1049 u23 23),(R Z5515 u93 93),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1987 7),Z6104,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3229,(R (R Z7530 u28 28) u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4903 u60 60) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z5616 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6448,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3500,(R (R Z7747 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z599,Z5271,Z599,Z599⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5716 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2589 116),(R (R Z6754 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4655,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z5428 u93 93),Z864,Z864⟩,⟨(R u116 Z1847 116),(R Z5856 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2917 116),(R (R Z7131 u28 28) u92 92),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z272,Z4831,Z272,Z272⟩,⟨Z1106,(R Z5537 u93 93),Z1106,Z1106⟩,⟨Z2038,Z6184,Z2038,Z2038⟩,⟨Z3319,(R (R Z7590 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z452,(R Z5017 u117 117),Z452,Z452⟩,⟨Z1322,(R (R Z5648 u60 60) u117 117),Z1322,Z1322⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6516 u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3610,Z7781,Z3610,Z3610⟩⟩,⟨⟨(R Z651 u93 93),(R Z5305 u60 60),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1672 1),Z5762,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2645 116),(R (R Z6847 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4307 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4699,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),(R Z5452 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,Z5956,Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R (R Z7249 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4856,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1169 71),(R (R Z5565 u93 93) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6248,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,(R (R Z7645 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z485,(R (R Z5056 u60 60) u127 127),Z485,Z485⟩,⟨Z1385,Z5669,Z1385,Z1385⟩,⟨Z2425,Z6572,Z2425,Z2425⟩,Z3668⟩,⟨⟨(R u7 Z722 7),Z5345,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1717,(R Z5778 u127 127),Z1717,Z1717⟩,⟨(R u116 Z2703 116),Z6926,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4744,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),(R Z5492 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6020,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),Z7331,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4885 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R (R Z5584 u60 60) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6376,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3424,(R (R Z7696 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u107 Z535 107),(R Z5232 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1553,(R Z5696 u60 60),Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z6656 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868⟩,⟨⟨(R u80 Z791 80),Z5379,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1752,(R Z5824 u117 117),Z1752,Z1752⟩,⟨(R u126 Z2812 126),(R (R Z6992 u28 28) u92 92),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4578,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R Z5412 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u107 Z1793 107),Z5844,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7084,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4797 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5519 u60 60) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z6130 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7540,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z405 1),Z4947,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1254 57),(R Z5630 u60 60),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6464,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3517,(R (R Z7753 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z611,Z5285,Z611,Z611⟩,⟨Z1606,(R Z5731 u127 127),Z1606,Z1606⟩,⟨(R u116 Z2602 116),(R (R Z6796 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4667 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z5432,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5860 u60 60),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2940 57),Z7139,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,Z4838,Z291,Z291⟩,⟨Z1118,(R (R Z5541 u93 93) u127 127),Z1118,Z1118⟩,⟨Z2047,(R (R Z6196 u28 28) u92 92),Z2047,Z2047⟩,⟨Z3323,(R (R Z7596 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z461,Z5029,Z461,Z461⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5652 u60 60) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2339,(R (R Z6536 u28 28) u92 92),Z2339,Z2339⟩,Z3633⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z5309 u117 117) u127 127),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1680 u161 161),(R Z5766 u60 60),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2655,Z6855,Z2655,Z2655⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4709 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,(R Z5462 u60 60),Z910,Z910⟩,⟨Z1908,Z5976,Z1908,Z1908⟩,⟨(R u121 Z2959 121),(R (R Z7256 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4862,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5569 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6260,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3382,(R (R Z7651 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z489,Z5205,Z489,Z489⟩,⟨(R Z1389 u92 92),Z5682,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u107 Z2440 107),Z6592,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3691⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5357,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1724,(R Z5782 u127 127),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6961 u28 28) u92 92),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4749 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5497 u60 60),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1956,Z6048,Z1956,Z1956⟩,⟨(R u121 Z3059 121),(R (R (R Z7357 u28 28) u92 92) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4889,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),Z5592,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6400,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3430,(R Z7707 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z548,(R Z5245 u60 60),Z548,Z548⟩,⟨Z1560,(R Z5700 u60 60),Z1560,Z1560⟩,⟨(R u57 Z2521 57),(R Z6688 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3931⟩,⟨⟨(R u80 Z797 80),Z5392,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1758,(R Z5828 u117 117),Z1758,Z1758⟩,⟨(R u126 Z2818 126),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4631,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5419 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),(R (R Z5848 u60 60) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2888,Z7107,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4807,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5526 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6144,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),Z7572,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4965 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5636 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2286 108),Z6484,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3524,(R (R (R Z7760 u28 28) u92 92) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z623,(R Z5290 u60 60),Z623,Z623⟩,⟨(R u80 Z1640 80),(R Z5741 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2626,(R (R Z6829 u28 28) u92 92),Z2626,Z2626⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨Z35,Z4682,Z35,Z35⟩,⟨(R u84 Z892 84),Z5438,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,(R (R Z5864 u60 60) u117 117),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z7179,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,Z4844,Z295,Z295⟩,⟨(R Z1126 u94 94),(R Z5548 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2053,Z6208,Z2053,Z2053⟩,⟨Z3351,Z7609,Z3351,Z3351⟩⟩,⟨⟨Z472,(R Z5047 u117 117),Z472,Z472⟩,⟨Z1358,(R Z5659 u117 117),Z1358,Z1358⟩,⟨(R Z2346 u110 110),(R (R Z6546 u28 28) u92 92),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3644⟩,⟨⟨(R u80 Z680 80),(R Z5323 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1695 65),(R Z5770 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2693 116),Z6882,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4362 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4719 u117 117) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z940 u20 20) u23 23),Z5468,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R Z1921 u117 117),(R (R Z5990 u28 28) u92 92),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),Z7280,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4866 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1198,(R (R Z5576 u93 93) u127 127),Z1198,Z1198⟩,⟨Z2136,(R Z6276 u104 104),Z2136,Z2136⟩,⟨Z3388,Z7660,Z3388,Z3388⟩⟩,⟨⟨Z493,(R Z5218 u117 117),Z493,Z493⟩,⟨Z1393,Z5687,Z1393,Z1393⟩,⟨(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z6610 u104 104),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,Z3754⟩,⟨⟨(R u71 Z745 71),(R Z5361 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R Z5786 u60 60),Z1734,Z1734⟩,⟨Z2732,Z6973,Z2732,Z2732⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨Z159,Z4778,Z159,Z159⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5504 u60 60) u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6062 u28 28) u92 92),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7495,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4893 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,(R Z5597 u127 127),Z1223,Z1223⟩,⟨(R u107 Z2230 107),(R (R Z6412 u28 28) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3446,(R (R Z7733 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u108 Z576 108),Z5253,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1574 u23 23),(R (R Z5704 u117 117) u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2547 121),(R (R Z6721 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4042 u60 60)⟩,⟨⟨(R u80 Z801 80),Z5397,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1762,(R Z5832 u117 117),Z1762,Z1762⟩,⟨Z2827,(R Z7004 u104 104),Z2827,Z2827⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4646 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z5424 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5852 u60 60) u127 127),Z1822,Z1822⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7122,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z268,(R Z4816 u93 93),Z268,Z268⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5530 u60 60) u93 93),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),Z6160,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3306 126),Z7582,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5000 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5642 u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2308,Z6500,Z2308,Z2308⟩,⟨Z3550,Z7770,Z3550,Z3550⟩⟩,⟨⟨(R Z646 u93 93),Z5300,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,(R (R Z5748 u60 60) u117 117),Z1659,Z1659⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z6841 u28 28) u92 92),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4291⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4688 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),Z5444,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1888,(R (R Z5869 u60 60) u117 117),Z1888,Z1888⟩,⟨(R u121 Z2951 121),(R (R Z7217 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4848 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R Z5561 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6224,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,Z7620,Z3357,Z3357⟩⟩,⟨⟨Z479,(R (R Z5052 u60 60) u117 117),Z479,Z479⟩,⟨Z1378,Z5664,Z1378,Z1378⟩,⟨Z2404,(R (R Z6558 u28 28) u92 92),Z2404,Z2404⟩,Z3651⟩,⟨⟨Z705,(R (R Z5336 u93 93) u117 117),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5774,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2698 116),Z6911,(R u116 Z2698 116),(R u116 Z2698 116)⟩,(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4727 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),(R Z5486 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1925,Z6000,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7322 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4880,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5580 u93 93) u127 127),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6360,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3415,(R (R Z7689 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R Z515 u43 43),(R Z5224 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5692 u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6632,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3823⟩,⟨⟨(R u80 Z785 80),(R Z5371 u60 60),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1744,Z5818,Z1744,Z1744⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6981,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4783 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1032,(R (R Z5508 u60 60) u127 127),Z1032,Z1032⟩,⟨Z1977,Z6080,Z1977,Z1977⟩,⟨(R u126 Z3201 126),(R (R Z7523 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4898 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1232,Z5610,Z1232,Z1232⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6426,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3489,(R (R Z7740 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z583 80),Z5258,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1584,Z5712,Z1584,Z1584⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z6738 u28 28) u92 92),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4071⟩,⟨⟨(R u80 Z806 80),(R Z5401 u60 60),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1768,(R Z5836 u127 127),Z1768,Z1768⟩,⟨Z2839,Z7016,Z2839,Z2839⟩,(R Z4506 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33731 ok33731)
