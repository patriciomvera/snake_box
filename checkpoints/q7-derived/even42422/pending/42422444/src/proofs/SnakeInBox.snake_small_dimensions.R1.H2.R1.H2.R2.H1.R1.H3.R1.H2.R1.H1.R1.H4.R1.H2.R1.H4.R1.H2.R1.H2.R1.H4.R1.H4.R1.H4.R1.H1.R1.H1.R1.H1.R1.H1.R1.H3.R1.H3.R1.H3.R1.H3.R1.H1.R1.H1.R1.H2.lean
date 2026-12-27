import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15704342535) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 128655075131446) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 134702523645972) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456473) (lf 1071978764487606280) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187981) (lf 1116987273641295896) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 128657491050586) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 1130534359092019232) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 8191327227616722354196) (lf 3408153) (lf 3408153))) (node (node (lf 84023517546408279781031942) (lf 123153758814232) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 981901273039814740) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 134703328313412) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342673) (lf 972878685319921696) (lf 3342673) (lf 3342673))) (node (node (lf 1318945) (lf 8486511174787770613804) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 137998775795720) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 84667764260872) (lf 69826438291503) (lf 69826438291503)) (node (lf 3441023) (lf 111063023042630) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597575) (lf 981894678989979720) (lf 1597575) (lf 1597575)) (node (lf 11068532857727317475340) (lf 1116992771199778870) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106603593) (lf 138001058545686) (lf 48934106603593) (lf 48934106603593)) (node (lf 893021) (lf 101164465651724) (lf 893021) (lf 893021))) (node (node (lf 1433735) (lf 1116992771199516696) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 15704506474) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 1130534359360454692) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 8560036930209727168534) (lf 3309863) (lf 3309863))) (node (node (lf 48930482233353) (lf 1035922479140732972) (lf 48930482233353) (lf 48930482233353)) (node (lf 15369543875) (lf 1026937271729553492) (lf 15369543875) (lf 15369543875)) (node (lf 1108013067185963174) (lf 134706147213382) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3178845) (lf 855785095276511268) (lf 3178845) (lf 3178845))) (node (node (lf 2885984291) (lf 15033172020) (lf 2885984291) (lf 2885984291)) (node (lf 13557596300) (lf 16442245128) (lf 13557596300) (lf 13557596300)) (node (lf 1007699) (lf 972867685371379720) (lf 1007699) (lf 1007699)) (node (lf 116557292929048) (lf 104458973921342) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 4630683653) (lf 136348502523990) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (node (lf 53332287234073) (lf 1130493676758532122) (lf 53332287234073) (lf 53332287234073)) (node (lf 3285391) (lf 8191029990041315360788) (lf 3285391) (lf 3285391))) (node (node (lf 1543675923) (lf 1053947873035026456) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956063) (lf 8265123235300205346880) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101313184) (lf 1130511270018580522) (lf 15101313184) (lf 15101313184)) (node (lf 3473717) (lf 999881586957221910) (lf 3473717) (lf 3473717))) (node (node (lf 12684845197) (lf 123156845821996) (lf 12684845197) (lf 12684845197)) (node (lf 56630687883331) (lf 126452293746774) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608659657) (lf 720652908340805640) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457383) (lf 8560289139485441769508) (lf 3457383) (lf 3457383))) (node (node (lf 3557138469) (lf 116554004594740) (lf 3557138469) (lf 3557138469)) (node (lf 130856783569098) (lf 1130485979237498892) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056403) (lf 111063023042568) (lf 2056403) (lf 2056403)) (node (lf 425995) (lf 1044946171204288582) (lf 425995) (lf 425995)))) (node (node (node (lf 4899151881) (lf 1117019160485757030) (lf 4899151881) (lf 4899151881)) (node (lf 1581201) (lf 123159530176596) (lf 1581201) (lf 1581201)) (node (lf 52233044189211) (lf 1130494776672829472) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293453) (lf 8191102047635353419796) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 1117009263874179096) (lf 1220629) (lf 1220629)) (node (lf 106115691421881) (lf 1117002666804428872) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930430971973) (lf 16443179088) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178821) (lf 1044919782925271066) (lf 3178821) (lf 3178821))) (node (node (lf 4228112411) (lf 8043735273822407524396) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 1026943868799320160) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411765419) (lf 81369229328392) (lf 131407411765419) (lf 131407411765419)) (node (lf 3449251) (lf 1044926379994955814) (lf 3449251) (lf 3449251))) (node (node (lf 6912663591) (lf 1035951066443415604) (lf 6912663591) (lf 6912663591)) (node (lf 14698569923) (lf 137998105182220) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 111055641034760) (lf 8121147479) (lf 8121147479)) (lf 100064618856502)))) (node (node (node (node (lf 548871) (lf 16643981323) (lf 548871) (lf 548871)) (node (lf 10994736874783114616842) (lf 900819986804178998) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1098995421161226388) (lf 1130514567077117972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1121531563521933528) (lf 8781325796003048243212) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1417357) (lf 5771788312) (lf 1417357) (lf 1417357)) (node (lf 11437512780695877238806) (lf 126458870415456) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034767) (lf 1130507971080994852) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244315) (lf 720658408449245206) (lf 3244315) (lf 3244315))) (node (node (lf 100065692762246) (lf 1117021358502264856) (lf 100065692762246) (lf 100065692762246)) (node (lf 15235375299) (lf 1053958868151484500) (lf 15235375299) (lf 15235375299)) (node (lf 65427854647335) (lf 1103500669115629636) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473749) (lf 882793492593016864) (lf 3473749) (lf 3473749))) (node (node (lf 10625756950164884619280) (lf 9150611975841031946284) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12175328519692063694858) (lf 137999446966280) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943823) (lf 747685501624123400) (lf 16040943823) (lf 16040943823)) (node (lf 9059893259) (lf 127555697705030) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1335443) (lf 1117002667811340360) (lf 1335443) (lf 1335443)) (node (lf 11611234445) (lf 8486484158687564480566) (lf 11611234445) (lf 11611234445)) (node (lf 66526963769431) (lf 134700241305622) (lf 66526963769431) (lf 66526963769431)) (node (lf 16779215036) (lf 8781505939988143390732) (lf 16779215036) (lf 16779215036))) (node (node (lf 1695919) (lf 704536) (lf 1695919) (lf 1695919)) (node (lf 12886417590) (lf 8043681241621995257920) (lf 12886417590) (lf 12886417590)) (node (lf 53332690051153) (lf 1130507971215212582) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522857) (lf 972878684648833046) (lf 3522857) (lf 3522857))) (node (node (lf 10404368998033136959498) (lf 7084369473998944649260) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13490495621) (lf 1008926169741606998) (lf 13490495621) (lf 13490495621)) (node (lf 66527500755045) (lf 1130531063375659082) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408225) (lf 972878685588357156) (lf 3408225) (lf 3408225))) (node (node (lf 11208532131) (lf 16643981364) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 16844980232) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 91264163037192) (lf 679987) (lf 679987)) (node (lf 125353386082328) (lf 1044939574134571070) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 11074183301) (lf 1117012563684425818) (lf 11074183301) (lf 11074183301)) (node (lf 1564847) (lf 12885934144) (lf 1564847) (lf 1564847)) (node (lf 123709622493385) (lf 138001058578458) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 720657308937617428) (lf 3449251) (lf 3449251))) (node (node (lf 3422740499) (lf 981894675969933336) (lf 3422740499) (lf 3422740499)) (node (lf 11732696719070564040734) (lf 8634103152771341254720) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181475939) (lf 134701583564842) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 6272613645666841002010) (lf 3408183) (lf 3408183))) (node (node (lf 12684796045) (lf 136350985551916) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821735768226848774) (lf 8486511200076538052698) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712016101) (lf 76970511663112) (lf 16712016101) (lf 16712016101)) (node (lf 3441003) (lf 101166210400294) (lf 3441003) (lf 3441003))) (node (node (lf 125905692565667) (lf 1035944469373550644) (lf 125905692565667) (lf 125905692565667)) (node (lf 1513262256791076880) (lf 1130493675819008012) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1728691) (lf 127555697704968) (lf 1728691) (lf 1728691)) (node (lf 9328836660) (lf 130849266335814) (lf 9328836660) (lf 9328836660)))) (node (node (node (lf 221195) (lf 136348502573176) (lf 221195) (lf 221195)) (node (lf 3557187619) (lf 136353669906516) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825608357357961242) (lf 1130507970812559392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 972878684514615316) (lf 3244303) (lf 3244303))) (node (node (lf 10182836929063844724740) (lf 125351037157400) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953575585) (lf 8412724213885960978504) (lf 12953575585) (lf 12953575585)) (node (lf 107598678058756990325784612) (lf 134705074077790) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211591) (lf 738678305187987488) (lf 3211591) (lf 3211591))) (node (node (lf 6375858207) (lf 9150539918246993887276) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 1053967665586847844) (lf 48933166948361) (lf 48933166948361)) (node (lf 1126030764498567338) (lf 1071938082556772360) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3187075) (lf 8191327237512327004198) (lf 3187075) (lf 3187075))) (node (node (lf 819750800901554310) (lf 125352782102580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933972369429) (lf 1103512759985618956) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 127550328717320) (lf 8523800631) (lf 8523800631)) (lf 14228185172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138814) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 8043735279319965663286) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106488855) (lf 1130534358286712852) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 693631313797922828) (lf 2056315) (lf 2056315))) (node (node (lf 1187975) (lf 12214255640) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 126459138850916) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 134701180911652) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 8560009908611962896406) (lf 3211553) (lf 3211553))) (node (node (lf 13745439023113) (lf 11543150636) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042054213) (lf 8486484175180238897236) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 1130534361507938372) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408215) (lf 1044923081460072480) (lf 3408215) (lf 3408215))) (node (node (lf 15100813471) (lf 1026920777309929524) (lf 15100813471) (lf 15100813471)) (node (lf 14698504387) (lf 134701583253512) (lf 14698504387) (lf 14698504387)) (node (lf 1076488969238724782) (lf 87966299193352) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 94567328481304) (lf 122058139484240) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 872488965) (lf 1035944471588290644) (lf 872488965) (lf 872488965)) (node (lf 12684992653) (lf 8634103147273783115830) (lf 12684992653) (lf 12684992653)) (node (lf 66526426882073) (lf 137998776270870) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902398014) (lf 1044912086343876620) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214731789) (lf 15435874328) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 9150485886046581620800) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555735073) (lf 1130514568285077542) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309867) (lf 882787995034877974) (lf 3309867) (lf 3309867))) (node (node (lf 14698143899) (lf 8633895976193365557292) (lf 14698143899) (lf 14698143899)) (node (lf 15369674949) (lf 1117012562409111638) (lf 15369674949) (lf 15369674949)) (node (lf 8121032807) (lf 138003608223824) (lf 8121032807) (lf 8121032807)) (node (lf 3375461) (lf 855774093852000292) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 1035933474257109044) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 138003608223752) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 1044926379994693640) (lf 2007267) (lf 2007267)) (node (lf 94567060111404) (lf 972885277557702724) (lf 94567060111404) (lf 94567060111404)))) (node (node (node (lf 73735) (lf 1026943869403299936) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454554312) (lf 1130514567479771162) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211529) (lf 828752501322055700) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 1053952271081603096) (lf 12013707411) (lf 12013707411)) (node (lf 105565935550622) (lf 8265096218100487585864) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 1130534359763107882) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 8191120065332397817882) (lf 3277119) (lf 3277119))) (node (node (lf 103364428988556) (lf 8486367059599694495788) (lf 103364428988556) (lf 103364428988556)) (node (lf 48933166964805) (lf 8634103167064992415834) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020816129425608) (lf 720657306387382280) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309935) (lf 999900283486847014) (lf 3309935) (lf 3309935))) (node (node (lf 1026915284114751620) (lf 123151745466420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 1130496974353940492) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 972881979022753800) (lf 958549) (lf 958549)) (node (lf 9060728884) (lf 1044957166320730182) (lf 9060728884) (lf 9060728884)))) (node (node (node (lf 1269899) (lf 900814488306286616) (lf 1269899) (lf 1269899)) (node (lf 29140480991253) (lf 15301640278) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 1130514567882424352) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 81369229738004) (lf 3178773) (lf 3178773))) (node (node (lf 116558232961156) (lf 8456421400) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526433) (lf 8486529204579442917448) (lf 12953526433) (lf 12953526433)) (node (lf 128108474179749) (lf 138004682702958) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 828753601639006240) (lf 3457353) (lf 3457353))) (node (node (lf 14966595743) (lf 1053936877918928940) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874249) (lf 138002266234954) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 882787994900283400) (lf 7315742765) (lf 7315742765)) (node (lf 3416479) (lf 8191327239711350259754) (lf 3416479) (lf 3416479))) (node (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972254741) (lf 1130485979774369812) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 1044946171204288520) (lf 16712130791) (lf 16712130791)) (lf 14630469643)))) (node (node (node (node (lf 1335429) (lf 1116998269764829248) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 9150539923744552026166) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 1130493676490096662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 828753600296828940) (lf 2056427) (lf 2056427))) (node (node (lf 1302667) (lf 981884780365135896) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 128658296356966) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195679) (lf 1130525563267301412) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326241) (lf 8560027923010472411158) (lf 3326241) (lf 3326241))) (node (node (lf 48929945346057) (lf 94563771777068) (lf 48929945346057) (lf 48929945346057)) (node (lf 13490495683) (lf 9150593983432754987092) (lf 13490495683) (lf 13490495683)) (node (lf 135805726941351) (lf 134704670638150) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 828753601907441700) (lf 3359067) (lf 3359067))) (node (node (lf 15101075617) (lf 13422362676) (lf 15101075617) (lf 15101075617)) (node (lf 13624713357) (lf 134702925594632) (lf 13624713357) (lf 13624713357)) (node (lf 974947) (lf 747687700647411720) (lf 974947) (lf 974947)) (node (lf 1105944) (lf 1071975470918910040) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1409392645) (lf 123154362794070) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 116561118134336) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865737) (lf 1103509462121775126) (lf 66526426865737) (lf 66526426865737)) (node (lf 3219847) (lf 828744804740546580) (lf 3219847) (lf 3219847))) (node (node (lf 5436088337) (lf 954868679756480536) (lf 5436088337) (lf 5436088337)) (node (lf 1548461) (lf 981890277923536960) (lf 1548461) (lf 1548461)) (node (lf 12986944728738332016672) (lf 1130534359494672422) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522861) (lf 972859988790263830) (lf 3522861) (lf 3522861))) (node (node (lf 10805797005) (lf 109962706092076) (lf 10805797005) (lf 10805797005)) (node (lf 8412670170696942895236) (lf 1053965465221333078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258185) (lf 1130525566756962392) (lf 7047258185) (lf 7047258185)) (node (lf 3506533) (lf 1044925280483328036) (lf 3506533) (lf 3506533))) (node (node (lf 15235113123) (lf 1026930672914726964) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 138004279394312) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 1044928579017981960) (lf 2023651) (lf 2023651)) (node (lf 1026915282100977708) (lf 999906875724660804) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 1237127) (lf 123153758814219) (lf 1237127) (lf 1237127)) (node (lf 1433773) (lf 136352864600136) (lf 1433773) (lf 1433773)) (node (lf 136354476007624) (lf 1130531060154433562) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178765) (lf 8560027921910960783380) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 981901273039798296) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 954873080621727816) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 16443179078) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7453340374375221149722) (lf 3440961) (lf 3440961))) (node (node (lf 2214846487) (lf 900814489246040108) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874311) (lf 1117012562812010586) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076604459) (lf 855765297221763080) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 8560145025396877279270) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 1008926169741606964) (lf 1368103) (lf 1368103)) (node (lf 5839151123) (lf 134699570216972) (lf 5839151123) (lf 5839151123)) (node (lf 2007253) (lf 107757508788232) (lf 2007253) (lf 2007253)) (node (lf 954863185621057590) (lf 1044957166320730192) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 9887652990688889487364) (lf 1008900880973791256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1387172460461588500) (lf 1032278) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1126021967331803290) (lf 1130522264463933472) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162391) (lf 1071938082557181972) (lf 3162391) (lf 3162391))) (node (node (lf 47832447000599) (lf 1026943867054456856) (lf 47832447000599) (lf 47832447000599)) (node (lf 5570601027) (lf 9150620998433449492552) (lf 5570601027) (lf 5570601027)) (node (lf 1099005867796758692) (lf 138001460625470) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3293515) (lf 8191102054232423186464) (lf 3293515) (lf 3293515))) (node (node (lf 12819095703) (lf 8412697176895033917484) (lf 12819095703) (lf 12819095703)) (node (lf 14497161412) (lf 81371712356360) (lf 14497161412) (lf 14497161412)) (node (lf 61030076833871) (lf 999881586956746760) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539325) (lf 999903583229689918) (lf 3539325) (lf 3539325))) (node (node (lf 7046733833) (lf 119858981978166) (lf 7046733833) (lf 7046733833)) (node (lf 102762974708232082422267924) (lf 1103472078591655956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872496543863466164312) (lf 999917870841004040) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 15301640199))))) (node (node (node (node (node (lf 90117) (lf 15704580202) (lf 90117) (lf 90117)) (node (lf 58827026571307) (lf 136351656640566) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307415701) (lf 138001058529300) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456441) (lf 666609715362562060) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11611021453) (lf 426008) (lf 11611021453) (lf 11611021453)) (node (lf 65425170161703) (lf 136354072559706) (lf 65425170161703) (lf 65425170161703)) (node (lf 1567305453124927572) (lf 1130496975964553252) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 3522841) (lf 8560289130689348747284) (lf 3522841) (lf 3522841))) (node (node (lf 100615985488019) (lf 1035953265466703896) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161584323) (lf 1008922871206690900) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 138001863196740) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 999900283084193824) (lf 3375445) (lf 3375445))) (node (node (lf 53328528744465) (lf 8634085127377715462188) (lf 53328528744465) (lf 53328528744465)) (node (lf 58829979607107) (lf 137999044263944) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 972862187813158920) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473791) (lf 12348686406) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1204363) (lf 1008916276754251848) (lf 1204363) (lf 1204363)) (node (lf 1351139264859242508) (lf 100064014549046) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 66526426882133) (lf 1130507970141470742) (lf 66526426882133) (lf 66526426882133)) (node (lf 1711434936395595868) (lf 855760899712466956) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1695879) (lf 12885426200) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 16644030584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269275294) (lf 1130496976098770982) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375401) (lf 855785094336987158) (lf 3375401) (lf 3375401))) (node (node (lf 10330573015638421438472) (lf 1116987273641361452) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125908377182403) (lf 1035944470984310868) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365787996326) (lf 138004682096710) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3277151) (lf 882806693040783396) (lf 3277151) (lf 3277151))) (node (node (lf 2886000675) (lf 15301640244) (lf 2886000675) (lf 2886000675)) (node (lf 1605772) (lf 16844898312) (lf 1605772) (lf 1605772)) (node (lf 1007667) (lf 999889283538255880) (lf 1007667) (lf 1007667)) (node (lf 9060401176) (lf 972881979022819390) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 10000375941) (lf 9060728918) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769369) (lf 1130494776270176282) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293443) (lf 8559964871516177481748) (lf 3293443) (lf 3293443))) (node (node (lf 1812111379) (lf 1116998268757737496) (lf 1812111379) (lf 1812111379)) (node (lf 11732417495893667069982) (lf 8412697187890150195264) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101264032) (lf 134701583482922) (lf 15101264032) (lf 15101264032)) (node (lf 3506485) (lf 1044917583902015510) (lf 3506485) (lf 3506485))) (node (node (lf 10805747853) (lf 125355869110316) (lf 10805747853) (lf 10805747853)) (node (lf 56630687948871) (lf 128651317035094) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 738667307118723080) (lf 16712016103) (lf 16712016103)) (node (lf 3506535) (lf 828755801064947750) (lf 3506535) (lf 3506535))) (node (node (lf 6778363941) (lf 981901273039798324) (lf 6778363941) (lf 6778363941)) (node (lf 53331750412361) (lf 1130488178260787212) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056371) (lf 12348686344) (lf 2056371) (lf 2056371)) (node (lf 1138740) (lf 118753162035270) (lf 1138740) (lf 1138740)))) (node (node (node (lf 79791760533807327459983364) (lf 126452897923174) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105564794618000) (lf 125358553464916) (lf 105564794618000) (lf 105564794618000)) (node (lf 52232909905947) (lf 1130496975696117792) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 8560036929110215540756) (lf 3326221) (lf 3326221))) (node (node (lf 29138736029701) (lf 116556688949272) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953575613) (lf 109959619199048) (lf 12953575613) (lf 12953575613)) (node (lf 57731139018789) (lf 16845832272) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 8191327230915257237530) (lf 3195205) (lf 3195205))) (node (node (lf 6375596059) (lf 8265096202707324796972) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 1035951068054077536) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207851638955) (lf 972858889278226440) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473785) (lf 972868784883367974) (lf 3473785) (lf 3473785))) (node (node (lf 88859811120685952352403462) (lf 1117015860944044084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569875) (lf 1103503963892465676) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 5369282568) (lf 8121147447) (lf 8121147447)) (lf 12885426187)))) (node (node (node (node (lf 286739) (lf 16644137080) (lf 286739) (lf 286739)) (node (lf 10994736874783047434250) (lf 8265042165009354391606) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1098997070629994644) (lf 134700107169812) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1121531563521933496) (lf 5903651734897633214476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 385055) (lf 123151745187864) (lf 385055) (lf 385055)) (node (lf 101717107957927) (lf 128657893703776) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 134701180829732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 720658409120333846) (lf 3277083) (lf 3277083))) (node (node (lf 100066162565254) (lf 128651317035032) (lf 100066162565254) (lf 100066162565254)) (node (lf 1017928978064244931) (lf 1117009263874195540) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 108203214782563847118798918) (lf 1130522266879852612) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 882793493264105504) (lf 3490133) (lf 3490133))) (node (node (lf 10625756967207516225552) (lf 1026915281496997932) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99740291233317385788735498) (lf 134701180551176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 101165807435784) (lf 16040943791) (lf 16040943791)) (node (lf 100064618266635) (lf 111063023091786) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1597587) (lf 109960223506504) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 981884782781349942) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348761) (lf 137998776188950) (lf 53332287348761) (lf 53332287348761)) (node (lf 69826438225983) (lf 972854491232124940) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7600842271574581133446) (lf 14630469656) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 8265042170506912530496) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690051105) (lf 1130511269750145062) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162411) (lf 999900282413105174) (lf 3162411) (lf 3162411))) (node (node (lf 1270064574955216906) (lf 8043600165833586163756) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 125908377215173) (lf 1026940568519524438) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 1130534361910591562) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440993) (lf 999900283352629284) (lf 3440993) (lf 3440993))) (node (node (lf 11476967587) (lf 1032244) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 134704670638088) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 91264834125832) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 126452897726488) (lf 8191327250706466537534) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 13221666949) (lf 119855828156506) (lf 13221666949) (lf 13221666949)) (node (lf 1958063) (lf 116561655005256) (lf 1958063) (lf 1958063)) (node (lf 136904298930389) (lf 1130507970409906202) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 720657309608706068) (lf 3514795) (lf 3514795))) (node (node (lf 5570224147) (lf 1008916274136809496) (lf 5570224147) (lf 5570224147)) (node (lf 106115691372703) (lf 1026926276613275712) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 138000118448170) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 828753601236353050) (lf 3424567) (lf 3424567))) (node (node (lf 87971266199692) (lf 11543756844) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217821735768159698950) (lf 9150593986731289870426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241481) (lf 972854491231649800) (lf 15638241481) (lf 15638241481)) (node (lf 3457387) (lf 909828290939273254) (lf 3457387) (lf 3457387))) (node (node (lf 125905692565637) (lf 1117009263874179124) (lf 125905692565637) (lf 125905692565637)) (node (lf 12396644407632502259728) (lf 1103473177566429196) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056518695862450) (lf 130854232637448) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 125353386082356) (lf 999917870841004102) (lf 125353386082356) (lf 125353386082356)))) (node (node (node (lf 352267) (lf 94561490010136) (lf 352267) (lf 352267)) (node (lf 3557187603) (lf 14228111444) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357895706) (lf 1103489671583268896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260687) (lf 882786895523250196) (lf 3260687) (lf 3260687))) (node (node (lf 10182981044251920580612) (lf 126450683002904) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953559225) (lf 8634085142770878251080) (lf 12953559225) (lf 12953559225)) (node (lf 107598678076771388835266596) (lf 138003608961118) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 7969732118148251156512) (lf 3227975) (lf 3227975))) (node (node (lf 10805829787) (lf 981879282807259180) (lf 10805829787) (lf 10805829787)) (node (lf 57729259970569) (lf 1053968765098475622) (lf 57729259970569) (lf 57729259970569)) (node (lf 1126029114627145898) (lf 738672804676943880) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3219847) (lf 8560262118987189125158) (lf 3219847) (lf 3219847))) (node (node (lf 1035923583015338118) (lf 126452293746740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995625029) (lf 1130534357749841932) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 130849266253832) (lf 7986798679) (lf 7986798679)) (lf 14227767307)))) (node (node (node (node (lf 1106053) (lf 900825487650652224) (lf 1106053) (lf 1106053)) (node (lf 1053937981860438154) (lf 8265096208204882935862) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 47834326425623) (lf 1130488178931875862) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 8191048000041778364428) (lf 1040507) (lf 1040507))) (node (node (lf 1302673) (lf 900819985864507416) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 128658162139236) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364418639) (lf 90168208523300) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244321) (lf 6125057705276382412822) (lf 3244321) (lf 3244321))) (node (node (lf 48929945346069) (lf 864785690750517292) (lf 48929945346069) (lf 48929945346069)) (node (lf 55531042021381) (lf 981901275455766612) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777063) (lf 138002265882694) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424599) (lf 1044923081460154400) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454623) (lf 1035927976698888244) (lf 123708011454623) (lf 123708011454623)) (node (lf 15772246211) (lf 138000118136840) (lf 15772246211) (lf 15772246211)) (node (lf 1958121) (lf 972865486348091400) (lf 1958121) (lf 1958121)) (node (lf 9060122648) (lf 127555697705040) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 1409359877) (lf 116557293273172) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 1026920779055136822) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287332425) (lf 1103500666028621846) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 8781650055176219508748) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 15704342552) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 954868679890862144) (lf 16644571321) (lf 16644571321)) (node (lf 53332287299617) (lf 137999850012710) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 882787995705966614) (lf 3391789) (lf 3391789))) (node (node (lf 14698111123) (lf 9150404810258172526636) (lf 14698111123) (lf 14698111123)) (node (lf 14295801989) (lf 119855223881814) (lf 14295801989) (lf 14295801989)) (node (lf 7047274569) (lf 134705744511056) (lf 7047274569) (lf 7047274569)) (node (lf 3391845) (lf 882795691616272420) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 954873077803057204) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 127551201411080) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 101166478606344) (lf 2007251) (lf 2007251)) (node (lf 11543085063) (lf 999906875724578884) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 188423) (lf 1035951068658057312) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (node (lf 123159866671304) (lf 137999044706330) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227913) (lf 738671707447132180) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 1117002666804314136) (lf 14161191059) (lf 14161191059)) (node (lf 105565935485086) (lf 8412670170690432434248) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 134702926594110) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 101165405093914) (lf 3309887) (lf 3309887))) (node (node (lf 103364831641740) (lf 8633941012189639344172) (lf 103364831641740) (lf 103364831641740)) (node (lf 57729259987013) (lf 1026940570264436826) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 738671705165299720) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 1044936279760633894) (lf 3482023) (lf 3482023))) (node (node (lf 125355399856260) (lf 125351037157428) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107603027) (lf 134702523580428) (lf 6107603027) (lf 6107603027)) (node (lf 958517) (lf 999903577189629960) (lf 958517) (lf 958517)) (node (lf 12214255627) (lf 999917870841004112) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 1400971) (lf 954857684640038936) (lf 1400971) (lf 1400971)) (node (lf 1387172460461703204) (lf 15435874390) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120410684874907) (lf 134700912476192) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 972858889278636052) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 1008926169741606936) (lf 1237015) (lf 1237015)) (node (lf 869299194305118368) (lf 9150611991234194735176) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099005867797004484) (lf 1130511271360757822) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3490121) (lf 747685503771656224) (lf 3490121) (lf 3490121))) (node (node (lf 10671579287) (lf 1116987273641639980) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745161) (lf 134704670924888) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 82468069883912) (lf 7315693613) (lf 7315693613)) (node (lf 3441021) (lf 8781623050071129653290) (lf 3441021) (lf 3441021))) (node (node (lf 2617548809) (lf 109963377180726) (lf 2617548809) (lf 2617548809)) (node (lf 51132995510293) (lf 1130488178797658132) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 118753162035208) (lf 16712130743) (lf 16712130743)) (lf 14630871130)))) (node (node (node (node (lf 1597573) (lf 105562176995392) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 981884780365398070) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 1130494776001740822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 7010510422517748121612) (lf 2056411) (lf 2056411))) (node (node (lf 1433739) (lf 1008906378532012056) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 136354877866086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373646) (lf 1103509463061299236) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211559) (lf 828753600967917590) (lf 3211559) (lf 3211559))) (node (node (lf 18143619751945) (lf 981879282806980652) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111478853827) (lf 1008922873220038740) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365787996386) (lf 138003608223814) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391835) (lf 747687703466000420) (lf 3391835) (lf 3391835))) (node (node (lf 1008911880453079184) (lf 14227767348) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1654980) (lf 138001460477960) (lf 1654980) (lf 1654980)) (node (lf 974931) (lf 101166075904008) (lf 974931) (lf 974931)) (node (lf 196619) (lf 1044957171689521246) (lf 196619) (lf 196619)))) (node (node (node (lf 2483134469) (lf 123151745466379) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 12885606464) (lf 4228243499) (lf 4228243499)) (node (lf 48933972287513) (lf 1130531059885998102) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227907) (lf 675621312663830548) (lf 3227907) (lf 3227907))) (node (node (lf 1187981) (lf 105558888153112) (lf 1187981) (lf 1187981)) (node (lf 1564735) (lf 1008911876090413120) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 134702523826218) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375413) (lf 999881586957139990) (lf 3375413) (lf 3375413))) (node (node (lf 12684894363) (lf 116559775957036) (lf 12684894363) (lf 12684894363)) (node (lf 47833655337027) (lf 1117015860944044118) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121032777) (lf 1130531064717836382) (lf 8121032777) (lf 8121032777)) (node (lf 3539301) (lf 972867685371740196) (lf 3539301) (lf 3539301))) (node (node (lf 8338730055520019054755) (lf 1035937872303685684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972619) (lf 134706147213320) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 104465953177608) (lf 2023635) (lf 2023635)) (node (lf 94566456066059) (lf 1044942872669454404) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 1368199) (lf 1035953267681312868) (lf 1368199) (lf 1368199)) (node (lf 1581231) (lf 13422805064) (lf 1581231) (lf 1581231)) (node (lf 1117015867454554312) (lf 1130534358689366042) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195149) (lf 828753600833699860) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 1008922871206674456) (lf 12013756563) (lf 12013756563)) (node (lf 21475369022) (lf 981894675970048072) (lf 21475369022) (lf 21475369022)) (node (lf 15772442819) (lf 16845832262) (lf 15772442819) (lf 15772442819)) (node (lf 3506497) (lf 84667764621338) (lf 3506497) (lf 3506497))) (node (node (lf 4228128799) (lf 8043681230626878980140) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 8486529217773582450784) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609034) (lf 882786895388639240) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 91264834388006) (lf 3375481) (lf 3375481))) (node (node (lf 6912532515) (lf 1026940568519524404) (lf 6912532515) (lf 6912532515)) (node (lf 14698586323) (lf 137998105100300) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 972885277557686280) (lf 2023543) (lf 2023543)) (node (lf 100064618528822) (lf 8560289168072744091736) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 1206973497100812292) (lf 1026915279751708696) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 1130525562998865952) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211543) (lf 972858889278717972) (lf 3211543) (lf 3211543))) (node (node (lf 84022336846697872777953286) (lf 1035951066443415576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 1035937873914544200) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8560036935707285307424) (lf 3178833) (lf 3178833))) (node (node (lf 14966579351) (lf 8634058105779951190060) (lf 14966579351) (lf 14966579351)) (node (lf 15570903236) (lf 134700106678280) (lf 15570903236) (lf 15570903236)) (node (lf 69826438324303) (lf 1044917583901540360) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359103) (lf 1044939579503476798) (lf 3359103) (lf 3359103))) (node (node (lf 162734700544036) (lf 123157516910646) (lf 162734700544036) (lf 162734700544036)) (node (lf 102762974726246480931749908) (lf 1130493676355878932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583272) (lf 1044953867785797640) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 15301640203))))) (node (node (node (node (node (lf 155653) (lf 15704342539) (lf 155653) (lf 155653)) (node (lf 10994466657705893576714) (lf 12214845494) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1098997070630109380) (lf 1130507970007253012) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775325369) (lf 666609716033650700) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11610988677) (lf 109955995041816) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 14630764634) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 134702523777060) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 6051252714582900473878) (lf 3162395) (lf 3162395))) (node (node (lf 819742003734659206) (lf 125352782102552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 1026937269984608340) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 134703328395332) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 1044936279357980704) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293657) (lf 9150593961442522431532) (lf 53330676293657) (lf 53330676293657)) (node (lf 12175256455500754599946) (lf 134700912082952) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 1044919782924828680) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506559) (lf 118759604551750) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1335435) (lf 1026930675263766600) (lf 1335435) (lf 1335435)) (node (lf 11611234469) (lf 8265123229802647207990) (lf 11611234469) (lf 11611234469)) (node (lf 48934106603545) (lf 1103489670912180246) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056381) (lf 7453340366678639755276) (lf 2056381) (lf 2056381))) (node (node (lf 1433759) (lf 13422362648) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 7822320312737077985344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610177917086) (lf 134702523793446) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408169) (lf 882806692101259286) (lf 3408169) (lf 3408169))) (node (node (lf 1269787) (lf 94566456131628) (lf 1269787) (lf 1269787)) (node (lf 14295834821) (lf 1053958869493825620) (lf 14295834821) (lf 14295834821)) (node (lf 1108016365720846502) (lf 138002265931850) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 101166076182564) (lf 3318163) (lf 3318163))) (node (node (lf 3422871587) (lf 15435874356) (lf 3422871587) (lf 3422871587)) (node (lf 1695823) (lf 138002265882632) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1044925280483049480) (lf 811091) (lf 811091)) (node (lf 119855827861528) (lf 1044939574134489150) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 11074117765) (lf 8456421387) (lf 11074117765) (lf 11074117765)) (node (lf 1433771) (lf 128655746220096) (lf 1433771) (lf 1433771)) (node (lf 66526426767385) (lf 1130496975293464602) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 6125039689778361270292) (lf 3318163) (lf 3318163))) (node (node (lf 5570207763) (lf 954873077803057176) (lf 5570207763) (lf 5570207763)) (node (lf 11732696719620923834398) (lf 8486484164185122619456) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1859683) (lf 138000118366250) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 8191327228716233981974) (lf 3522869) (lf 3522869))) (node (node (lf 12684894357) (lf 126455380754476) (lf 12684894357) (lf 12684894357)) (node (lf 98530627489893313900199942) (lf 136347898544214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 747674506507681800) (lf 15638257865) (lf 15638257865)) (node (lf 3359083) (lf 855785095410728998) (lf 3359083) (lf 3359083))) (node (node (lf 6778429477) (lf 1008922871206674484) (lf 6778429477) (lf 6778429477)) (node (lf 12396644407632502259728) (lf 1103469879031496716) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 118759604551688) (lf 1859795) (lf 1859795)) (node (lf 109960223064116) (lf 122052099571782) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 1138699) (lf 126452293746699) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 126458065109076) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 134702523744288) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 101165002440724) (lf 3162383) (lf 3162383))) (node (node (lf 46732801155093) (lf 119852807929880) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575609) (lf 8265123239698251857992) (lf 12953575609) (lf 12953575609)) (node (lf 107598678076773038304280644) (lf 134704671424600) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 6125057710773940551712) (lf 3342661) (lf 3342661))) (node (node (lf 4228112407) (lf 8412670155297269645356) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 1117015861346893920) (lf 57729796874309) (lf 57729796874309)) (node (lf 1126030764498763978) (lf 999880487445102600) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3506553) (lf 999890383050244134) (lf 3506553) (lf 3506553))) (node (node (lf 127005875298467) (lf 123153758814260) (lf 127005875298467) (lf 127005875298467)) (node (lf 981901281160872082) (lf 1130525561656688652) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800679) (lf 118753161953288) (lf 8523800679) (lf 8523800679)) (lf 13422878792)))) (node (node (node (node (lf 548883) (lf 1106046) (lf 548883) (lf 548883)) (node (lf 129204227498147) (lf 900819989488533558) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775721031) (lf 137998642053140) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521802424) (lf 6272586616372495335436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 81605370723245044590002182) (lf 125351036878872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 136354475212896) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701911) (lf 137999715713060) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 7969714098252183502870) (lf 3293467) (lf 3293467))) (node (node (lf 819742003734659206) (lf 136347898544152) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613893) (lf 116556688965716) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1130525565414785092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 87966299504672) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972919787536) (lf 8634112148975479734316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14698537163) (lf 137999715434504) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 882793492458504200) (lf 16040911055) (lf 16040911055)) (node (lf 9060401163) (lf 972888582535184458) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1597603) (lf 116557292945492) (lf 1597603) (lf 1597603)) (node (lf 12684992677) (lf 8412724203990356328502) (lf 12684992677) (lf 12684992677)) (node (lf 66526426882121) (lf 1130514567211335702) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902529118) (lf 999876089399001100) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187857) (lf 15033171992) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 8412616123096857378880) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 134701315047462) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 1044936278686892054) (lf 3195179) (lf 3195179))) (node (node (lf 10404368998033136959498) (lf 8264961094718503436332) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853765) (lf 1035947767908483158) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274597) (lf 134704670638160) (lf 7047274597) (lf 7047274597)) (node (lf 3490145) (lf 1044936279626416164) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 981890277923356724) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 138003205521416) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 972868784883023880) (lf 2023669) (lf 2023669)) (node (lf 136348502523928) (lf 8560262132181328658494) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 13221798021) (lf 119855223881739) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 13422477384) (lf 11745452199) (lf 11745452199)) (node (lf 136903762026697) (lf 1130511268944838682) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 7969714097152671875092) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 1026930672914726936) (lf 10134659219) (lf 10134659219)) (node (lf 864796144030826654) (lf 1035933475868033088) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 1130525563669954602) (lf 15504023779) (lf 15504023779)) (node (lf 3211583) (lf 7010528444612839030810) (lf 3211583) (lf 3211583))) (node (node (lf 103364831690900) (lf 7822284272944942678060) (lf 103364831690900) (lf 103364831690900)) (node (lf 1646665) (lf 1008926171754922074) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1044912086343319560) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162479) (lf 101166210482214) (lf 3162479) (lf 3162479))) (node (node (lf 94569074278532) (lf 116556688949300) (lf 94569074278532) (lf 94569074278532)) (node (lf 1513262256791027728) (lf 1130494775330652172) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 991349) (lf 104458302767112) (lf 991349) (lf 991349)) (node (lf 126452897726516) (lf 1044953867785797702) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 614411) (lf 11543085080) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 14630469718) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 134700912394272) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 882786896194338836) (lf 3293455) (lf 3293455))) (node (node (lf 14295408787) (lf 128649974693912) (lf 14295408787) (lf 14295408787)) (node (lf 106115557171361) (lf 9150593976835685220424) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076773038304034852) (lf 134705745166440) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 8191093047033168429088) (lf 3260743) (lf 3260743))) (node (node (lf 10805829783) (lf 1008900880974135340) (lf 10805829783) (lf 10805829783)) (node (lf 57730333810761) (lf 1117019159881777254) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444022773874507946) (lf 747680004065902600) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3375485) (lf 8560289140584953397286) (lf 3375485) (lf 3375485))) (node (node (lf 1035927981061849222) (lf 128651317035060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133264076869) (lf 1103464382010146836) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 111056043720712) (lf 7986798647) (lf 7986798647)) (lf 1106006)))) (node (node (node (node (lf 1138821) (lf 105562176667712) (lf 1138821) (lf 1138821)) (node (lf 1053936882281627786) (lf 8412670160794827784246) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 52232641372183) (lf 1130491477466808342) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 8781343810401557757964) (lf 1007723) (lf 1007723))) (node (node (lf 1433745) (lf 954863182198259736) (lf 1433745) (lf 1433745)) (node (lf 105015642841255) (lf 136354743648356) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658228184424664121374) (lf 137999715794980) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 738672807629848598) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768329) (lf 900814488306352172) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953868501719538221060) (lf 8412724220483030745172) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805324288167) (lf 16442327110) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490135) (lf 8191327234213792120864) (lf 3490135) (lf 3490135))) (node (node (lf 12953329809) (lf 100064014286900) (lf 12953329809) (lf 12953329809)) (node (lf 15772377291) (lf 16443179016) (lf 15772377291) (lf 15772377291)) (node (lf 1949928) (lf 999887084514967560) (lf 1949928) (lf 1949928)) (node (lf 9328558104) (lf 999917876880851032) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 2483101701) (lf 119855827861590) (lf 2483101701) (lf 2483101701)) (node (lf 846771849111306380) (lf 1035927978309894198) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526963769429) (lf 1130522263792844822) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 6051207677487115059220) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 16643981336) (lf 2214731785) (lf 2214731785)) (node (lf 12953559213) (lf 8634031095177303195712) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1130525563401519142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440941) (lf 8560172038198548529174) (lf 3440941) (lf 3440941))) (node (node (lf 981871590588432522) (lf 819749698637578284) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369543813) (lf 1026943867054456918) (lf 15369543813) (lf 15369543813)) (node (lf 66527500738633) (lf 138004279394384) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424613) (lf 90165322760228) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 109956934729780) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 134705744510984) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 93463186325512) (lf 2007219) (lf 2007219)) (node (lf 11543085067) (lf 1044942872669372484) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 319495) (lf 1117015861950873696) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 1130522264061280282) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260681) (lf 738671708118220820) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 109959619084312) (lf 10403111059) (lf 10403111059)) (node (lf 864796144030826654) (lf 8486457146985404858440) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772475619) (lf 138001461477438) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 101165405175834) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 9150449846254446313516) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1035947769519194202) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084331) (lf 747678904554258440) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359091) (lf 1071957877524906022) (lf 3359091) (lf 3359091))) (node (node (lf 1026915284114751620) (lf 136347495612468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933395) (lf 1130507969470382092) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 1044939574134423560) (lf 2040053) (lf 2040053)) (node (lf 864791188308672523) (lf 1044953867785797712) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 1663115) (lf 94563771711512) (lf 1663115) (lf 1663115)) (node (lf 1387172460461703188) (lf 15704342614) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1126021967331868874) (lf 137999447359520) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227925) (lf 999880487445512212) (lf 3227925) (lf 3227925))) (node (node (lf 47830433718291) (lf 1117012562409111576) (lf 47830433718291) (lf 47830433718291)) (node (lf 1597507) (lf 1026930674659786824) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 138001460543550) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195211) (lf 747685504442744864) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 94566456410156) (lf 12819095707) (lf 12819095707)) (node (lf 99135754527527676485861384) (lf 134699569741832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 82468740972552) (lf 1957999) (lf 1957999)) (node (lf 3473789) (lf 104465953325118) (lf 3473789) (lf 3473789))) (node (node (lf 7046750245) (lf 116560447045686) (lf 7046750245) (lf 7046750245)) (node (lf 102762974726248130400632900) (lf 1103469879568367636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 122052099571720) (lf 16577781943) (lf 16577781943)) (lf 15033491552)))) (node (node (node (node (lf 1204359) (lf 954873081225707592) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 1008906378532274230) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777753) (lf 1130496975025029142) (lf 1777753) (lf 1777753)) (node (lf 1007725) (lf 8191102043237306908684) (lf 1007725) (lf 1007725))) (node (node (lf 1695883) (lf 1026920777309929496) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 15436071014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708908190) (lf 1044925281758674980) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 7969741119849947774998) (lf 3227943) (lf 3227943))) (node (node (lf 48930482233365) (lf 1008900880973856812) (lf 48930482233365) (lf 48930482233365)) (node (lf 125907571876035) (lf 8634103163766457532500) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394278) (lf 134705744511046) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 7969741127546529169444) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 704564) (lf 1335331) (lf 1335331)) (node (lf 13557596300) (lf 134703328296968) (lf 13557596300) (lf 13557596300)) (node (lf 974899) (lf 90164651393032) (lf 974899) (lf 974899)) (node (lf 1138712) (lf 882809985267433534) (lf 1138712) (lf 1138712)))) (node (node (node (lf 4630618117) (lf 125353386082390) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 119859653066816) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865689) (lf 1130534358420930582) (lf 66526426865689) (lf 66526426865689)) (node (lf 3252619) (lf 675621313334919188) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 981890277923356696) (lf 1319057) (lf 1319057)) (node (lf 35738356211759) (lf 1026926274868330560) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101313240) (lf 138001058709546) (lf 15101313240) (lf 15101313240)) (node (lf 3391797) (lf 1044917583901933590) (lf 3391797) (lf 3391797))) (node (node (lf 10403094669) (lf 11543429164) (lf 10403094669) (lf 10403094669)) (node (lf 47834058006599) (lf 123153758814294) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257893) (lf 1130534363252768862) (lf 15638257893) (lf 15638257893)) (node (lf 3359079) (lf 999889283538616356) (lf 3359079) (lf 3359079))) (node (node (lf 1351717) (lf 1117002666804314164) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 138004682096648) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 107764488110088) (lf 2023603) (lf 2023603)) (node (lf 100064618266676) (lf 8191327254005001420868) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 1677795333) (lf 1117018060974129252) (lf 1677795333) (lf 1677795333)) (node (lf 1581229) (lf 14227783764) (lf 1581229) (lf 1581229)) (node (lf 1794139) (lf 1103472079396962336) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 747678906701889556) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 1026937269984591896) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028256) (lf 1008916274136924232) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 134703731900490) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 972862187813519386) (lf 3522881) (lf 3522881))) (node (node (lf 6375612447) (lf 900814491930394668) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745223) (lf 8634103170363527299168) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288167125515646877738) (lf 81368558239752) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408249) (lf 972868784883286054) (lf 3408249) (lf 3408249))) (node (node (lf 3691372583) (lf 119855223881780) (lf 3691372583) (lf 3691372583)) (node (lf 14295916739) (lf 1130514566540247052) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 999906875724562440) (lf 8523817079) (lf 8523817079)) (lf 981884783653765174))) (node (node (node (lf 9887652990688889487364) (lf 1035922479140667416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638307680295) (lf 125358956118106) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321755) (lf 1103509462792863776) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 1044916484390387732) (lf 3227927) (lf 3227927))) (node (node (lf 84023517438318590189256710) (lf 1053965465221333016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570617411) (lf 1053952272424058952) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 1130531062570352702) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 101165807747104) (lf 3244369) (lf 3244369))) (node (node (lf 14966841503) (lf 981879285223211052) (lf 14966841503) (lf 14966841503)) (node (lf 15571026121) (lf 81372115009544) (lf 15571026121) (lf 15571026121)) (node (lf 69826438324271) (lf 101165404733448) (lf 69826438324271) (lf 69826438324271)) (node (lf 3383707) (lf 107764488126532) (lf 3383707) (lf 3383707))) (node (node (lf 1333122666856742920) (lf 125356540198966) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 102762974726248130400518164) (lf 1130494775867523092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 1071975465952673800) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 15436144742))))) (node (node (node (node (node (lf 548869) (lf 16644104312) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 8043645207327418089526) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109332) (lf 137998641971220) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136904835801273) (lf 7010438364923710062604) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1155205) (lf 116553870114840) (lf 1155205) (lf 1155205)) (node (lf 11437512784544503578646) (lf 125359358771296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 138001058660388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 828750302432985110) (lf 3195163) (lf 3195163))) (node (node (lf 86871553228934) (lf 126452293746712) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161633475) (lf 1035944469373567060) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 138001863278660) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 7969849211738563002400) (lf 3424597) (lf 3424597))) (node (node (lf 10625612834976808763408) (lf 1008900882987483180) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12175328513094792527882) (lf 87969184874504) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943847) (lf 738678302235164680) (lf 16040943847) (lf 16040943847)) (node (lf 3539327) (lf 122058139484230) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1597579) (lf 1035937874518523976) (lf 1597579) (lf 1597579)) (node (lf 12684992683) (lf 8412697182392592056374) (lf 12684992683) (lf 12684992683)) (node (lf 53332287348809) (lf 1130511268676403222) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007229) (lf 8191210129628363997196) (lf 2007229) (lf 2007229))) (node (node (lf 1695903) (lf 14227767320) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 900825484362317888) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 138001058676774) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 101165136740374) (lf 3457321) (lf 3457321))) (node (node (lf 1270031589404983306) (lf 100067101294636) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15369576645) (lf 1117009264277127252) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 1130525565817438282) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 101166076264484) (lf 3375457) (lf 3375457))) (node (node (lf 6644097059) (lf 15704342580) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 16442327048) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 101166210138120) (lf 811059) (lf 811059)) (node (lf 123154362794008) (lf 972881979022901310) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 13221601413) (lf 1008926172627337306) (lf 13221601413) (lf 13221601413)) (node (lf 1433767) (lf 136352327729216) (lf 1433767) (lf 1433767)) (node (lf 103971162662587912732344344) (lf 134702523695130) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 109956934729752) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608588390430) (lf 8486511185782886891584) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 1130514568553513002) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 8560289131788860375062) (lf 3359031) (lf 3359031))) (node (node (lf 12684894349) (lf 128654404042796) (lf 12684894349) (lf 12684894349)) (node (lf 98531217785703672605851654) (lf 8412724223781565628506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 101164465094664) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391851) (lf 882806693175001126) (lf 3391851) (lf 3391851))) (node (node (lf 55528894341157) (lf 1026937269984591924) (lf 55528894341157) (lf 55528894341157)) (node (lf 1513254010252492816) (lf 1130491476795719692) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859763) (lf 122058139484168) (lf 1859763) (lf 1859763)) (node (lf 9060401204) (lf 127550328799302) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 106507) (lf 128651317035019) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 128657088397396) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961290) (lf 138001058627616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 101165002522644) (lf 3211535) (lf 3211535))) (node (node (lf 46732801122309) (lf 123151745466392) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691389089) (lf 981894678385999944) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304280612) (lf 138003206307928) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 738678304516898848) (lf 3162439) (lf 3162439))) (node (node (lf 6375596055) (lf 8634031084182186917932) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 9150621013826612281444) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126030764498763946) (lf 1044916484389896200) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3539321) (lf 1044926379995037734) (lf 3539321) (lf 3539321))) (node (node (lf 127005875364007) (lf 1117018059967332404) (lf 127005875364007) (lf 127005875364007)) (node (lf 1744981) (lf 1103509461450686476) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 122052099489800) (lf 8523800663) (lf 8523800663)) (lf 13422362635)))) (node (node (node (node (lf 548899) (lf 1032203) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 954863182332723254) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232775720983) (lf 1130525562193559572) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121530463204868280) (lf 7010456379322219577356) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1187979) (lf 136347495333912) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 15033417824) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909938767) (lf 1130514568150859812) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 8191075027137100775446) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768341) (lf 819749693805723692) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042021443) (lf 8265123246295321624660) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214755541699262988326) (lf 1103512763743715396) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359063) (lf 972865486348402720) (lf 3359063) (lf 3359063))) (node (node (lf 12953329823) (lf 12214255668) (lf 12953329823) (lf 12953329823)) (node (lf 15772278987) (lf 137999849668616) (lf 15772278987) (lf 15772278987)) (node (lf 16040911023) (lf 87965628104712) (lf 16040911023) (lf 16040911023)) (node (lf 94567060045848) (lf 118759604551760) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 7158066364012550996100) (lf 1008922873824018516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185293) (lf 1008906380545622070) (lf 11611185293) (lf 11611185293)) (node (lf 48934106505241) (lf 134700241387542) (lf 48934106505241) (lf 48934106505241)) (node (lf 14093884496544902529086) (lf 1071933684510670860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1140957193) (lf 15301640216) (lf 1140957193) (lf 1140957193)) (node (lf 16644513974) (lf 8486403099391829803072) (lf 16644513974) (lf 16644513974)) (node (lf 53332689952801) (lf 137999849930790) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 8560145016600784257046) (lf 3244331) (lf 3244331))) (node (node (lf 10671579283) (lf 8412535047308448284716) (lf 10671579283) (lf 10671579283)) (node (lf 125907571875973) (lf 1053962166686400598) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 138003205521488) (lf 66527500755017) (lf 66527500755017)) (node (lf 3514795) (lf 1071957877390688292) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 1026926274868150324) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 134705073340424) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 999890383049900040) (lf 2056437) (lf 2056437)) (node (lf 9060728856) (lf 107757508804676) (lf 9060728856) (lf 9060728856)))) (node (node (node (lf 1105927) (lf 119856096591962) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930377) (lf 137999044624410) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 8560009907512451268628) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 1035937872303685656) (lf 10403094675) (lf 10403094675)) (node (lf 105565935550638) (lf 954873077937373256) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772459235) (lf 1130531061228175402) (lf 15772459235) (lf 15772459235)) (node (lf 3244351) (lf 765696604417376282) (lf 3244351) (lf 3244351))) (node (node (lf 103364831690892) (lf 8412580083304722071596) (lf 103364831690892) (lf 103364831690892)) (node (lf 44535120453701) (lf 8486529214475047567450) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016073) (lf 675621309442588680) (lf 16712016073) (lf 16712016073)) (node (lf 3285391) (lf 972878685722574886) (lf 3285391) (lf 3285391))) (node (node (lf 125355869642914) (lf 119852807929908) (lf 125355869642914) (lf 125355869642914)) (node (lf 1728595) (lf 1103475376589717516) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 104458973855752) (lf 958565) (lf 958565)) (node (lf 136348502523956) (lf 1071975465952673862) (lf 136348502523956) (lf 136348502523956)))) (node (node (node (lf 1155211) (lf 864785690750451736) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 15033172054) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 137999447277600) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 909808493555925012) (lf 3326223) (lf 3326223))) (node (node (lf 14295408773) (lf 136347495612440) (lf 14295408773) (lf 14295408773)) (node (lf 12953559201) (lf 1008916276150272072) (lf 12953559201) (lf 12953559201)) (node (lf 128108474425541) (lf 134706147819630) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 8560027928508030550048) (lf 3342663) (lf 3342663))) (node (node (lf 12819112095) (lf 1026915279752052780) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852041) (lf 1117021358905032810) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742821) (lf 101165136265224) (lf 7315742821) (lf 7315742821)) (node (lf 3391869) (lf 93463857643562) (lf 3391869) (lf 3391869))) (node (node (lf 1035927981531652230) (lf 136347898544180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51133264076821) (lf 675621316220600340) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 972888576092618760) (lf 7986667575) (lf 7986667575)) (lf 704523)))) (node (node (node (node (lf 1204357) (lf 1053947875249963072) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 8486457137089800208438) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65426780905495) (lf 1103472078725873686) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007707) (lf 720652910891106316) (lf 1007707) (lf 1007707))) (node (node (lf 1695889) (lf 100061329932312) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 15301853284) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195727) (lf 1103500666968145956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293473) (lf 7969732112650693017622) (lf 3293473) (lf 3293473))) (node (node (lf 48930482233367) (lf 954857684640104492) (lf 48930482233367) (lf 48930482233367)) (node (lf 97926681115941660810297348) (lf 8486511196778003169364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526567) (lf 16844980294) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277145) (lf 8560289137286418513952) (lf 3277145) (lf 3277145))) (node (node (lf 15100813457) (lf 12885426228) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 16845832200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007735) (lf 1044923081459761160) (lf 1007735) (lf 1007735)) (node (lf 100064618266648) (lf 1044953873154637912) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 4630585349) (lf 119852807929867) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (node (lf 53332287332377) (lf 1130525562327777302) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 6124994653782087483412) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 1032216) (lf 5435957257) (lf 5435957257)) (node (lf 1581245) (lf 9150539929242110165056) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517664) (lf 1103509463195516966) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457325) (lf 82468741365782) (lf 3457325) (lf 3457325))) (node (node (lf 10805797013) (lf 105564659515436) (lf 10805797013) (lf 10805797013)) (node (lf 125908377182341) (lf 1035951066443415638) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032805) (lf 138004682096720) (lf 8121032805) (lf 8121032805)) (node (lf 3457381) (lf 972867685371658276) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 981894675969933364) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 127551604064264) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 972870983906312200) (lf 2056439) (lf 2056439)) (node (lf 11543863340) (lf 972885277557784644) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 581639) (lf 123154363039840) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (node (lf 136354006204616) (lf 1130525562596212762) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326217) (lf 7969732111551181389844) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 116554004594712) (lf 12013723795) (lf 12013723795)) (node (lf 105015575691422) (lf 9150539933640156676168) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007363) (lf 134703329247300) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 972878684917268506) (lf 3408193) (lf 3408193))) (node (node (lf 2214846491) (lf 7822320301741961707564) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 1053962168028708954) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076801067) (lf 101165002031112) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391859) (lf 7969849215037097885734) (lf 3391859) (lf 3391859))) (node (node (lf 125355869642884) (lf 8456421428) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107619411) (lf 1103489670241091596) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 107756837699592) (lf 2007269) (lf 2007269)) (node (lf 900819990092513334) (lf 1071975465952673872) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 1155085) (lf 981879282806915096) (lf 1155085) (lf 1155085)) (node (lf 11363716796102272647188) (lf 16643981398) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1126021967331868826) (lf 1103500666699710496) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277077) (lf 1044916484390305812) (lf 3277077) (lf 3277077))) (node (node (lf 47830836387863) (lf 119855223881752) (lf 47830836387863) (lf 47830836387863)) (node (lf 4765294659) (lf 8634112164368642523208) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 1130514569895690302) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260747) (lf 7969741125347505913888) (lf 3260747) (lf 3260747))) (node (node (lf 14966579355) (lf 8265123224305089069100) (lf 14966579355) (lf 14966579355)) (node (lf 128107668906181) (lf 137998104625160) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438324327) (lf 972859988789870600) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506557) (lf 972881985465417790) (lf 3506557) (lf 3506557))) (node (node (lf 7046750217) (lf 12214517814) (lf 7046750217) (lf 7046750217)) (node (lf 102762974726248130400632852) (lf 1130491477332590612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 127550328799240) (lf 2039929) (lf 2039929)) (lf 15033524320)))) (node (node (node (node (lf 1335431) (lf 109960223178824) (lf 1335431) (lf 1335431)) (node (lf 1351104630041640972) (lf 1053942375477067830) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53332287348821) (lf 134702523662358) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007709) (lf 8191120057635816423436) (lf 1007709) (lf 1007709))) (node (node (lf 1302663) (lf 1053942375476805656) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 136355146301546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373598) (lf 1130531060825522212) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260711) (lf 8191102048734865047574) (lf 3260711) (lf 3260711))) (node (node (lf 48929945329673) (lf 1026915279751774252) (lf 48929945329673) (lf 48929945329673)) (node (lf 14295802051) (lf 9150611997831264501844) (lf 14295802051) (lf 14295802051)) (node (lf 1071984270166999206) (lf 138004279394374) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490139) (lf 8191102056431446442020) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 14630469684) (lf 2617548835) (lf 2617548835)) (node (lf 1654924) (lf 138001863180296) (lf 1654924) (lf 1654924)) (node (lf 1007715) (lf 90165322481672) (lf 1007715) (lf 1007715)) (node (lf 109960223064088) (lf 7969876249829001691198) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 2483200005) (lf 126452897726550) (lf 2483200005) (lf 2483200005)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 1130491477735243802) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 7969669061156398088212) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 1026926274868150296) (lf 1204243) (lf 1204243)) (node (lf 69823350956087) (lf 1116998268757917760) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958062240) (lf 1130507971483648042) (lf 123709958062240) (lf 123709958062240)) (node (lf 3424565) (lf 972859988790345750) (lf 3424565) (lf 3424565))) (node (node (lf 12684845205) (lf 119858310889516) (lf 12684845205) (lf 12684845205)) (node (lf 56630687899719) (lf 125352782102614) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 666609712007053320) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408231) (lf 1044925280483409956) (lf 3408231) (lf 3408231))) (node (node (lf 55528894275619) (lf 109959619084340) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040845519) (lf 1130484879725854732) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 12348604424) (lf 2056419) (lf 2056419)) (node (lf 1105972) (lf 8781623064364780814404) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1677860873) (lf 125352782102539) (lf 1677860873) (lf 1677860873)) (node (lf 1417361) (lf 119860995244116) (lf 1417361) (lf 1417361)) (node (lf 52233044189259) (lf 1130493677161185312) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260685) (lf 747678907372978196) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 1053958868151468056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 21475368992) (lf 1026930672914841672) (lf 21475368992) (lf 21475368992)) (node (lf 1876069) (lf 138002266783818) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1044919782925189146) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 954857684774584364) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 9150612004428334268512) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176132714901618730) (lf 909808493555515400) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424633) (lf 999890383050162214) (lf 3424633) (lf 3424633))) (node (node (lf 6912598055) (lf 1026943867054456884) (lf 6912598055) (lf 6912598055)) (node (lf 14295916691) (lf 134699570298892) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1044942872669356040) (lf 8121147495) (lf 8121147495)) (lf 1035927978913873974))) (node (node (node (lf 9731940485) (lf 1053936877918584856) (lf 9731940485) (lf 9731940485)) (node (lf 30239992635415) (lf 126458467762266) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 1130531060557086752) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 1071938082557263892) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279848181766) (lf 1117015860944044056) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6644359235) (lf 1117002667207360584) (lf 6644359235) (lf 6644359235)) (node (lf 57731273252903) (lf 1130534361105285182) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260753) (lf 101165807829024) (lf 3260753) (lf 3260753))) (node (node (lf 8191210140627843104918) (lf 8412724198492798189612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127557845983428) (lf 137998641561608) (lf 127557845983428) (lf 127557845983428)) (node (lf 69826438291535) (lf 84667093172232) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408255) (lf 107764488208452) (lf 3408255) (lf 3408255))) (node (node (lf 162734700527624) (lf 126456051843126) (lf 162734700527624) (lf 162734700527624)) (node (lf 119311307530437) (lf 1130496974890811412) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988130267224) (lf 1044957166320730120) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 15435874315))))))
set_option maxRecDepth 524288 in
private def p34226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12b459c511180b203340844803a27e4444609912b18ae05ec30c8803021544ae30d8619150244ec8045111a0fe44fc30d86191502402488880cf026e41c40bb8c37091613045455111a27e41fc2d785c1228a101c88882af2255444630d8619150240242258a75093644428a2c61914ce41fc89f8bf1134e186407288b28c97192c3855143848e41da8a0c72b096d44fe30c8a01116603e453a51338c4a0294049816b2266098a89ec2e5059d44ee2488a74a27317742fd513780e2186c09a86250052005c0679135839a44ce11781528e371dc438d475f8ec21d7a898c66d011944be625907f184544b6609910d17e144ae6109129a0fe3122893c7150e5e1e12382c7710e0944961cb8cf6a247085c65f51219886312c2e185b70c32304c15282811401447e1728c488c63179c2468630a23701c430c911aa23b05d416b511b842a084c01480a520e144662948ff6a0ff05cc83f5117806200cc5ea813d18092efe08a811117ee04e45df51158efa1dec82d50c7988a1564628449f893e2e0a857c053199a33148638167215d444e1da8caea223124461b510f82f20a3c16b510d819e4232885cc7102b230b2876d0ed1826055c60a510982aa318c0ab8159188a41fc60e50b9a172441e02a866b0d3e02342bf81e2a20b081c881c08d0c721ab2355c7690d554406018807aa1ff068c28381e2a1fb1d6434e50fb822203ea87cc7590ca543de02c810aa1eb156465850bd822a061a080c053011a42f408050f1817e031c87850f386020e8a878d08d188543be05382d6a1db05640af8c3ea1d7170c2db816f21220a8416b50e99962141c68950e78ed6196a872cc430a0e313a7fec5ab0c463ff43aa50e38d56082a326c64d0c6142262d590890e61438633287690cb1437e1d983b71a2543763778647811a191c337463d8c7a436e334808ca1b302341a3866921af1d6437550d580aa015c65750d385f610541a550d18c361292867c507068d43360148216a197156417d8465071541fe038907ea19319f407d50c7817e031c8468c44a18b031c85d50c3a17a023285dd0bb011943063ac867ca17f105461050bd8cfa1d6433450bb8cd642e680e80faa16f156461650b580d201ac62250b38ed219e2858c5450a3541f683e864ea15f105408050ad84a6016c14681e88d171d3c34550878c3206c410b4cf1a10e425467850ab85b2061a854c1c516694256172828d059d421e8438ca1197207cc5de5087a10e08bc84a50a785b209ec1675087a13e18948438175029d421e124908705a542963b58686a147186c1cc8d231a2234dc17b834f0c6a34f4850c3bb09491bde3b486e68c6b0ea402b8163011a199433486350c7a1bec37583c5090e0d12320c6870c731dac333400982521a1c34586390c82199c37b808d00120e1284fc16f04920ba41695095a12a33c284ec68f0311423e0638053211d426e16980ab05b20e940c3808d213341f4347509784920b5a83cc5c30b6e016402d82a120f1425612482e505a6424e0498262a12305bc17382d2a11f199433386690c6a18e431e868f0d0e19f40c48129090e03f2846c17520e1422e33f874f0d3d19ce3b58672a1131df43aa508785ca33c2841c0732105404e03a90128c8b191435050858efe1d1e3b88746a0ff186c83f5083849e084a0e7c1cf0032075a840c07120ff035409a507d8ed2199283dc3b51a4541e604f80a105ad41de0d481e8a0eb100c07850738bba18bc3b6cfef1fb919363bd864d0eda188a838c61b20df01c409a4ff18bba3fc2168c5270b290b3e16880a5059d41b630c82570b2241ae05382d2a0d317641928404836b06cc0da85caa0cf078474e50658baa11342a386088c97192c3b25063856e41862ec8628a0bf02041d1505d8bbe14bc7ee505b8bba411a35ec7710d79416631a86fb078d415e2f5833f083141560be82d320a702a425150518be61754153860ca07b175481e504f8bd218c2826c18505b91b1e3be86c6a097153c2ca50498e0a1dc439450478c2618c280bc77b0efa1aea35fc2750c46405c35f45fd8b9a17f2822c5d50c51410e07c82868e0f1d84383504180c210bc6bb47198e061df438c503f8e321df43ad503d8a86182281dc0bd04c540e62ea854f0c1140de0cc84c28c9319243658286a06b1c0c387c77d0e1d40ce3b086bea063098412d80aaa05f17bc215902d81f2106a815c5bf0b623ffa108c24d042140a61ca839aa04f12d4395c75f0ec21caa812c5d709e5408e2e8842107a20fd21aec35d1be60d646f2435d86da37dc1ae8de2a0430ad4314436d86da0d5c6f44001800e001400083a906ae10441a280fd203f1bb480ec74f0cfd406e2e784ed2033188c39a90178ec21dca0d7c1ad035e172a80ac0750c322ec4809c3bb072d4046303845aa01f1654125900d877e02aa740ce811c82104473a500b874e0f22307c5d50c1d402630c8aa0a00f1b9c802c7690df5127e5d284651761126e24f80a70935400e15c8628a00317042d98fff856e18a27fec77d0ed93fee12882129ff306c41074ff78b9a17ec2738ff58eba1cce3b887329fe711f42344ff18bf618bc7f7c75b1fdb1df43bd4feb8b9a14ec21f85fe9fd317342f185fc9fcf0f741ef802e9fcb17342fe859d04e53f8e0d8824d03e13f8623e8617090e0f5c2334fdf83c207ea7eec5cd0bf1) (ReplayFast.packedGroup 6 0xe5a855d07f02ee30dc8cd8175184608fc0b58c15016a05540528051233a023433287690cb242ac8808bc0a33f0b6410c8262a15741fc0bb8c37233605d4611823f02d6305405a815500a202948ce808d0cca1da4347813d17e2046c0f990aaa33b01ac0338c1d230a2f028cdc3b5185544ce0ba816b18d204540bb8cfb02aa01448998c05018203f420a8cf4a26705d40b58c69016a05dc67d815500a204f45ea8067224142ae0b5907f02aa306460a90ab22651a7e0aa8093014a189411a8c5f2156098a2bcc239034601ac30c866b0d3e02340f184fb0af2164483d8d3ca23b092488e5199818e057c0358281232f049c8b08689a1821a2231cc011011a18e431b41098b8616dc08d8115180630840668059020e04240bc829c851f0a3c89e519598d20b941595193819a462a8c8c1a30586186436786d30eb21c9434e866d03c6023427d83b920f6463e1258590a2df06ac8b7518d80b204228c5c05902f6041a8c1c0c302c201a48c1518780b203348c3518980b2461e0b681068ddf1b54377518580de18641148212a3070b0c09386d30e4a1a32870d0e1011908ae022822b230306ac0e6517f8ed645f6333808c8c8302343208126a2f70bc41595005811a0f2c8028664a2f3092c2ca5177816a02bc6308139179945d603984aca2e7455416f51718176098a8b7c61900e6089410a44f3822213ca895c693030d42b60d490ac986b44ac61a516d818e45ae08a8bc2a2d317dc157516580a202bc8b25167845e053a8b2c07900c6458e87c865ca2c3031c07d515d88fa0f5c2438468a2a7121c5b05009817a40228a7c05b228544e60ba908784920b4a804c16b20e20074014907f00e2170c2db909f054a091c0f58bf301552efe044823490cf01ac10244899006075c5df900910ce421c244907f00e2170c2db861902d641c400e909f054a076405e8247015607ac5f985270a8607ec35486df0ece2a7c5fdc5cd2271219e5fd81d700e212240b59071027200a4433514d8c4a091c1318093017644b683880cf02a52fee0eb907f177e44b460c8489026e2fec0889150a25b075c4018c55039a421e83f85c30b6e00a40d4908d0549315603886250c36005c0248045026a05ac0a94bf38b1a16525dfc1bd03ae01c430c848902d641c409c802922a607044a388678c4a186411a8697848a085a256c619229d122602881d720fe01c4401827b0c36170c2db8619095a0b645df82a717e602940aa817502ee0a94843915100be31545ab8867225a04548978c37183a08ec16386d30e4a19b434b808d0912062a896c05118d231ec631823b058e1b4c392866d2243023488fc3ab076a345a62ad07f225630d40ba8177223e30546348c7b022218ac5fb8c551901447e83f912b186a05d40bb811b022a2fc48978c370c5630f462ac4c10b26115422c840306f52fce0eb861915ee22ca5e1c051016a05640c380fb21821a4a57bc62520e2033c0a9807720fe2bda5dfc1d720fe200c31285c30b6e0a7c886815300ee454457bcbbf17e213ce08d8c14895b075c83f88030b8616dc256829f054205d412982d2895b075c401915120fe01c431285af0c36170c2df85b7225630d457b811b022a2fc4896813d019e0a9409a82470126421c13182350352012425681d301e2149c2794af7a0fe44ac61a80710c4a16bc30d85c30b7e16dc60a811117ee443409e80cf054a04d402d82470126421c1318235035201240f581d301e214f4279c40309e512b608a8c551875075e5c184ad223e075a33cc6eb068d075e25688030b8616dc30c81d718260a7c1788c3f022a22ca330c25d0399075e8a884ad229a2fcc40186250b8616dc30c806117860a7462182f103e607dc6208c590092053c11781d70b26152c29e8c5b21ca2bda256c803095a19e43308bc30b8616dc14e8c4303ee316462ac60705652f0e401829118911986256867922a2017402f8661229a2fcc6099121022a091c61f80bd04c6086462a819b094e12ec0a18c5318ae2f0c1d583cb00ce01e48abc7010daa198a62acc130c3205c462b8c4f082a29d233cc66100a2200c13d909f049230fc169915d016a05540bc817d1826315c08a80630c9e1da433c80ff082a313a330c06122a112b662a84ad0cc20dbc62944ad98aa186484f8249187e0b4c0bc817d1826315c25f84ac8cc3455c62c8c55229a2fcc2d785c11896458c8b08c43224207cc11f80cd18820124078840509e2073c0e98219045e08940ce8bc3188a42d40578031040e01e435887250cc145860288803048e45748af916100c6046462482911825458e62a8619017a314c61f84c309662a2a8b0c6530eb21bf432787690e9a091c02d914d17e61894131859318a6316c12183ad0796160c25984fb187e07ac0d481b1028608d28afc0b718a5457601880351786456e6209159817608bc13151578b5e16dc2938609056631228aac75f0db1191e3238700a2a718644d3514d98922e0c8a6880305664544088811f182631541488607188607dc62c51518c3222ca8a6d14d1705453e0d8824d042d453662486191166046c1788c3ea297129c24d46438e4a190a8a4cc370c5630f28a3c24703d145162fd913f8c461d743b8876ea2771b04353c7530d4d41f6046907d00c544ae8958c1502422e02895c119022e2e2261acc3518f204545d644ad881e)) (q (ReplayFast.packedGroup 6 0x5fc2428115016a014403180350d3d327e30d86870ed61a448a5818898bf0b6415e827b059e045465482bf116d3156018807897fb13ec2c8465f99a245bc65042bd85b2060407f8625029e15e432f80690c4a060407f814f00a204540aa82bd0cbd2fde06381268d3f02948c291591932320c0be91991911197e07f80a503e6456a2bcc0ff022a05540288c4300d20af6063919681ff029c05280990c36170c2db861920fe05d40bb816b0af2327c15e80ff054a45dc65a8c6117fa32ac651911b042e08640168397196201b48d791a7230a1d3c5e6865f00f1196e03c8bcc81ff327c0b5817722ea41dc32d911f01fd196e0358c63198a10542608ccb095e20ea07fd077193e05ac0bb80ff22ea318c2608ccb11ee3312279c21900f103fe64f816b02ea41fc0aa80510d3e03fc279811518d22fdc11d8031011a19943b4865900f2086410d8c5518bd03fe34f82bd193e05d40aa805101fe001488b80fb0476430a07fd077193e05ac0bb817502aa014432d869f01fe023411d8c69098233e467a88f7895e105453740ff857a327c0b5815500a2186c33286690cd61da43ac874f0d1e19f407d80ff01822fdc8d38189091a23da5fbcbc7027a2fda34fc16b2351196e8ba8125091205ac0aa805100ee02bc32d82190406086c04686650ed21a3c34f8c55835231540e6465b815e41dc15e8c9f02ea055402880790cba196c3ac876b0cfa199c07f808d082a42f611d8cf4a0ef45d415e8c9f02d605dc0ba8155012602940288cfb18f6333405a811500d608ec83b808d0cca19a43b487590cb21a3c33e90bd01f60b6400280c1181e098c09e821900f22f9283bc1771a360ea469842bd857a05dc13d8579196a41dc64c9175199a049424480a7014a027c04c861b0c3207e40f48d3b005a42641cb8d3d0ab2349a15ecc9f0af205ac0ba8155014e029404c80510c36186488091771952318408a911317fa32ac651911b042e08640168397196201b415e876b0cb601e48c28bcc857b199c348808d057a061a655c5792226327c0ba8ca922ee04942448155014e0294028861900d608ec04686690eb21bac6558cb10ab232e42c884fb21a632ba5fec03100662f3409e8bfc995715e48898c9f014e0264028861b0c320e5c65782f5060210541a283551955440688f9175193e05d488086eb0dda1d643a786690cfe46d48d98cbf226608f467f81f9213233f28d9d1b522021bac3ac866922ea05ac0aa8051236e318c05a81f92366333c0369099011a46e61218cd0a36f440437587590cd205ac0aa805100d608ec8d4808ca36b440437587590cd209ec0b5817502aa014483b91b51912317c035823b016a02328dad17520ee320a880d101236745d413d8c9f02d605d40aa80a7014a027c04c80510c3618640f4802d072e31c467b8cc7016a0454035823b011a19943b4868f030e344c15f841514f144068ba827b193e049424480a5013e0144880855903de13ec8698cc4a0ef029404f9076a20309ec64f80a5013e01440f481ef035213ec8698d23213232340fc8d1e993f440413d8c9ea3630d541a3519d89f607aa880d07f02ee30dc8cd8175184615e460d9175183a08ec0b58c15016a0554028806b011a19b439287510cca1da437d80a5013e440460c81a903d613ec8ce8c3d0a2630ec6158c3106c2468e25783caa33b18ac2c25101a0fe05dc61b919b02ea308c2bc8c1b22ea307411d816b182a02d40aa805100d60234335874f0da2024c0528625037a07e461d9099187a18ac16382d9177e098a84cc0a7014a18642898590993f41fc2bc8c1b22ea30740928489014e029404f80990c3618648a1914703de306401681f9072e30ec61685130ab230f22bcc16b02ee05d483f8155014e029402885c30b6e18640ec82a5213215e460a8c23186e02d411f919b233a023433487590d3a07cc60c916f183a068c0f184fb0b2230f43158a0494570ee483d4579824a12240ba81f303ee468c2bc8c89234233f22bcc0a5234605ac0f981f72352426483f81750b8616dc0ec82a5024a12240bb8155014e014464f806b034615e43a791af236244045159159193146c60b58177234a469c69e85931a7546968d28c7ea35f186c4fc510180a205ac0f981f72352049424480a5014e05540bb909920fe05d42e185b703b20a9464f85790e9e068c03580990c3618642ac8a2b2202349a515c23f213241fc0ba85c30b6e0764152816b02aa014430d83b90c56023451586690eb21a740f1850718de469e34a867f02aa014408a80ff090e062264fd1ab2362326464f8593194246bc64a51a382d607cc0fb91a9213241fc0ba85c30b6e076415282d92346469c8d591b31906097488d51b382d605dc8d8d16f199a333c2c98cd1199646be260862b095e28ba8d6c66b0e9e1b428d5cc6322de317a8d4c0b5016e31d28d3c23f21320494244816b02ee055405380a500a215e43a786950da20b1c85e8c7b18fe18ac8d2c593190142f60aa90bca3474264092848902d605dc0ba8155014e02940288c69191202d408a916f197e42ae2bc874f0d2a061a84cc125091205ac0bb817502aa0144855828118d233ec0f981f703ba02d408a8c8919fa45bc65f806b23420b642c98cff19f20ee4257808d213206328d0d16f197e029c05280990c3618648ac859319fe156467b9101a1e6) (ReplayFast.packedGroup 6 0xaf615e8179071215e62bc8241048632a22bcccb9047e33fa1c4c5790af60e2469e80ff18b601a40aa805120f60234333876b0d0e029c04c861b0c32049c095800d08ca34ac1cb8d23060234441aa86351a6d0e262bc857b071232d45fe83b71a352ff65fe8ccd034603fc62b806902aa029c04c80510c36186404686670cd21dac3ac86ad0dd6082c2ac8d27072e346c17a83010a0e31068d88d0c97fb029404c8619042e1c8e0d581f319310e261dc857901fe0554053809900a2186c30c83890912310c39190b5218e02341cb866921ca313c17a83010eb2313437591b08e4703fc24ad16f03e631021c4c2bd02da0e2424a8c6103e646aa24ac3b90af205540288069011a19a43ac86eb07122ff4335874f0e4619943b48659057a05e405280990c3232ac315849508ca331c1099185043231545ee4cab80d2029404c8619197e084c8c2821918aa2f5224ac2bd02da055424a84af199603fc0528625230a053a63fcc55179131e630d8cbf198e18ac2328b5497fb029c052809900a2186c30c8397005a0bd418082171982328c2aa8cc4871315e42df85b70a4a0e222aac50723610e2604c80a70c36186415e817902da0ee40aa805100d20234333876b0dea19ac3a786d107120e5c17a86690eb21bac2aa8c6118ea31bc1ad90ce8aab15ec15e816d098205e41dc815500a201a404686650ed21bec2aa862b153a2a3c2578b579a2e19e62838cb28aab33e467a84af06b60f121c4c069077205541418cf708ca15641c442838c36184430c862b150a0b24550846508c611842ab855519622dc413ec28304fa3ff22bcc2bd02da46a215ec2bd014a026430c8c1b0af2307410b81ab03e630622bcc2bd183615e433c8c3c8d9f02dc618467983ee164c61d4579857a306c11c857b186e466c07f8c1300d2055405280510c3618642bc8c2d08ca15645ab862b184643ac60a80b5011a199c3b586f5071115e62bc80ff182601a40aa80a70132014430d8619072e30ac17a83010a0e309c01b8355068e1ba4375876b0eb218dc3348011011a030c05a80af17e230540a18bc08af70af42e185b70c3205f40bd82a5183607dc61d8593187a15ec0f08a050aee28022bdc2bd02f6306c0fb8c3b0b2619e4367857b153919e62df85b70c32149454c457b82f60af460d81f71876164c61e80ff182605f461181f3183245bc60e8069047e05c460a80b502aa029c04c80510c3618642ac857b185a02341cb8669186230ac17a875906b619e2367c5bf0b6e14922bcc0a5013218640ce81a3042e307215ec5c30b6e03cc15e8579211e31e415d82a50d9d1f568d6808c8d9f0a0411f80ff02aa029c02881f30d9e30fc8558c4918820bc48b7915f0faa464462246cf83e60a0411f8155014e0294028861900d231fc8d491ab0346281416186cf0da21d643a7869d220e078c5fe8c8098ff0a040b8900b22060bc46754c798af20af407980ff014a444c8808c7918d2312c03481f303ee33541788caa98f3029407982bd222644042bc90eb01fe30fc063806902aa07cc0fb8c67235631fc63c913ca11f0af407980ff014a423c8899105189643ac61f511382e205f46345105818e01a484782d90af20af40798155014a44040f981f7195643ac1678c67235631fc63cc27b235208e48d283b90202103c63c8607232932ae0aa8093014a01446558c8919fa098c8b791590b26468410c8cbf17aa33fc11c80af077244123abc7710eae16aa880ccfb21d631ea847c2d90af20af407980ff0b8616dc15d82a5211e42ac880910380d208fc0aa8093014a01440f981f7193234ec131916f22b2164c10c8ccd17ca34f469881a3015e0eb48818204a20308fc0b8806918de31d40aa80510c3602dc1ad83a921e3023433290c38ed2126c37d84a7079542ae62b8171187d423e140900ba35e281424889f68af30af407980a50b8616dc63090eb02e20a946548cb50af232bc20a89f7057e29e262fc61b235e0afc54246538c3628f22bcc2bd18c205c465a861b0af2292451e8491147515e615e818f18c10af615e85790ca6317c13d913d194d317e15e85790ca643c48b54bc38756345a329c65304f605f489e8ceb178607cc6434bc381fe31240348115016a0554028916f197a423c11c91208ca705f408a80b501fe055405380a500a245b424481f3188245bc8558c448af30af408a80ff0ca615e45e18c4a8af3194c2bc82bd022a02d411f81f718be2f0c07f8619014a026410990b502aa014462c8c450346164c6298c5b075a0234872866921fa078a62fc5790ca607cc15e818101fe18948b69167188115e632985789787031c5e14653830203cc07f817f057a194c07f8c43022a02d40aa869e8dff086462a469f818e01a464f81268ca7060407980ff02fe045405a8155014a0144312861b0502312c03480c7029e061c3498695230a1d643a78cbf0ca619f433586ff047203f4046849b094e1a7c031833d19e91a7e01b8cf3073233e48058cf6857b0b6415e869f18bd41de07f8c4b018e01a408a80b5014e0264028861b0c32018c32787690c66004417a839719ee0bec67a4cab814a026430c819d0346448a34fc27b059e0a0408a80b502aa32ac0c486930eb2194c34f8cf906b633d2655c18101fe09ec16780f302fe186c8a5469f8c4a060407f814f04f60b3c1408c4b01e6))) (q (q (ReplayFast.packedGroup 6 0xaf48ba90b502aa31bc6158bc1022a327a5e1d0bd22ea33125e0cbf718551bbe80f8cc08cdf437c87542c5858a0af407f817f212a15f466d42c5857a15f434f9175198a03fc85a815500a205e467a823b011a199433387690ed61bec34386ad0cde049c00582050432346c07f82bd22ea42d40aa8051011a19ac3a786d10afa024c0528d230c564494162469f9786346a337c57d057a426468d8c6f1a3e2ff468b457d81fe0af48ba90b502aa014433786ef0afa316c6228d2f047a02322becbc10cde0af48ba861b0c321a7c540857d02fa32fc67f8d070ab233da2bed0c30d3e32ac377866f01fe0af48ba90b502aa01442be90a701191a7e6558bc102aa309c0be91130d3e308a613d0c319561bbc33780ff057a45d485a815500a205fc6788c27011a08f464a80c71839309e61390c399562f0433782bd22ea186c30c818102de430c65f8cff1a0e308c20a8cf70ab21194597457d8c3618640bf857d19e1429e6558bc101fe0af48ba90b502aa199c3b586870252031c8808c22998332fc11e8cfe992b0af48ba80ff02aa029c04c80510c3618640bf8cf1047a318c60e8ccd082a11948b38cc70cfe0e5c3a782f506021bb41a283551981309e33487590cfa19943b4868f19560af407f815500a205fc84a8c67184e04540c390a722c1309e65586ef057a029c052809f0132186c30c8c3708ca30b41cb8c950602309a655cbc10dde19bc07f82bd22ea42d40aa805101e605e46558cbf19fe08f404686670ed61bd468390cb19ed341e07f82bd22ea42d4377815500a22f043378cff197e08f404680a7014a027c04c861b0c322fc61cb8c95060233ca2bec23d183a333420a8b2f0afa2cca5e0c6ef0cde03fc15e9175216a0554052809f00a20aec80f808d0cce1dac34386ad1a5e341c0b68171024e448400580c3018e08145f891030286306410d8bc0a28742d430d8a85025a031c8a451338806114a890ccd1183a432466651038b8616fc2db81a9228607ac14f851b05e2150c1594d2f8dde19bc15e80ff014e029404f80990c3618648908397192a0c046264d07a20603fc15e9175216a1bbc0aa80510cde407c046866b0e9e1b44333876b0d5a1a1c04980a5013e44cc093800d0016031c102821922be0d341b0835f06b634d46978c311a0e452c0bd8543098246440618c0ca323100c22d510381fe0af48ba90b50dde0554028866f203e023433287690df6332c631835b2206468c6665177822203f28b3c051022a03f28afc0ff057a45d485a86ef02aa0144337901f011a19ac3a786d10cd21d643758093014a027c1a3915b89f6452e0f7826304f60b64161513380a20234335874f0da219a43ac86eb0cce1dac356835505ee0d1c27d81eb03de067413d8205233e0b0a892c2d904c5448e30d8a8514f2119420a8c2ca2430af48ba80ff223f1224883d0c718b50e2e2ac838aa20703fc15e9175188a05540bd869f1839407e11d91b8992b19a43ac86eb05ea00b40288355233a0d1a620c27b03d11bbe33780ff02aa0edc1da8c5b1a7a05c40bd8c810d3e30f2337c0ff02aa19bc1da83a91a62314c0b8817b220631d2337c0a70c3202942c884fb057a426407f9175216a055404c8051203e19bc69a835b20ee0f1a337d01f014e1864052859109f603fc15e9175216a055404c80510c360d8483b8c950cde1bbc1a48347082a0bd417d8397185a05b463846efa16a055437587590cd2023411d83c7199519be0288099014e055415e917501fe42d405286190b2213ec80f836120ee1bbc0b88ccd0cde34c2377cc9500a202640538155057a45d407f90b5014a18642c884fb203e0d8483b8c6318ea19be11d83cb011a129c33786ef188132560288099014e055415e917501fe42d405286190b2213ec80f836120ee186c64a91070796129c62086eb0eb219a4046823b09363332620c0510c360d1c17d849b1881441e64a80ff02aa34c4629817b22071a7c6184c958302014404c80a702aa0af48ba80ff216a029430c859109f6407c1b090770576027c242817f234607e464a8ce30522450a83bc61b0c321bf438087590daa1bac3378347011a0bd417d823b072e331a802d0b5188a314c11d84af2009407e15e80ff203e312c84a8c48a03f029c30c80a50b2213ec15e90990aea055483b8cfd1a6a05bc0bc817d06b6469461d901f1a7541de0538619014a164427d805106c241dc861910318d233e40b68c23082a0d24373d0590dcd440e15e909502de319a861d11319f605bc63d507786c2029c30c80a50b2213ec028861b220612140be8cab19f241dc1a390c30dcd44168a583caa0ef001c0079076a2070af48818cfb212a33aa881c361014e1864052859109f60554028910502f2440c80fc0c7203d441605380990c36186467c84af07961bf43ac86eb068e0bd417d9124a207060415e80ff02fe440684a8c20a1f343e437e501f80a2045420a80fd203e0d22875c559070d437e11d800d001e04b41c1820a8d3f045434f50cf805a07a2864c4150c5629e2620c0a70132014430d86191a4e0e5c68d82f506023102855c00f070d423e20a8100a0f71d64864500b822a45827fed0df1a460ebc6954cab99f605ec6114c998cca02325fec4af06e20f2a15ecbfd057931662c98c5897fb029c30c80a50b2216fc2db857b8b2614821c4c59319f9) (ReplayFast.packedGroup 6 0x18ac1648a9d192a078465944638cd61d3c36886690eb21bac2db85bf0a4a28ac0288cb91a463444231835509220d121e0c81107822d5e05a80b719f2427c63a43c1858a28ac034816300fa204431e823d00a2023433487590d3a19943b486fb16ae327c0348163047a014404683c11791327e07f846117fb33d416982e519b52d5e5ab8d16878319943b4868f01fe0f040c5ccf50316427c2578c6e979303fc5b8cb7119510f0633687250ea208f41e04b57847a03fc0288cb319f2068c28382d704f6078a0c5ccf505a6427c16c818b18dd204616285b70b7e149403e816300d208ec5e4862b153a204405b8b56902318ac5158051011a199433587690e9e1bec36882c90c5616dc2df8525153a28ac5fe8507102232ca5fec1e1195d20461ad881107952f265e480b71a6d2f2665c823b0b6e16fc2928a2b00a20234332866b0ed21d3c37d86d11a4628ac23184611a6d18d664f839688c30d6c2304463953a0784164446189160f1203ec0ff00fa11848ba8cbf04a60b5c169827b05320b6484f8c1d22da318a230c635048a18d4162807d0c7a09f407f846108c615e41208b7185a60b9465344638c3201d410b81ab04260864515816300d2014404686650ed21964231463d99e233fa31ac07d058a28ac0b1806900a233446518cbf04822dc4230863d0c692dc603e8249197d18d633e80ff05ae09ec8578c1d221e32f203ec07d048a18d2408c48714f118d613e80750c36186403e80a9072e0bd411b8cc50c6a332a03ec2c508c201f48ba8cc522ea332c1ad8a2b00d2058c028901f1a05118605780b7199646145f0407d858a0aec2bc861904fa01d4515816300d2014404686650ed2196403e84610426085c10c81ab08c7461462a8bcd03e62f22230c62b058a28ac0348163057615e4028808d0cda1c943a88cc519460f06283858480fb01d403480ff0c3233441098217043206ac65090a3006a01f45f542bd80be22da141c08d0cda1c943a8858484fb0b142328a2b02c601a40288d25016e09f411b808d0cd61d3c3688245198e0a0c1248cf68507091c23282831a5509f62328d25016e0b14695846108c628ac0b1806901fe01441e082bd198e08f404686670cd219ac3b587590e9e1ab433e86d104fa016c4088cf705ae09ec14c909f17fa402c63848119a5618ac40880ab017a34942608c71095e2a3a13ec0ff04fa155e67b8d0d05a509f665881a3047a2dc40b180690c2218ac102820b059215c42ab827c857b186415e43c1858a0f02686c2e519bd0a0e0b1823d05050b1630d8619058a416403a83bd072e346c17a83011a1a0d54698824b075202dc30c859109f60f1c8039100a0b3092c1628d3120b2438466690c902c2055c67d909f18f5432630c859109f60b1469380ff220633ec16b90c91a3643ae1d3805105f643aa881c6190b2213ec1d380b700d2014411d808d0cce19a43b587590d0e1ab437590df1a36440602890eb86b60d1a870c61901fe01cc1098217003e433e12f80aaa0b30b146938d3120b233ec07f82d3058a432e1728ceaa19309ec69383a7016e01a402886eb0dda1d643a786690cfe023411c8cb5213e0a6463d900b17f941661628d1b06b602741d380b700d201440b08723199a34be11d8d03811a416433247238c3212b439142c584960b1264ac16300d2014405b83ab0c6a0234681866506ce4162162c0ff0c36186464a82c500ea34ba861c48b14a10b1664a82c508ca03fc67b8d2505a6427c85e84c118e212bc3fb50bda0620b9483c4c95858a11941de8d1319ee32545fe9123082a122c537909f09810b1607f861b0c320b1403a83bd1a5f0e5c01090bc9983417c05542c5858a08ec697846502c601a40288bfd1a4a031c05b83ab0c810b16232861b0c3233041628075077a00841cb4d2f80b203fc30d8619058a08ec6978075077a0e5c85ec0ab0602417a853c3ab016e4266028835b0796121c1a44d2f80d2119469280b702c601441d5808d0cce1dac343805901fe049c05f81069a0f01440ce800f03460d1c8ce8cb0858b11946608c8f058a3312660c619198e0af603984ad057932ae8708078993f00840554723842e1c8c65a4c9599ee095c8878cde991f01cc30c8251042e00b430d83bd072d0b1623280ff0c3618641628075077a0e5c01682f506020e8c64786351996094410b463580d202dc1ad8634991f08dc05d80aa858b18646638073095a094415ec217196206ac0f98c8e81ff03fc16280b718a60af416280b71a2d1b3e69e8415187915f630d8cbf183a333466884150c562cca15ec2bd0afa05c40b6816f058a02dc6188cf91a6e432469842bd8afa05c40b682c5016e1b3c15e861b1a622f0620a8a6c857b15f40b682c50d9e0af484c8171016e02bc6988be11a6a119420a83611a4a293434fc39906f515f68d482c581fe15f4627857d01fe0af48ba90b502aa01445e082c502da05bc0b88bc30d3e0234333876b0d0e30ac063812c984f425465e4bf7a2ea32f25e0c57d01fe0af48ba90b502aa029c052809f01320144162816f02e233d45e1869f011a19ac3a786d117822fda5fecc3708ca30b25fbc61b0c32348c68d84650c56344c164839704f6433a5e0c0ff057a45d485a857d058a05bc5e1815500a205c434f808d0cca1da437d90991a3e345c1b883c6858b0b140bd857d01fe)) (q (ReplayFast.packedGroup 6 0x11825e6cca3057a2f325fec62b16a92f56260807d0c3634f45abcc81095e29ea1c4c34506920bd417d855721d234aa056c35b075201f403480510c3616fc2db80ad19f632a40b183890c7a15e42928507011a2d5433286690ed21d6437d86eb079612341a44389875201f403483bd19ee0bec39190eb09fe0e22391c6e902531dac37a8384815b0ea4034805102c22d5c2bc808d0cce1dac34380ad0e46028c03e80ff02511c8e034816100a20234333876b0d0e02a404e807d024a450c391916f082a30640f98c1a815b19a43ac86eb0cce1dac343816106b60ea403e806900a202b41a24bc780a2199c334876b0eb21a1c37582c506892d5e1de8161075201a40288b57011a08ec11f8ca316e30af41cf4b5781460d6c1d4807d01fe014433386690ed61d6434386eb058a0d14880859302521dee3bd84ff196a105460d477b9a76105461d4129820e058403480bf02510b160b0807d00d202b6006812c80fb02b45ab807d0c3603fc16284a48cbf0bd417d85571a49196e092815721da31a414c82d68bf3427c67c45578c361864282c075072d0b1607f80a9015a2ff407f80a9015a0b1467c84fd85a60b9467142c5815a01f41dd8557058a33dc84a8cde858b155c056807d077e18f4162823d06b60e9405480a3090a01a4028861905f615645508a570cb62a6427e85050b2a152c2a78a9303d62a7c2e7819d20b6082c871877b0d5e1da43be87590df61d6c37583cb0bf210a41a2465b8c320d6c52b85bf0b6e42c22abc0ad00fa0b141dd80a901fe155c03e83bf0b6e16fc29280ad0c7a02a407f86190ab22a642838b70858b02b41629175184e32fa162c0ad00fa0efc31e83bb074a02a404e806901fe014432d8d0d058a0af465f8ca3213e090432f910921b90b160568bd5058a427c0ab8bc69a1b01dc1cf465b8c32331c67b821304ba0b4a162c0ad00fa0efc31e83a517a22f34120865a815b0b1405b80ad1a2d342e14086ff8ab22802056c07d058a02d405780b717c201bc68880ad01fe186c2df85b71a1a128468f857b0dfe34dc2928c7519660e6425d85071a160de452a4d1f80b6091c0554d0d80fa0eec68646ff8af6349469b85590dfd34465f082bd1995343616280b7015e01f463f8d2517c20af4665855900be4542337c6870d5a1bd433746ff8b7e16dc30c86ff1965342e1af83551a150b1630d807d01fe42841624cc180ea186c30c8c95872e0c04010824719810b1603e80ff0c360b141d284a48af716fc2db86190af50b16162823b02c201a4028808d0cce1dac34386ad0dea3254686866f1a25343664a807d01fe186c67984a49a0f345c2c983cb06e2347a0c5c16100d2062a67fc59303ee34d2679c3bf1a45325603e80ff0c361294162823b00d20584028808d0cce1dac34386ad0dea32543378cff00b619a43ac86eb015234941ad8d07040a086404b80a900b601a40b08051011a19ac3a786d10cd21d6437586670ed61a1c679915b220133ce0348cf299ff3254162823b00d20584028808d0cd21d6437586670ed61bd435686870cde43a4692910119e70034093466f82c201a4337457b849615ec2c84c95858a08ec034816100a2023433287690df601f425680ff0c36129463fc3bf1a6d12b630d8c94858b01f4162861b01fe4282162c07d058a3ff4256824302c201f40348051011a19943b486fb18fe45d46628c9fa2ea186c64f4ca181fe434264fcccb192b0d6c8824c7f895a090c0b08c950cb701cc30c824522de0af4109821900d2014404686650ed2196463f803503e6196a63fc6650ed219640348c7e992b090c034816100a2023433487590dd6331c6518cc50cbf141c8758cca895b01f41628cd100e612b465c81f30cbd2f961d38d16858b186c07f83bf0949062e0638281020101f6162807d03162f2413e8cfa97932f240348161192a34f468d83b7047a014404686650ed21bec1e38d30831701f40c58be51999325668d835b1a612f9603a82450e45062e03e818b179302dc6984811996a34f42df85b70c32346c37fc5250cf3141c54c42bd848a46120c5c07d1a4e062c67d807d04fb03fc12490cb05a5062e162807d1a7a0ecc034805102c2090c04686670ed61a1c35686f5031645d43378ccc83170b1403e8d3d076601a40b0805104860234333876b0d5a32d40c58ccd0ab2068c105418b80fa0b1469e83b300d205840288243011a01cc33287690cb201f40348619048a461410986ff17c901f6162807d04fa0af45ab82c5145601f413e82bd0c7a01a40b1823d031633e4336d09519c5062e1238051011a19943b4868f01fe062c2aac05108c3023433287690df60d6c1e342bd82c601a41238461016e34dc31582bc88c308ec5158051011a19b439287510cd61d3c368805b08c218ac164827b0aaa1612230ca2b00a20234335874f0da219943b486fb00b6348c69b8461059209ec231855589f607ba231c0510783023433487590dd619943b486fb214d09f613e82c50782118c2aa80b7049233e22aac2c504fa0f0423180750c361864054839706020bd411b8a2b02c601a4028808d0cd21d643758249058a18f40288cf519521554679446380ea186c30c80a9072e0c0417a82370b6e16fc2928a2b02c601a40288463011a02dc68b8d370c5619e454e4463846e16dc2df852502c619ac3a786d108c6) (q (ReplayFast.packedGroup 6 0x4362084c0ad001e45d40348051021209f4377808d19f2199c3b586f5015a09f4007917500fa01a44278847077631fc1c58d2484fb0efc6984109815a003c8ba807d00a2042467c80ad025301f430d8d22821301a41de8d2519f2332c17d823b011a04a433340ad801e091c07f861b021202b40b0865b213e12940b140ad815a003c084827d212a3284675427d815a427c03e848509822cba056c109015a09f407f861b094a346a13ec06900a2003c0568bc3011a19943b486fb04fa0b1467a427d8212003c123805b00fa03fc30d8d07095e09f463740ad8212003c8ba807d00d203fc02880ad0e461bbc04686670ed61bd44248cbf0c7a0e2c6608cf69093003c8ba80ff0c361294423cbc919991c8e1ad800f048e45d42c98ca119f601f430d8619199a440c3918d26815b0424007824722ea016c03e806900a2186c30c80ad0dde0234333876b0dea0b1465f863d071633dc03a8bf0858b0424007824700b601f407f861b04fa121403e861b17b62f52056c109001e091c02d807d01fe02b41628c69017a02ac27ec06f00ea0e7a162c485058902b60078247021218642c884fb0b2645d402d807d01fe186c056827d817a1fcc05540ad890a0d6c03e806900a2186c30c84c104fa13f404680ad0e471fcc527839706320dea13ec61b095e468c42390768213003c084909519b6042400780ff048e0b5c14c82d305b20aec84f865b212a45d403e806900a2186c5e38cf10e4609f41dd8849047a023433286670ed21dac34786f50936129c1c58c71185a04540c6438b85f60e2a424c00f212a2fda391c35b00fa01a402884850e4608f404686690eb21bac85f861b0c3221225e3c109001e42541df8ceb02120efc84f84c100fa2cbe30d8a8514f6123453647238982186c6318c1d095e105459443858c362f6a084c00f01fe04240b0815f0e46308a095c2fb07090426007917502121bbc095484fa2ea333433287690df6327a391c72319a9212659783490aee2cca095c06900a20234333876b0d0e01f4095472380b60a448a3802902190426007917500fa01a402883bf077a058c0848cf5198a344c11d808d0cce1dac34386ad0dea30620b1c16102c633ea084c06900a21c8c0468109109208ec66a4849801e45d40848cbc858b060425784c105891c8e084835b077e19943b486fb079633ac1ad8cd500fa186c5e3848d150904261de83bf012e003c123917500b601a40288109011a16342c981eb03521c8c11d8cfd03f23222391cccf03f2320a27ecc690476318a084c109001e0d6c123805b01fe1994056876909f61bec0f782910796129c27e861185e2066a27ecc6918f6305420a8bc68213003c8ba807d00d201440c084c10212023416284af19f608ec66642c58c3629ea084c00f06b6091c02d80510cca19a43b487590df619f405684fb03de09ec14891a3201630da056c6690eb21bac333876b0d0e43ac88082c519ed003e07f80ad001e0e94084857b19e20edc68b4109874a0ea48688d3a801f003c056824901fe13f2007c00f015a092407f82d3213e01f430d90d1098204246308cb5095e211c85e4109a13e1c8c12480ff05a60b9415d807d0b5e186c2db8611021218f42c990bd0c16213c42481f70b9a3fc2084cc2701fe092416982d9021209f2613c0ff04920b4c172909f18cd042603480510482023433287690df61a3c257818d00c2468a007c0ad01fe092416982e5213e003c0ab8c66801f003c0568cf1049203fc16982e5194e03fc056824905a60b9416c909f00d20144120808d0cca1da4633868f0212061a007c0ff015a092416982e519c602b484f83bf0e46092407f82d305ca003c66d472382c6055c63d400f815a092407f82d305ca329c1df80ad049203fc16982e519d602b41de809d049203fc16982e500d2003c11c8c2719be0bec39190ea984f186427f859304ba084c667472380fa01a4391400f86b603fc12482d704f6014404686650cd21da43ac86fb0dd61a746139101001e078a613c575213e13fc8d191a4815b02b467c807d01fe186c64683a5094a33fc5158d3d076e309a67fc3a50af532360b0806900a202b467f8579191933fe67f8cb29a472f6c69b4c19a1be0e12256c4ff0b2634d2056c0ad095a0e9465044ad895a32a405680ff0c36129403e8069077e0eec67a863d19ee141c17d872321d512b625683a507520eb42bd8d22895b02b407f861b095a1292279c073048a02aa1c4c05106b60e22256c161015a01a402883bf0af2023433287690df613cc2568cae89e701a40b08051011a199c3b586f50d5a1a1c2db83bf0b7e14941dd80a300fa13cc6898c19070913ce034816100a20234333876b0d0e01f407f861b025a29fc05f80c70a0e041c61e40ad815a34ec2798cf49a770eac68d44f389e615ec2bc806902c20144646c08d0cce1dac343816100fa30ee034812a89e702b467a80ad00fa0144279807d184f186c68d8d2317b718ac54244f382c20e94054809d00d218641de8d13195e08fc04686650cce1da43b586590d0e1ab437a8385000e437c66282bd042613cc5ed4c1982c201a486f8cc503e645bc64640ad80fa01a4028861b0b7e16dc1d4835b015a15ec2bc8525183233ec654863d02c6141c0468b550cca19a43b487590df61bac1e5848d07113066056857b0af20ea4034805102c2) (ReplayFast.packedGroup 6 0x2dc1d280a9013a03fc028861b0c320b1483f8135005202fc0678217198a32bc6158c0700d60a0408890ba8707014461e8c110cda32e2162c00f189d042605480a3013a01f4007848901fe186c30c810920fe04d401480cf042e407c16281eb09f60e0c1dd877b06b602dc1d280a9013a014402f8653185a30240358033022241f21c1c07d021241fc16280a30c36027407f8135005202a40f5914704f613ec30c8217203e0d6c05b83a5001e01442aa857d001e15540548619013a186c07f8109026a00a410b901f019e02fc83f80b7074a01441c1806b011a199433487690eb21bec375867d213230dc87d8c0e870702a430c809d0c3603fc08481350052085c80f80b7074a003c2aa907f19a2333460e862b082a211423142c58152186404e861b01fe04d40148217019e02fc83f800f0912170c2db82a507060eec162877b82ca30f461684618ab23072162d01f016e0e94007848900a211841e0806b011a19a43ac867d058a01442838c3d182219b614090fa88c316dc2df8525016e0e94054809d00a2017c6958cb10ca630b460481a300d611821c1d07f0b8616dc15280a90c32027430d80ff026a00a410b901f019e02fc1ad80b7074a003c0288555092a0e0c2bec57d00d6340a32dcc8102722faa24ac00f0aaa16dc2df8525203e014469e8ccd196a30dc607806b0a0e068c230c281022242e451a4383a03e02dc0288383078201ac23043c199a2141c65143838b6e16fc292901f016e014413e806b078109f66688ca3183a18ac1408a3482130d6c05b83a5001e12240288c5b048604248ba90b5218e0eec4274109801e316c244861b0b7e16dc2928c430a0e09f486383bb18ae04245fe427d801e1252084c00f18b6310c28385b70b7e149412180b7074a01442aa8c570c5621941e0407d801e03fc312861b049612b403e8c4b19f201c409a801d019e2f0c007912f1896186c03880ff026a033c6028111222e01441d283bd077e33dc67d8cf505f6211a03ec24b001e03fc312861b00fa2f2403e84fd021209f400780ff00b6347c8188c4f017a097c8a6427d80fa15ea084c3a906b615ec650800f0aaa45d402d84ad01fe014468f9031017a097c8a68c57200a30fa03ec109001e186c1c1807d18a609f483f8bc118610e0e00783bf0aaa0e94051809d095a092c07f80510c36197c627806b047641fc09a808d185602fc0678669180e1d64088867d01f619b41408cae80fb003c1df83bd0212186c03e8c511a4e41fc5e08c2c80fb0e0c8ba800f077e15541d280a3013a12b412580ff00a2186c03e907f026a00a405f80cf03d613ec875805f0dda08ec3a78ccd183a2ffc33f841522ed01f61c19175001e0efc2aa83a5095a311411d807c8707003c1df8555077a0e9404e84ad049603fc30d83831962194c6288d27047e01ac32d4383801e0efc2aa83a5013a092c07f861b0c320e0c83f81350052085c3bd823b109308fc651477b85f601b41ad84ad00a2017c04686690eb2164c375877b06890e0e00783bf0aaa0e942568c43047e017c27f8c58821312b4125800f01fe189430d8109189633e40388135003a033c5e1800f225e312c30d807101fe04d40678c050222445c2448051074a0ef41df8cf719f6212467a4109895a092c00780ff0c4a186c1c181091793314c5e3c071026a00740678bc3978602aa084c4ad0706003c07f86250c3604245e38c4f00e204d468f80cf17852f1e25683830af504262568383021208ec035800f00a20ea41ad8ca1109f155468144ad801e02d405780b718ea2f8409c8c528707003c1df8555077a0e94051809d021208ec03580ff00a2186c04686690eb219f41c1866d095a314c13e907f026a30c405f80cf082a45dc606466d801e03fc028861b189e41fc09a8c2b005202fc0678c07022203ec13d9146895b003c07f80510c3601f46288d2720fe04d461680bf019e10548bb8c0887070424035823b001e0efc2aa83a500a20234333876b0c6e0ef404e83830cda32cc2568d24870701ac007848901fe014430d8c4f195e344c09a81a3070602fc06780110066301a336c00f077e15541de83a5013a03fc30d807d18a2349c658865ba0fe04d461680bf0502423a084c24b001e03fc312861b0cda196c8ba8ccb188a04240388135019e213c68f8bc3817602f40a9484f801e311483f8c1d0c3601c407f8135019e2ffc0888033091201441de83bf0ca6333432f88498706211e1ad841500c60d14391c6f70c9d17e600780ff0c3618646258cbf00e217e232dc57b0cda092c007809d077a0efc32d865f0ca6155411f84ac8cdb02bc05b8d10895b01b41d2800f00a2023433487590dd601f4629827d095a41fc8698c308cbf003c07f861b0c32313c2fc8cc48cb7003c07f861b0c32310c2fc8ca28ca7003c07f861b0c32314466385f9a19a04d22aac16502d230dc83f8c5680fb01b42aa405f80a201b486e90ea801f003c03e861b00be22aa1c5cc5f0ca50b1687a8cb882530a044fc40ad8c56141c5aa400f81fe003c05681091a2e04241d283af19823492084c3a507520e9c6608d12815b003c12380ff015a04240b085f90cb5042608480ad1a2d0426056800f0cda02b4007824722ea01a408482c519f22124034800f22ea091c056810902520b1602886190b22164c66584fb19f2197c69a823b06c2))))) (q (q (q (ReplayFast.packedGroup 6 0x186c0b08463198e34941cb8d131a5208ec02b83a906b243c2231c16100fa091c30c8109077e164427d859322ea42d414c43c1875e2f921c2c35900ae0bec37383468533003c5c982f517522e8c5dc823b074e015c17d835921b1075e0398ffa82c719ac046407d80fa04ae0078b8282170bd404641098982003c24f8b2f176101f603e80ad801e2e6a03ec5b700fa029c2bd85bf0a4a170c0568cb11a5643a408482a508c630b2084cd2502da05ec63884c11a4e12bc3158b62815b01f4053857b0af216dc2df85251ffa435403481550b8602b4152810b02e20e7c03b82bd025204ac0848385179904ae30c86ff078104a60078bbc821702b403e80a70af604a45b8810a815b01f4053857b02f602b2085c299199902b62db85bf0a4a003c30d8b8f177a2e8c24f80ad176101f65b885bf0b6e186403e810b03ae058467b8ca9197e18f42ac85250cf233d2085c10b189609f42aa410b84fa058a03ec00f173616dc08585bf0a4a170c03e82a5025632c46168d2b21d2118e14089fe8257122408585c30b6e01f4152812a821318641408c2b187a042433c43859966118c630412b801e18645c78b811a162ef2094c5c30b6e0a941c2812908ca04ac69e44898216170c2db807d054a32fc6518c1d05020f062df85b7198a14941e089fe821701f413e810a8253186c1c589f914da0bc445580f91841042e2e185b7054a003c30d8b8f17022e6c24f812880fb080c03e810a870b18641c28559154218ac40843859a7a119426083851a6d075e88381d688c702e48bf866e870b186c1c28b5682571564408410b801e16fc2db8619171e2e945de85590a4a19e45d1407d8af6003c5c183bf001e03fc03e8bb081ff003c5d2407d840603fc85a812b0ed61a6c86a8059001e2e3c5d181a3021609ec03e412b88ca0e9437a8463025633d2231c3a50dea1ab4343846518310e5e69280b918e10e2667c80b918d10bd60078b8901722ea214cccd10b7e16dc6628525078231e2101c00f172503fe07f823b047232a207fc849197d01f60f184ff0b262ee2007c0ff00fa080c17a825305a60b5c16c827b0532003c84f90ed072e0eec329400f871201f417a80ff04a60b5c14c827b05a60b648ba909f0ca6003c1cb83bf19e111863a78676801f080c00784892212156488543978c3601c407f8135017e41fc101839722d6059c63d4397982a057461b427d877e15ea101c07d040612b417a80ff04a60b5c14c827b05a60b648ba80750c36427c1c4813504fa194c05f83bd0cca08f46784203895a01f417a80ff04a60b5c14c9175072e186c230807101fe04d405f807d05ae09ec16982d9001e122484f8af70cca080c12e886c88c301f407f82d3001e12242be8c450406427c23090bd04ba1eda230cc53187e304c1df8c57098223dc627439785ea0e2413ec61b00e203fc09a80bf005201f412982d7053209ec16982d922ea016c028909f0ca62bdc3328097074a01ac84d808d04fa30521c4c07d05ea03fc12982d7051a003c6244383a0fe44e488e82e505410bd603e800f01fe170c2db824905a60b5c172912905410b161d78cf484fb014433487590cfa310407d410988c230f203ec00f091203fc028861b0c3201f40848c4b225e18f40388135222e00ac0678c05022209f4035823d0ab233dc1cb8cf5074a0eec2568cf919f60d6c0b3907c84fb04242fc8245197d042603e80ff0c361864084827d22ea091c329857d00ea325213ec109001e03fc30d861904fa0b1403a8397189e00ac09a42c584fa01f42bc810901fe186c2e185b7058a41fc32982a5094a091483f800f0aaa0bd41c18d1b196230b4315828114090e0e30d807101fe04d406780bf20fe003c244805100da0ecc2ac8ca317fe3074088828101f619fc3a7866b011a02d40578c6302722f4217ac00f0aaa186c03880ff026a033c05f907f00a2334469e838300d628ac33f874f0cd61254046427d821203fc30d84a50b6e01f42df85250af2042400780ff00a2186c30c855504fa01d41cb802b05ea0c048388c4d18b6315c8728355076e18ac1a388650dd61d6433484ad011909f62db807d0b7e14942bc8109001e122407f85c31ffa0e2432f907f0ca60a94122827d00d6196c2ac90e91a4e30b431584628cb7186c03880ff026a02fc83f800f0aaa30f43678cb90502040424ac0b5015e196a1c4c07d1ffa003c2aa85790212122407f80510c36170c2db80b70cda01c483f81350ca60a9405f80cf048a09f424a806b011a19a43ac86eb0cfa0e241c18415216d19b605b8ffd001e316c6218c510a0e017a329c6250c362f1a2bec00f223d042603e800f0212194c2aa857d22ea407c68b80a322ea197c83f861b013a03fc09a8029017e194c1d2914704f612b46988c311996105403581008ccb30748b58c628cbf003c629457d8212194c2be8d168ca702a404e800f091203fc30d861918fe0eec6298d25026a15640148217199515f62db807d0b7e1494084800f1a6e314c6598d310a0e41fc3158c3108c710545a0427d8b6e16fc2928ccd078209f2084c3a50146027403e800f01fe014430d80b7021215f42aa846322ea407c162907f026a00a405f80cf198a30ac603806b022202348a3866904f641ea231c00f021215f42aa807d0af2118a2bec0a9013a003c2448cf30776197c2ac8d1288c7) (ReplayFast.packedGroup 6 0x1af436b82da8edf12cc0c4476ba116078a119c2330c510f3687c83cc8ed3181c22b47618dca4272344c3f101d5118607e86890259004623080108eb309ec1664755801e18a23a9c2b702991d4680c84ea8e9f00a40ea474d864e40ac812474b89e20ce23a2c3050606172a3a0c6c70d751cf60a286288e6f19e437184b48e6b0334083472f8ca2439c03d472d829218a2392c34d08b10a8e0a3862885370a6c2de82a2801301b4004472180ce32aa326c6130c99017e1d7805e8e3f0eac8d1418b847e062a38bc05721fd1c5603391648e27184c7f8435d8a4e0d7203ec15900f91c2e0ac91668e03019c62a449f801e127a37fc04903991bd630990728de7184c827436d86de0db2378c61b2029018e02880628abf18542af455d8c2a15722adc6150ab511ae30b846a88cf185c23344e98b9e13a2275c5cf09d5049e0348126825b01a4096434780ae0d1a03cc06700f10e1e0368386868b015c1a2434b80ae0d2a1a4c0570691078e02a81e281fb014c07e40fb80a603ea03dc06700f509de2e9827684eb174c13a42798ba609e21fcc5d107f10ff62e883fc87f717441fd43f78ba20fda139c5d304e5082e035820a8bf717342fd462d8c2618b2236c61708d911a630b84688ddf185c7f945ff8b9a17fa1fac5d107e918be309862e89db173c27644e58b9e1392273c5cf09cd1bae3b087128d971d8436546e78ec21cd233bc7710ced1ace3b886b28c771d6431d46758eb219d2372c769193118ce3b486328dbf1da43a646dd8dbe1b72362c6df0d891ae636f86b88d531b7c35446838dbe1a0a371c72f0e591b56397871e8da71cbc38a46d18e5e1c2a367c72f0de51ade3a9874a8d631d4c3a046ad8ea61bc2350c7530e6d16ae3be85aa8d3b1df43a2469b8efa1cf234bc6d50e011a5636a86e48d0f1c943a846858e9e1c5a33fc74f0d2918de3b586368cfb1dac37146238ef2188a33cc7770c4519de3b786228cdf1dd4311463f8ee6188a2d5c7550b55120e3908482802318fc008463b8c76004231bc637002118ce31980108cdb016c8a3466b8c2e4572318c6130c6119a62f89064842301cc10844f58bae13d20f4c05b03d1159e30c856683e3016c0f841ed80b607b20f5c05b03d507be02d81ee842f01cc10b420f80e6083a109c0730425199e0398ff8842b01cc10a46098baa1822203c5d9080d11de30d84768ad718642b544798c3611e223dc61b08f511d630d8474821b0164086410780b2041a27cc5d709f113de2eb84f68817176420544058bb21012204c5d9081115a630c85688adb18642b645658c321592305c5d50c1518362ea860c82130e0408442bd80e60af22aac1610aa919962f8903c8cbf016c7f1465b801e2ec2329c00f1759190e0078ba88c7b003c5d145f9801e2e7a2e1c00f171d16be0078b8c8afb003c5c44579801e2e02256c00f16fd12560078b76891f003c5dc448989b600ba231c7530d6d0f060b690f6820b01640b68104870b058402a828122c10e0e37d83c8858f124424787d505910a660b884a4851f12ec103c1710945067639286d2821300ec2e185b7070600ec084913d0411042e246896a821308245b8827b021200ec12482e505a605f4049909f051e43b40ce806d001e2e3c5d88b93076208e40d182630432081c08586ac82132dc408441358ed21a12084c03b04920b94169909f051e43b404c800f171e2e4c11c855902122ef2046c0110c861a8203ec0c1021e03ea01dc03b048e45d402d807d20fe01c4007861b0b8616dc046816b027202f405681350ca604dc01483a5228e07ac14f82f12012098c28982190dde2e8c5d28b8117522ddc5bf805700da0594059803919550236056807d011a0494401803b22ea01f40078ba517260a642ac8bbc811b00ec03e800f174a0a645de800f22ea2e4c2ac83b3047641fc5c080531712056c03682f5011a199c3b586ad0dea0b1c8a682192156081a163c66b0e9e1b44333876b0c6e08ec007907f1702014c5c4815b00da09ec038861b05b20b1c3158bb102ee04d489b8ba3017e033c5c682fb16fe068401f80108533003c5c4815b00da091c8ba805b00e2186c30c8593053213ec2c881eb014e00a409a42bd8c321a5a01dc07d007604e41cf4209801e2e5a01dc03b0159081625983c4807701f483f85c30b6e0a9401d419d80a6015460d403b824a200c83f8071001e2e3c5d28b891702015411f806d02b60a040848bbd076615645c9911b22de0af410c8b8d16ee02c401d8caa821301b402a800f0c32092c5d482f5074e023433487590d3a04240f1819d0346085c5c94109801e164c5dc84ff174501f609580ad021201f48ba82050dde0e148ba90b5001e2e945d182fb001e2ef42ac83b3017a091c1c482630432082435887250df20e1a102c00f174a01f4084820507090e5e0b680aa840b0f040078ba3073e0bec0078ba31752164c5dc835900ae08ec05e824722ea42d42d7861b0b7e18641c4826322b208645c684f50342081435787590dd60d1c27d8591077e127c2968a7c8713003c1788b96870b01f48ba8202858b024c04b84a4821302b407f810900fa45d485a816122ea1bbc0078619177a2e4c1d98559100219bc085c76b0cce042a084c10900fa091c30c83bf0b22164c27d839719ee0b1467c838919ea0e1467e439780fa04242c99175216a)) (q (ReplayFast.packedGroup 6 0x35826eec01d002603c263cc1111d4d1ee63cc8c791d8e43543dc865b20891ee630390070f72379c6ff8d951d06100c6ee8353056e431a3dcc05b00b21ee47208e9ea1ab196c3cc85d500b218a480390d39b8e3aac08a8f02a00f027c04882b703353b1e63c84528f7304543dc4e8380b235e47418d949c8301647634c798f32028c04f8091089a128c63c90071c8218448694e41813e028c251801d002603c402c8e411af23a0e0878d649c830164741811b1c81374e02c8d790502374a763c1f71d8d434e02c8d951d063a3a803c799013e028c2518c7921a6402486a9006a1b3027c0488fff0335401e04f80a3094601643ef9007107d40be240902e9d073984088801d002603c40fb8e829cc3016c02c801d002636bc74f811101e2398286ac05b1fb23f1427f8f6498f3181c7c8472798f21c9a869c5f30c15433e15f86f3219b0b6c865c6dd0f0d31ee15c8c7aa1931af413a50c790461e7c0c28812a17f045408d8e3ca17b42ac19c4f1781f2207a77cc1e10f551f2e85587a88f73016c77c8d9503ee3c5a3d8c7cb0f6207040e287b89c8b016c7278e4503ee354281ac41b206a0fd285cc013003e19841544f1b9e3607dc6cf50b783f236aa85ac1f31e7d42c63d5879f067e1e8a857c1f31bed42ae02d90a7899a1482851cdbf213b07cc792509b8026007c0e950998a92074a817c3d118e240d48174c7181ca31c2003c6550dda0d6c1a2800700c542562e285c903751be60b981068d0f029c04b819a8b07025c04a8590870f0e1c2c186870df1395e18485ca88c3057c063810f08c11f2e0e181c10f9538d67298e57082238d2847c75d0e661392845c44d20d131361888c4d07f216942d484eb1a7609d2626c7090e1a1a843628c4ca0ff169c13b507d862241ee26484e48b37166c2ce8d16a0ef17747ee4c69890231a2839c395074115062668540865f11f42458466863b0c74197802ea0cb15cc0e18222a0b70afc16e50599b4e3d1c1aa8f48a09f07847a950438e0640f6387841a9ff301d40398ff88a8315048125015838613b2806c0e107ed402e11c86e4a01317c4305500781f23aaa802c54f0c15325664a84b69ffb153c2294d299a52418c15b8ffb80de008c00a807101e205427fcc5b90ad53fce13a86c50ece17f27f8c06f002a01cc01281d304693f8e22484049a7b139c69dc6a10d8134de13382749a4f0adc03780711a4d34d617686289a63175c3144d2b8992139a694c09b013201d416b803a9a4f06640a74d25886e348e1e983f69a0f01d40388d069a3f17bc8214d1b87a210941fb4d1787ee344e13a8d118d8a1c32685c06f00e2053a683c3db08f533fe00a8025039933f611a8cfb802a00940e946498c921e0267ac6c519e933e6018806322c61c025f8cbf10c7d33de61b83f48b3f1ccc33b859f09cd33d63b385fa99e709340d881ea99bf091c66f4cf18b32169420c41b7836e06e42e54cdf835207aa668c055033e18ca667c0bd05e2098a665c06d07621b92662c5e50c5d330605e816f015532fe05e8cbd82e202aa65cc245044a06ac1074cb5818e057c029917d21b6040431b90fd0682078a659d1150eb532c67fa85fa995f13242754cab8b9a44fc7f447238e460d12654c2a90c19328e02480f09943057c0638126993f09241314c99a1f20f1a64ac6e30cf11a26020868881b7036c8374c8d89e2074a644c04d005d320e26b85f50b9532060b980d5021931fe81986d898f702240a94c799fda18b263ac4c709cd31c61e8841f07ed31be20683f68d371a6c3984c6987a2107c31883f718cf1c1c3c04c63864a102a630c3db20d1317e1ed840498b3112c6134c57880a17043144c558c3618a2629c6e70e91313613b8c4b8b4e13aa624c5d52005310630485b909e930fe2a48bb8987b099c3628272986f1b4433c4c31830212fa616c48b185711f425b4c2787b6101a5d4c56f1751308e1ed8408984318643144c1d8a96409260dc32b0815306605e84bd02e2403a60ac267057e0a1a609c39508f5304619884f6981f133c2b24c0983320bca603c39508e93016195902497ff17742fe875b1fda2ff63168bf78aea1652235c48b08d52fc638383f697d717742fe4be5849e0b4a5f0c0ef08112f6e26984d1005d2f5618683a2979b0f6c23a4bc984b2433a5cdc47f17352f1e5e084c09787455416e4bc1832e06440554bbd830213022cbc6230b2e17f25dcc4cf09e92ec689f8fdc975b113481c4ba980da01ac5cf4ba5a27e17f25d1c66b0e3a1d7c2fe4b9f899215725cdc3d308d92e5e00b81cc8013055c063846500112e4e8798504971f01240e94b8da16619625c4c4d50ac90d1e01b8355068e1c8e39180629707059414080fa970305e4083448989ba1222105c03104151906035823b0c812dfe177862896ef0ae413142e9849202f4174826296e30f4c2334b5785d618a2597c03106ce212257bc36f00c6195c34b83ca9457133c81248f788fa18fa432c24b04c5213e1d68d02872f01641cb48498e5e018a355c4c709d5082e32c807a801708ec09a86ab1092002c105484982c2049a423c2310c510b8e171862884af05f412b481185ee0d12401c5890155200615c82348fab0624348c07b21ce1a423bec7450671095e12b900c8ef7133c2b547798cea19723bbc67301d51dd632e807a8ee706040a5477184e6) (q (ReplayFast.packedGroup 6 0xd3402e837306c2116484dc0a3013e128c7e545238f42426c29183611cf9437635e82788a47426c02d8e5d03ee39da28fc5230b72147a84dc7a11ce21e841aa8e6d21ba0cc4870909b1ca9438602d81f31cbd43761a683551cda016c72f874b03e63952863cf831eff0d547bf474b8042004c3a550b989e2426a84cc4711e2f0e640a547a1a1323c5c1b3837106de3a741a6805d0146027c02c845921e63ae4739849d0222309c3d687a30f4217fc240864b2045426678b836f1d3a0d34749805d2132401c22c8d190c51428e2d4859d083142660708f1706e20dbc74e834d00ba116487887ad0f4617842ff875d0eb61af4387879304ea16a420c5079822a3c2281ac0591d12044472450158bba18b27fec3950ac93c5e02e8f171e7310fc21388409e2f3a743de8de49def02241d14ec187b61272750c34d00ba114274ec3570f7a43d2749c0a3013e186c250865a9d1f1d74730c6bd04e51f160e3857309d91ef61a6805d08b11ee604f809103360d023bcc07b0ef203aa13ec06700da351c1cc8dc080bb027c04887b91d1e017413e86071cc20d343de819b0f8a0d6c1a78dbd08060d042a190b08f8b181c02d8f490a92426c85147bd869a008400987bd0f8a36fa3dec34d0042004c1ad834f0f793a0e07a8dbe9cc71ccc3884e6184fa153c3cf8e8f04fa181c02e809f01220074009819b068203c422687e49cb3359c1ac8d5c9b2b120425b4d6d80b235ec1ac8d728fb3365c1ac8d8e8f2f0184299833f1bd115ee0f98f3884fb01742ea80a30142024402d859504c615ec801405d9d1e107402e87d90c0e0a9c3d387930f2e099c13e879f089a0dec3d187a1061a0f4424083f50e1a1b143c983270f520714139427d8fb23a3c30387b90baa016c749859505d609f431447d980ba3a3c009801f0fb211343cf8d6d0a86152485887a90f26074c0e28f248fb301743ec860b0be2437c3d58f8700b63a747a84d598ae64052429c3d120ad1f66863805d0f72153c01080130f3e1f161ad83670a920ce47be47bda1d636f23c5c78b06b60d9c735478b9aba0d3c6ad434180b23a0a02ec0591d1e0174303805b06820a6c83c863886830d0400786398baa3ffa1a0ce8f00ba181c02d8da71d1e0d04226805d0f161f5c31c881e8f173a3c02e86070f1618e42a187df067e36fa31cc0f90c711e2e2a190e08c733a3c30380591add0d0602e8ffd1d1d03d61ad83671ef901762ea805d00b6170c7ff405d9d323a3c3e2844d0f720dec18688530c0a03d402e81f5003a004c078801f068218e46ae8d5305ca13fc0e98d5921560a043ef46398682043c051809f05e2128c6ca4341803a004c0788059003e35ac17582f12269017602c805d1af503d600e801301e201640fb805d1c860bc408d8e9080bb007400980f101ea017473b81111bd103d602d8e63022236c202ec01d002603c400f805d2156074c750811103e6396202ec3a9003a004c078804f21c21ef407c80f701ea1e2c3ec87df01ca077c0ed83411ace02dc02e863890a73a3c20e860b0bb617c486f8f871cc2214c74ec4ff1f35214e3ef883110a620fc24083d101f240d274cc5f3054e182a3e2ce8f0f721f146b680591d320d6c1ac8d7b069e377c302802100263a74855833908063a866b3810f05e2365a74ece9906b2016c1ad8db11d3a078419f87da9d3b01646bd805b1b621f7c14082e51ba93a6602d80611b5237a40fa90b91b393a4e4138fd106e2379a6b6c7b921be3e1c413c35b06b237fa412c35b1f0d1f163eb80591e2e016c3e28e9b1d4235b40fc90b91d251f163e280590026007c0f088270be242ac41281d3038a3a640fb8d6a9d1f016487490f921324144747837d0f3e1f5c86f881f01f23b12747d0f91d1e1e7c2a48e9c9d1f426482890e90a9a151c74e8e8f1d813a7684c90fb21d2004c00f90dd03a63bdc1788e9c9def07cc1788ef6a1ab03941fe5099a13243a415490d4a13343ec87c90e90be6182484c854f0f3d426604f80910336004c00f8e9d03e6426477b50fba1d2437c6fc50f9a1d21ee487ad0df21e737e41ad8fcaa1e301641ad8eb9022a3c3a876c3d107e91dc61338770a1d7152419c434785ee0d1a874c82321cb153c1be50e380b60d5c1b78da88f7b1ef40f087cc9e3b34ec13947b9a1be1ee277cc2bb05493bde02c8e971b4204547754e9d80b601646d68e9d022a3bda760c79300b6004c00f81d30f52071478e48239d82208c41c8441103d208e215842f10453b063d3879f084e1e8a6e9c2b718a91ee63dc8fd300b2374c7604e8f9df21e5a6e9cdd308223f126bcc0591bf235e42088de69ba71ee4871883921ca3a3c6fc8dd3102a1e8c04f8091030a066c6ca4dd380b235e415387a30fb6045c6e982e71b293a3e3dc90e321ca3a3c15387db03c2199441f4e8f9072205487487a3013e024402c818503363a3a874c7b9102a20e404f809103361e8c0c281191e29439602c805b1ed236bc74f81190f45438e86f8dc70f72437c02c805b1f2a3e1c7558f5106be104440f90390be217cc870c83f03c21f6a86fc0a3013e128a86ec0a3013e016486390d50232128c75550d58146027c2518f94a18f028c04f84a31b8d1ee6051809f09461ee2741ce471d06355c02c8ec7821e35ba741c0591b16391e7238115023638e2723ce4702223a1a720cd75021e) (ReplayFast.packedGroup 6 0x332e24280a3013e0164010801d0c3615e42ab9071082a127c41a4b7b803a004c2ec80f116f51eae02d8ccb0f560d9c6a88f5a9aab40042044d518f560dac1b38ccb001e09fc1758f831ce21d547e38b7d0c0e007c15990210dfd1eae665800f04fe0bac0648f7d1cd634043d58bbd0e7a3c225dec48517791eae7d783711f6a1c9630387248a5f149c29785350f561ea46a7c4cd204934fe3b185fe9997018406482eb04fe0d541b08ccb1a1310543d14ccb801e01647528eb50c0e0164612909a8e430d3429e8061216109fe175801d002641d413f46fb8e0a0fe2284c6dd05b50a162ff884084ff09fc25680c90a120ed4684834d0f1a01646b083611cfa38f40b382851c0a0f26050809116ae211c1314285895a0d343c68031015e2d5c02d8e5f0142024402782630b26086473f82410e4109fe0648509076a3424175834d06b60d646b383c9066209fc253901084ff0a1413f80591a9e059c25680a10122013c42e80b91aa20bc41318683857234c21e4c50906b634241ac82eb019201646a78415076a35546b3827f0c0e01646a78167009e1a0c6a880b907921bec66586e51abe019c1cc8d3e8d0710740c087a31082048c34187670bfd35560108013069a0ce4284835b095a032404f8091094e12bc6a89063033514261a6878d019218f42848e711aaa129c25790d91c9135566ae83711cee359402c8e3b02ce0eac05b804f1aaa21726b2c05b1cba09042c98e789aab019c0368e03073239ba284c50905d5192e32585fe9aa71b1413c4d0985d634242848e669a133424175835b0a12355a684c2eb0a123992170c5e10bf90b3617082cc99e3194c5d58628973b18f43144855814602840108557212200ea175c85505d62de65bc8b9d06be0d6c7c74b9d9f0a0dbc7c142fd834e0d7417e83571bed21561a6834b0f1a21543aa835b06aa0d7c7db47559a2a19fe1b38d008697214431441a786be069a17ec35d1bf5069e1ad83611fa9032633f82fd0192069c1a58755028a130a5c7c573038e09e469d84ec8eab0d341aa835f0eaa1ef63c68d0885fb03240d3834b0cfe007c08082fd0f7a0da41b78faf171e2df60f98f348f7b003c68c8b7c8cff0d2c0d380c90cfe1ef45ce8ba116f92e7633f87bd173a2eac5be4b9d8cfe1ef41ab8b9c975f32cc5fd4b9d974e2df639e84c296f336fc6e283571b8521565d58ba106a22e723dec0a3013e43423c6c021002617642eb83388cff196c5d7873d097d0d2e064834b0cfe1e343de834f10a92176372838290ab21542848dbc90ab0074009907510aa17e43c98dde90ab007400985d901e12146051805b0042155c084c10901fd1ef6064834b0cfe1e343218ba71b8637dc3c9c60721351e361ac83530a12376233fc34b0192378c33f83650a12375a389c47f1a4519fe1a58dbf1bd2181c6df8ba10c7a426a1a5c41d034e032402d805906960d9c1b583551bba112c7e28f5b1d6e12ec78681150f5a1e8c2f08fdd0eba1d6c35e870f214607cc13b8792869703240d3834b0f31148e784835b1e1514262018ddc86970074009907500b20d2c1ad8fb31d6212ec83c434b9f723acc25d81151e15069e3de81a701920d2c1ad836106be148c28490de8697028c04f834b094637e2291c35505ff0d6c7db41a78a46017442a81a705fe20bc21c8ea10c8b37947d883671f850bfe3de81a70146027c1a58fcb1d8210120d3c52300ba2154064801f05fe100c19882fd10a214d41a58fcd034e379217fc05d10aa007c41784390c8a0bfc17e4645869a4642284c05b003e43c21a5c52300ba0d2c42a437385023e821a5c42d10710bfe6f28101034f2e3c0f981a685fb016c7ae90e31eb5069e79b836f1e690406080836f06e23f32080cfc306e63f1a064c1010192357429181a6820303246ae8e7106e20dbc1b3878b069a357402c8e3b1cea39cc25d8e49022a39dc732860700b639743d6845706621e8c3d485e11fba1d743ad87330e1e33c40f984e8819303241ad83611cfa03241aa835b020239b20d3c0610f4d040687090b91ca903266b28523069a032402e882308b2358a064c05b1aaa01646a78d57009e43e46a8815921fe358c6b0878b1cb20ea41ac834f0172181c064833f0826105c0d3827f02020a16033806d1a7e0e646af427f80b6355412085931ad104060ac8163226219fc3228100834f358c6ab860716fa016c6aa8b79033e069c0658d530e621d6c27884e91fba2172080c15903c609ec07c82b105b20632065c1a7034a16aa064cb7d00b6355402c8d4f16f2013c3c6884104fe0a1411f828121b6040486b800d0192032c1a585090a064402142cb790e2509fe283824121b6435c1a5800d05fe0bf4080828504fe44067ee85ab0eb543fe08b90fb88221e8a87cc4bb1ac60d5c6b047138e26210a291c4a70a4543d61a98dd89d2713242b784e68f971eb42fe905d0bfe176c3d585270a6a1f2a291c5231d2543ce26684f490b714bc29a885a85d70bac5bbc0a101222dda367c5ff06ea1b3c3b24e938f42370c5d38e9300ba426e31482b70565148e3de85229e73131c27245239e720d7c1aa909b0a461e8402d801f1f6e43c68748b8f89e22e3a874cf3b03e63d8a79cc05d1e71426e29187a100ba43a487890df1e733ce484d50df86be437c7ed50f1a1d20d3402e919121d73f1c1aa8fbaa1d3)))) (q (q (ReplayFast.packedGroup 6 0x37dc37284ff1b551b9641880e50f991a3e225805d082a0cc441e85391bed0cf60d18187067a1a3c22586e48d1f07740d1833d0c0a0d340c3802100261a3a1e4c1a3069a0f2425384590792129c064810f030e1b96684805c8793032408781a303ba061c1a6802100261e9c1e4860508961a3e85e90b087930324087833d869a068c3d68457034610740c3834d00b61e8c19890b1082a105c3d4851f0a6a15d47ee875b1fda0bee31687ae859b18b47f785fc809f0d3406486e5021e0b3405c8159030e0d641ad878d03ba02840c6804f091e35341cc8df105f62d5c01f91591b490bee0c382fb06b60d6402d8db10192043c0ac80b9059a06346a6848f0f120ea406081dd01422d5c8ac8da519a20e0a0c6c0390fa9013e06486e5021e068c0ee86070f5a0d341668789017205640c3835906b61e3420e80c1009e1e8c19d84171fba1d8c3b386a70dba1d2c3b4803f0792334419e868f047e0b6c0c643c990a2016c1e48d448ed3350c2d783c88e9706f40ff46e58dca061c1ac835b069a1e340d181dd0e9621543b482a31a991da63c6860710aa426a3a5c35b1a820d343c6857d07911b9668681a3030e07741ad834d0f1a028c01085570dca18a480387930fb11b960d180c9030e0774372844b0042028c2ab834d0f1a426a372c039069a1da41a6878d06b600840518077073e155c37280b300ce0d641d480a100b6013c00f87d91b6212ec314882702ce0ae403d820f0cb2402c6dc46e5869a116c30390d90fb10cf605c815907520cf485d818d05020b6a349c1cd09ed0cf6349868f21821b9419e80fc8a470d541ad836100b6148c77a8f13217207cc77442fd8f1a34120d1c34d05fa061c0d1835b06be0d5402d87bd001e077405084c30c52333c11690e88cf701743d642fd830e068c1ad835f06aa3edc02d8f6305fa0324070834d0146027c33d84151fa61274613874b03e63cea33dc0c9034604443d1427d8eee19ea0d1c0c90346061c08990fa834709f40d18d931be60b3426187a6834707740c38df301920bc40d146db8dc61b6a3acc5bb0b920a9213ec0c903ba043c6c98bab0ca634d40c380c9021e364c6f981a399e20ea402d8dad0182028404f804f003e051c09d82b91a96360c1078067007202cc0af8db70472068c3208cb50eb237420eec0c903ba09f43ba8111022637123bac27d030e01646b7835f1d5109f606481dd030e016413e8d6f06b631e213ec0c903ba04446b2877503ba03240888b9501c20d0410481871b860ea45bc87b90976371c0b3827d0c52016c6d380a1009e007c0a382b91a8e083c059807b177a36ca5bccb7903ba0324070819906812de60ee80c901c20d048038111172a2dde10486288eeb07740648111172a03841a0820900720a8c6a341dd8eea01646b781871a1207743ba81871b862de46e384bb1d3907763ba8dc3030e0ea406480591ade013c6c5878902b202e41668b77218201f43b0805b03ba369a5bbc0591ade05643d0c69303111dd60c3836106b6016c8638f4d1f2607cc85c8f2686e7400c131427f82ce105407e418784fe061c1b980f51f050dce13f818700b63d241b981f71f110dce0c3827f00b63d24009801f03e63234792418784fe0dcc0c3475585460e8a1b9c34d06e61e343aa46738ce60d9c1b58fc68ce73ebc1b88fb486e718f405086290572333a0c3c27f0192061c77e837318da18f41e443738066385c057877500b23a24060805b1de6038481a8033069a19d40f980eb03ee3b9c1f38f110e963c241b38f0c830f2ddc31e818719b218a20c3c0c901c20284048818705ca2e0a166c4a70f41061e1a680c904fe0dcc1b3837116ee0b3433980c1030e0b645ce4187823602d4019815922d6061c140869303e63e747d286751e6203ac1f3874a86e709fc064805b00b23e0c7ad8eb701822e7416c82e506e645aa5cec0e1014202445c1cc7b04c52dde15b8b769047028404882628ce701646148b9c859b016c6568b9c84ff03246df86731046363c13f8de3094e01646b9810f05991e8625787a096f700e4058807a90472e8431e90d91046379402c8d730976379c0b38cca904701646b981130f4519ce06480591ae6030402d8da91b7e09fc5bd8de50226108426188231ab637345c1867b0ce601646b980c1028e03ac01c8d489ab70bb4050809f05a52dee13f80c900b235cc5bd810f01ee363c665cde30976379c1d5805b1b522e8431e80a1009e007c3148147057235241078067007202cc03d8db5177b402c32c4b7b9bc609fc253805b1b5201646b980a1009e007c3c48b7b0976379c0b383ab1046051c15c8d49041e02cc6da823910b92dee6f1827f094e36fc0648d8f059b02e4166882397422e72166c0591ae60564060805b1b52028404f804f03121a4c860807d170609ec1668dcc8ef300e4058877884ff09fc06447ab8b8a1022392c3311a9d09fe02c8d73174218f41a688231bca116402e8de304fe43646c7427f821e12bc3d340c98f5609fc6b2827f0f560324392478b9b1a36441a78d8e8e4b0bac6eb8de306ca37a2175cd511bbe0d3c6fb40c985d61c943d5827f01922ef45bd878b0c7a363c39e8d5c8f172dec665878b1ab61cf46c6478b869e332c5bd878b0e7a36426b2cdbf1b7a0d3c6e14d5f80b235c41a78d749aa30d6487a4bbd977a03223c5c78b1ac1) (ReplayFast.packedGroup 6 0x9e20d3c6e30da61b442f383d1091a069a7d9c5490be6114c3044fb1884610e456e4cf78ba233da736ce6d1fd13e766b682769a27344c3b64f65838209e27b1c18105bd3cc622790389e1715142ca4f09838e395e1338272860f0c1c72b4d539aa6188a77ac5490b293bce29e8e9d0a3e0d748a74ec1884610d459a4ebf838e09e2184c02d00360c2275ac0a9012e098a759c4cb0aee156a61ecc3d0c450c2618483010d253ac669d827693db166c4f64ea588462742750c5450a3d3a76266853d09e93a3e0e28c749d131b0c36286d10c4616841fd488f911e0fea6a8c5431aa139fe2e98ba49cf3123464a4e758ade19da739c615099215bc737d01909cd39b61338e8e9cd710b44664e5f8eba1c6c7f04e5d9a8617f272cc0751fce101420383011c9303b40174b2b891a2caa71ec33317c1385e15a90449c0b17342e789e69c0700844154829804220a2409c021102532b615f8cac9bf700a40158217015214126c1c0a5014e360a6eec24f1ba305d416946db8db60b7a6e6c3271ded36e607282749b6b45cc2fe4db388522c125cfc56f173d36b61598c849b5300ac00d80f09b1b0ef41288d83842e00b42824c7198e21e026b8c3270a8127b62fe875d0d7a1c144f64d6d8b520fda6b4ce8f0bfd313e3098c4e9acb1d742fd4d5f8a7e13346a84d4f8a7e353a61bcc3707f5356e3038d8a9aa317c428d4d4ba06609e26a4c6bb04e5351e07c90409a8b122c2468b0096f310dc5bc4d43a1ba1d72197c3d3065d0fd61e9832f0bba350a0d3c3f508320d3c25a41018202069a38cc3d317361c641fa4b3789222cda5d7c48b175d350e81f85fa9a8316b431443fd886a0ff269ac0a50335349665985fc9a230cfc2854d0d8a9213d2684c4cb0aee157a682c48d096d33c6188902299a3113c25e4ccb864e13da660c04d074532d619483a2995f1b1413a4cad97863fa2647c1cb09ed32362a58c79864e0dea638c75f17f531b62e685d11395316e0b580aa98a30cd41d14c4f8cee1d745fd4c4589fe0bea219c433086a2bca621c3fd177b344413c481d804220725cec1b1049a085a5c1c433086a107c5704b798866107c4634b2f8852235a4f6c3f7111f16a413a48618c2617745d2485ba27e17fa42ac5dd0bc6265241ec6130c2a27b241cc435086e223a1d9c8511ffd0e1e1d983868c83058432041878a52061a0c6c0b10319001e05b8006906314c482742c984760b2202fc0b700bd20be2408c70905b0d846a8482788fe34923ecc56f20f91f36059807a8f970924660446b88fa11aa38fc0b3165d1c5e05c871e8e2b08f438b468f80621c520d9c1b30d1d0bb60bb82ec8f7b15bc65746f981aa1be23d4c2bf0de501f6029807c8e0302bc38046f1801e1bc23d3c06900da3144627806b188a45d46218c8f18b616fc2db87a683bb14440ee4667849a199a3d3c5070a4a1ffa3c9c6130cdd1e3e0e382208f1b038413c478b889212f23bbc19909811dd60d481e88edb039468d474b88961832395c5e70c591c8629681c30ae631d2372c7330d491b3e014801703a51ab612381ee8d1f0a2c0f6452f835207b2291c5f5054212e62e3852087931724150436d86b619ca1aec5f5099a146a080c10106b9069e0808df706da37ea080c1a702010dd61ed847686e7172c3a282fd89b200ba17dc5dd0eda18b2108c1b10421037606e847320dd0bb61dd847109410bae26d83930ac909f605e837283bb16e42d885bf0b8a06d412381ea8347109421584311631061e2ef84c7211e17ea064c0c9105e10a441640c9886a108c41c404f898e14a42fd875d0e661d5c30e84e4804301640c38021009e03241af835b1d7d032602c8d7706ae35d2027c059004203246ba834d03ba15e40c3804f0f1a1e4c6b640c9830e008402c81dd06b60d8476186070042061c02c834d009e1e342bc909b03b9013e02c8d5f06aa0d6c7594021834607740c3804f06aa0d6c1b080211f76181c1a682fd001e426a027c021034603240ee8187009e043c13e874b069a115c2ec87550f15013e01081a303ba061c02787ad04fb181c175404f8042068c20e8187019203841a6805b0bee14bc3d190b108ae105420b84091fba16ec2e2875b0a4a3fb42ba82fa8043068c20e81dd01920c3402780210a4e181c13e810f0f5a1b3c13e80c9034607740108607021e1eb4293841d030e1e8c20b8fdd0eba1ccc1a6800f0c0e149c3c6830d0e421ea46ac878f20420aca142c34d08ad09f60d181dd0042181c064804f04fa0bb4293830d083a0a141ba86ad0ec61f2a142c1870a4609f60ee81a30042181c027834d083a061c06490b9050a00cc08883c904fa1cac3e543c98222016c25d87a3082a3d940f98f3c850b0d340ee874b0042068c3038527009e0c3420e818706ea1ab43b183c9097637d420a828487931e3486c433d88fe0f4c1fa427d883a03043d3845b09720f9c13e827e85db04446c84021809e0d340d181dd030e032402d83c9067a04443a58df70dca1a3c01082ed1b1213fc430833110b50bb61a6878d00b636ac27f90d9097620fc20a8df480430d343c681110dca1d2c314868f00b60bb429084d5069a1e3408886e50e9618a434783ff08b23644051802109760a8c09d839f0ed311dc28242ed8bea364417682ac8dcb008400983390dca42ac30284568e9721542be46e580b6)) (q (ReplayFast.packedGroup 6 0x1d7438289f5067a27e28efc33d150547762f991da81a3034406985caa3b709bc14e51d982de0b4a8ebc1770945475613389faa3a7066c0a551cb9cae28128dfc7f5091a1fb28a1c4a308ed44ee1f18476a20b0acc8a14c71a27609ca55bc2b91841256e63890148deb0afc37a487792d6256c21788769187230c882843b084223c2461cb0d11c610bc56c48bb91862ada45cc8b9084622e421e88ba91b32364211843d11c94416571842511a94366072910495af17742e78cb107da313a559c1c721b1237e46f8423087a23b245ccab3086222e246cc8d908622c0255fcad7239610ec2128ae091872afc21288c292b346fc1cf48758872111446b487190e22564222887490e310b42188870a3a34744211843d10e947464af843110e5237e584843111bd473e8e78439084625628e7c95f085a255a552caa5085a2aca8e6c31120310e76630839c95af2c2c470842f15ad472e469842111dd25ce4b48973084a22021cec32520d2102c1ee84c3097a050c809839ca227071c889420184020e042ae51c9812a024c16a455b8992156a8e3c3bd0c693be62f38ef8a05b124481651c581f23aa28e1c2bf05b540b61eb902ca3830aa4305512786e22e2a806c5f31e612d362f391270c591c4623f83d10bde03e45a6841b024a1c440a68705201946168c28222a37f0eec5c951bd8be2113c8ddc5470c1146e622784c2a36f2cd421888f8a21710a422188e89d63071c75887bc89af442c27342fd89ae0bf2823c32507353be63878fed07ae124420d904701e63be28dac431120146ce18f8408a24f449c20d51b181c246aa8d1c5cf23453fd62b781c31fe9413e264856f209d46be05c8d029a4b177469251ad9a7e139a8cbd03d0eb53c7678e87bca0671b9c819827904e603842d39197081146ae186840a9a5715bc6954ba388522e8a8d4c42908862392827c537209d469e1c0839aa34b1acc36b43c5a2ae0f128d1c1c70b2d34fe3508d3e9feb14dc695463b824a18ea4b3c5730ade259a695cfdd1fea34aa8d0c43d0846239a8cfc70f0eb52d362f78b4ca22b17c42a1860a969b03e488a846896372d3458d519d810e054a31ac0750c6936e61338db89627120423e8b128e9f01243a7519b838a24926b6c44d0c111c1e21b80e50c7e1afc3838d6ca33312040728d52a32f0c3427547278e4e12da8cac481162d042e245810aa02f1ea480b8e5692a315dc4a8519188fa19da8c7c2672099352e0e38d4b044145fe0e2917ea033185480c51858d721cea4e1c48108fa270a8bfce571a7634aa826d04d18fe09d28bbc01922eb00a40785115a22a106a183c3bd060e1412377c71d0ddd45ce2958c74a2df34ec275516d90f603e44b74e738b9e39ca8b3c14d029e459602180f0a2a3409402681cca0870f44821514fa29e2b3c21588c49197454456e842511953fbe2fe8fef0c5d2e8e2f08ba2a2c703648c65161821e12da430c5cd10c1457e33b8bfd8efe2ff28aec1852231456e1c0830d073545562438c95830a32528a8c4210876239a8a7c4270882235a8a6c4530c1d1c7638e870706792ff62f3848d17f944fe89f847a9a270394689514b812e128a5b7c67710cf1dfc31646af8c2618545b7463b81c205320d0c1a10c761abc4335149887a27b2813c18505bd2e9681385fc8ddf0f4c37745978b2e1b1413985a30b3a2e9256ac5310a762b52628c08718a13ec658d844311c5192e32583f897070e341cd479f80421e7a1fec48107f91c6623f871896332c645c1913511c2068c5854b1996323ec48a4502f891a40ba58ccb03163210b4568514995da108459d51478bba178c2ef8a34a287041c14d4693805a006c2688692a2831164202513f8776128a4e7c9cf13ba121c4eb49cf891a122c4e75139a272222c21889d0a273110c2148888a26f05bc0a6485b8b9a216a47ac8f508562cc289ac443085210fc4634d0b811e02640cd8d0aa25f44bc218844515b944be465842d11cd3c1e7838fa7095e3eaa894c07100de054235fc5d30d7d165e3b38596a18b014c8624e7f8bc210b473f51238b760ffc3045121838209ca395c4910e55117e22f907ca23f123421482fa9a97352c35a511d8382395a83cc61720f1446633b86d705bd26360c3898ca22f071c80d51158dd61c72889cbfb221f3fdc3ae85a71cc1442e2ce8f1ca213350c2ff5107967210c447e5105838a09e261ec57318792cae2458b2aa2070afc3185101a31e165283fd03320fd30f60e38c3ca1ff17d426c85caa1f712442458b3aa1f3021c19983a2a1eb17345d24b338bba17845994bb18b9a2ec2878d1410bf943a67fa8fdca1c7038469b50e1899a14f481250df9f6e1ef2808c56f2021436669e827886e717d41b950c7809a01242044c3d8ba630f258bc96108fa258a583cb07162d1dc615f8770996315bc658907a960f10a458350859d66421483e50bd8ae619da72fce5f1fb9406680c907aa17307a429250b181ca0fda855c77f20f9424637386d8a11f177c73f507d8aee1794316507987a633da83ac4911669413e0e18ff6a08311fc24089d8969b11fc2408b4ca07f108c59e49ed81ca27b281ac54f0c1d408621a8a2ca02315c44a7500b891a18b27eac45709793f3626385df22313f0e13385ed0b55247e2b78571123d3ee622986649a23132c2bb8d109b6736cc58a4fb79a76) (q (ReplayFast.packedGroup 6 0x47aa1fac5950ace149c10783f5005241bc0a580e11ac60cf41fe8a7a9ac73d944cd4d03848a092c2b34c9f899e3a742c38cb90acd31b6122820e98af133c27a91f3009a4092558c0a521251bfe4a68c9e8c6b160c432455580be15540cc825d0dfd155602f8ab104ba175c15b86290dfe06540c7849518ae019c30d861904b632e484f803b015a471c31a901f0c7a0e941dd86430b2a015c2aa80b309e245f42fc90e70f9b00f43e64c578b7e304237fc5d7056e18a42df866109ee0adc0a781530d261bfa0d6c5c7035a45425cbc029172d1986428814f02a601c434980cf221a012c01d822b860200ba095c12b1c9a358c08a8e3e825704ac6bb811b1d1904ae08781111b25017e02f82b70bae198431485bf1822017c2eb82b70cc218a410482e50bae0adc314822b040601ac056803b047618f432180890662015c1d48309025617e43788143069e05a4598c2f51a05198602f866116612e068ef8a689697451c5d84b31856e175c31485bf041213dc1cc8b308cc3017c022812b194600a43304b3185ca00ea558c2b70bae18a422d8b190ca504ae1158045056e175c3148209040604ac04481cc825712b415b82d90352170c11c8693029a04ac17382af015a09ec8c14693805a00a430d906f211a029c1f2c557007509261508b810539017e124805f0bae1a4c20483e50b8a13da349c1491f190f9611585d715621a4c124805f081217141ed83dd204a47f41f24afd84e6099c5014ab18bae017c1248ab108b2315a558c24900be0524555c45908150b0687d8b31091a2d2a124c2490bae0b0420e84c30d27051c7c642c18492017c2eb82c109ee16fc3148147225d0f961cd901309810b060448045039a00b416042fb8ba631b2160c2490112017c87085d7008a073426990250a4e0b047c68045028e13042428625039a00a411583e50d2606bc2b385db0aea2ac417d8aaa8d2701140e681bd00ee18940a381af0982176c24286928583011429381cd037a01dc30d86290282051c2608485058216ec57e42c18c360b040d74afd88f6176c1ca8692955718b45558a688d271a4c558cab11fba2a8a558c75b0e1e214e54e8a6b14b6214c53c46938d2629a455588bb0c592aae3c086eb14ee2a6c4298a588d272fec4be875d0eb61acc387908f044615c453a8a9910a6299a160c46f0735092658c91ff2402186c044805f21c2175c34981bd008a073411584d3204a149c040839b071a164c1318629014a08dc1248141028e450c03b846f0582252c55185ff0eba1acc111857115410b0622882c115562bf47e98fcb1f7a29141a78ab0858311441608fab24060b6a160c45105823dc40358afd1fa63f2c6fc8fbd1e2a015c1d4834f016a340a57ec45100ee18ac7b98fd71bfa3efc1b38afc95573e9c7838fa31f3e0d3c55552038db21d7c5f58afe8d27017c04487e524021a4c03785d709ee17142698081010e48141c6802f0266480c23b52058c3647a423d520384c602942514f739282123449e4f719ee618ac7b840df825e05340b680dea40347fc349808900be480260ac5e918294806040839b0a0a02a413151ff80be133c27b91ff20490fd64a0893f07ea24ea8ffc22b23fb164c2b351f5899e303c2b581ab23e91a4e044805f0d2547ee1c8839aa3f33ddc7cccf950c563e623a0ce570e823052779c13108ed291652282cc80bf022402f808104c6163c77951f78b7614828f5d1eb059947862fa91e50b9544d68f08a468a1327bc6218b2680bf142410c805f22f245c257ecafd211e2fac52c508f8eba1acc111857114ad2bfe546848d14ed2bf656c8afd15f62bbc4df84810c2a15c48478afe80bf142410c85d70176164c13183990662091c12481090c5205040a3805f225f115c261405f88a22c64159805e93bb273419e89dca12b44d48975023838207ea58dccf7162715c454f498796262c6a4aac2a112a303642e5494d812a024c16947e580421f92499c9cd13ca26fc4eb84812045142604480bb04c6092c28485948deb0d641b88dbe8a13022402380bb0732098c1238109048a1dec12580a9014a02841908331061a01bc2eb852709de13c43148141028e261c26084c30dea1074242894d005e425423d894b0a12255486789328deb47940dd894d005d14264be8bfb0dea1d9c4a8862b0a11261e58c845112960acc4c351f58ad6162c10751f3899e15ac8c084f4a3d30504314497d92fa0b328f2c26d23e5261e7cc897d928a15dc4a3495192a2254a4a6d1e509491bd637a91e9129925d64c3897d090e25d28f9c26f005d41b6836803a9fdf17747f742cd8bba0b327c6c6291a8b0acc1044b0f9a8a2c3a76bc1f31b89017e7c78f8d1e9e3ddc7c28dc51f323b5c120850702c2017a8f8c13308f5415e0bc82d2948b29142bb8a4291772a7c2bb8a9a90af215c425848710851fa63f487f5083e1fb245cc8b911753fae1eb849120ad2db67f3802f01da101a56acad515fe14cc5b64ad595aa3f9419e853116a93f9638686d10d8a1d947f289e51fd626fa4adc48512b51bbe5468a8309161bba8f7c089073d47b62e4829ca3d7293c2488a4c93ef0afc4fb46f58dea41da8f4d0770eba1c1419e8a3c961f2c0c2488b0ea29f2de48a751e7890e23c28f2c3e308f5478e02580f0a3c30afc50149f98bfe1d743828a5b14f2408c53546f58dea) (ReplayFast.packedGroup 6 0x17dc02e85f3102a20d47018341184e3b1c070842b10861f1c3ed918e86831fa416a40c98fea0b5406483408c073e343fa434185aa21043fa842b0f590b567268fa705aa028c04f84a300ba20543fa80910f5a066c0c282b31e050b567268fa7102a1fd4050809f00b61f8442085f30be20b54701883f10860afc0108ea906823ddc7d18f570c0613fc7d643419c9a1fd404f8091003a004c226860501e2066c1a08ec68fc31f847d38e050fe91f867268fa70fc22052207c48d10c6016c02c840f20cd1f862f987f5091a1f8404f809100b2066c763818501f23a1c3028e8c902b1fd440c805d1036123440a4fa79f4e1fd43f6848d10190e9e2fe87650dc61d6c387875d0e3611f41eb8ba31fc212d420d8069074e43127d5c0c107b2106a3edc815057e1f6a7d3ce4d0f32024404f819b0bee028c02c84a31f4e0ab48694fa79f4e027c72685f700b6007469282bb22093e9e72687f50bb6206c3d781851b693e7e02d80591ed20a047624e019bce141c7004f99855e0bca064c4290042207c2dd80c89f1b10a422187a29ee70c9420440c9883a41a40644f7187a21062622c50718893d966928281232e0b827aec05905023aaa42bc341200e411241ac7f510ae123424588349e0f00847544ec78f5e12343d1440f80b6123420a840f10c607847ae4ea9903e12344154e4d8b5a0eca723c32b18393816434848d1081380e3ed848d0fc136ee240843521e13636088810f1b2d362e6d385071b7d358e20a80049a6b1d74659c70521d91eae3d584f68a830cac2a04217836e085a164c1610591314604483a08ab715bc2ad4c318ac236325e1c56f20f52c6e309894c8e47184c58d470b8ba63812027c5cf009d0ec602990ba80130ec4004400786ce00dc0314005822a001c1ad901d0e16003400287229727173c85e459f8b9e167a5c0c45719c92dde6728628964f2f0c2fd4b13849632fa57ece691b8a04447544aa7996641da552c0470096052a522c5670cce14924bec06f00ea0e82047c07100de023c04c91d289a31344191902492b311fc83c48c3887a10e446345198a32172a433c17d05a5214e2fa85209043134c0e484f48aab161c2c7821680bf017c15c85550566204a341c2090d05204e2eb8b76812b025469a473782d641ba38ec153029e033c65146af9e8a07cc6dd464b846a096410b4509891a1cda197c71d065d0c264ac84bc80bf017c3578509157e0c22284c30900be14241d18331118514262eb8509061210742aa805f07460e7c261833106423ad40c0855704fa45e42938bfb0ece1b7416f864a8ee7121416ecc3105b9192e552842308722a9a284c05f0d5e2c64184c55500be175c184864b0a12438474e853d099a0c3402681bd09fa0cc4190839f0b2a45e475a857510462f045c9855709822e5c0e681ad090a11bc23881a90a420dcc0a585db01c21dcc5518e5d13551dce1668a6910ce1af43828afd07f20f444ea47199c8e362c7638d568c970c242aa805f0e320e8c1cf830d06620e0475a8b931faa1214238864b15462a7452d8853233e4172325c64b12922c4c54f90851535192e2ee85fd059a1d743b385750d7a1b742ca8527148a25f416f8181029603846b1864b0b520f447f9899c8e33017c35785550e32380c184805f09fa0e8c1cf830d072a0e3c40985270ee62a8a409d17915622c9a3b9c5ff0eba1c14410471980be1abc02f83a30612155402f830d073e0e041ca8813129226a45238a6917022a0c386847f0e32070436e87731885204e1cf83950bba17f43ae870510260e7c1c7839509fa133c5588d03164f2f0425284c096371854550494d8c2e2a12486c33121c11bbe2c3856686130c2402f86af86620e8a284c4cf0a7a161c2b386670a3d05be0b7894d03350c2602f83a306121424357830d12921bbc0e089a88ddf0bec5348a8d09022c6c2d486ef04e626a2377c6c51626188a284c309099e1bbc62b84f5204a0e540de830d009a46042b3858718a227bc59389870a1203944864c51953629645468a8308a2126c299848b1fb51bbe18486ef15451dce16f812501c21dca377c05f073e1bbc27883a28ddf133c27b83350612155402f86ef1a06164c81d8567029645d410746ef872a133c27b830d024a1bbc534422b80ea08aa524c3d115b524ce15f892690432a1419e8a6a90272074010833d10410fd6047809b04c50c262aa805f0612438474e8335039a007c726430980be0e7c184855507ea18d42ca43098aaa3ad418483f50fca18d44098ad51562017c29385ff074631443ae8763061a13bc27886bd0e0a1a9c5248f0703b2252c81189329e0f141403a84a31aee00bc0dd826d1356252c0e091ca949317fc3b386dd05b6128c22882b31f31204e2aa805f10262924726c39f1d3a438419a81cd0352009429e81ad172e0c842668eb50bae155c8fb83731c9a0aac2288f4f03ee3712726c373055611447cb4a498aaa0fd431a8a490b2938fe05e819a949315542c98a491d6a1bfc558845109460acc8fc4d77826644ea56ac245042527e6314912d029d2776251847887eb017c2aa84cf1a060e8c186839f072a40ec5588c9f07ea261c4fc84f5037a2e5c56a8fe520de27740a580e1221127e629389f887eb017c2aa84cf1a060e7c1d1830d072a0e0481d8ab117d61d7435e870507ea15d42c984510202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7c1c883a0892f0e3424b8474984b186c540477b80e601d43bd4337866e323a60cc4d3039230420eeccf303ba159a461c5d711852e265da8b891a652fbe1ad8c8a8acb0e3c2b24b8d8baa176422b4b8986b634725bdcc2f1852309405b8346964f1ccc58fce610b4e13a24b4c5d50bb225a44e041a5833e06941394b1387520f1a574c1c5163d277e2f18cf51cad25a641c89d092ab277c0e1891c91af07140e0897e918708bc0e7488189d221a62d382728f4707042eb85d9038a259226bc1c3122d0fa62eb85d9162a07144e2404f809e135c21e8443023e04742ea85d9172a0acc1f48b0289af047c08e84d712d217642ea8a6887e317541f844d78baa0fa41f8c2b317290fa60cc8b84809f175447788890bb2235c26b895510d210741f883e9086a239c46187a31102013c47548818a8a220226bc5d711d109c62b984d6809f131c2ef85fb009e1d74138873309d1139684484e48dc31bdc37049e7816e001a4eac56f203126162f18b2688672ba42198ad292e7029c80749698baa10dc07289e292c710d421e88fa92ab03843139128921f20cc2ca48819832130a434c8810baa17644348b0a9103175c2ea888113aa039447748818a6e21ce21e88e890d3175c2ec85371609218e7a98ead05023dea42bc5d92005212e0e18e9290870a74150817912aa041a26bc1c709ad21066cf835f1e6920fe0e284d6906b0cc42024833877e2c4a415c5d70545207e2ee85732225206e2ec8c549033122c80a481592860714488480d87ca0c0401d48078bba32c23fec04b08091bbe26a86ee8feb161c5c447ed8c4e05323f4c5bb23d91f86865905a8fbf112c30447db8382070c4f347d78fae26440e0892e8faf07140e1890e822f00d4031409f822e048404f41179b42045c6b5429383de07ac14981b4825b031c09647d18062018a3e7c38108e91f1e0bd90f686470134017832303a91efe03580691c191a5634a86628edf02e43b7424d899a14fc27a41b1836209340f447b98be207bc05290f6840b0d5c10247af87720eb425a405580a6015414447ad84aa07ba3d2c0e52191135e3d2859909ad1e9688785fa8f33121c61541d5809a07523c4c1e503991e0e2ef85770c591dae30d90448e071c0c43c843510e51d064b48985086e2202381c443087a258a379d1d112e51a3630c90448cf7135428e46499fce1012308c49302c5180e35887828a8f01341154503889e1822280c4231a6a2faa1ecc5e90e810e9e2f486490de50d06113862885ab030c0ab812c8373084c10781b90ac903265bd8b8d00f9028e2678566813f045474b405d8bb20eca010c7bf013e032416a805d0fda008420e87f505c21d6c7f685f700b60164157880d091a18c416682bb0aea0a942e385250ff9027e1a080c905aa01743f680210fea17dc051809f09460abc406841d05c21d6c3878fed0eba1af42f085cd00b60164309848d0c620b3415d8575048615fc1528265074e141c7008ebb083205941ec8fc5016e140408882748a031e241d8434185aa01743f6834100410e9e02d80591ebe3a7c28084130b550d0602e827b22d1008620e87f505c21d6c7f680a3013e128c01083411019008620e87f50146027c251880d05c21d6c7f6802100b601642468631059a3e1c7a882bb0aea311414d87df1d421f5a1a0c05b091a0d04318405d874e210c02e8840881f214431c405da37e01721d3c7f5074e1f3c3e8848d00b90e9e2a383a705aa03243fa805b00b2174c30185ef04ce03e4010840f00ba1234754844d10660f44072882f1c722fbc71d8e370e06181c2d584c50a061484431440f874e180c07c80a3013e128c3fa80591c0a103c75546038a8e0e9c16a8807013e1fd4048805d091a380c301819b10361ee40c2860700423aa4722844d01ca20ca301c851054e215a2a3c2d50fea007400980f10a8e38142268f068a8f0174403440f84f60aba1d3c6110fe90b56051809f094603243fa805905aa0e9c20785470c0618463d68ec700b9180e2158afc8a8f1834420440f80b2103c3d1844315f9103e02c842915fa3b1c7ca43a785aa028c04f84a30fea016c02c83a70c26103c2e685dd0a8e2fac3ad8fed0fda12343188d791f963da47628e811f3e08fc2098c450182059408880fb01961daa2a3c603081f1fd41d3840f0a8e1234215867a8a8f0084064881f20722102207c3a705aa028c04f84a30192103c42080212072207a207c7f500b2123402e8d791d8a3a0408887ac874f0b5406487d110861fd404f809100b21ebc215812b0302066c1d3886905c21d743b287050dc620bc4198c27106a30ac42543a7804220ac42187f500ba0a9c3048e030a8e103a16ac80d003a004c07882d50fd90d067ae8f5085ab0b5441a80a3013e128c1a080a3013e128c6bc805d0fea024402c83a70f5a10ac76281150c223c521d3c0591d563e542088f868683179c3fa842900b63da402c8ec51f96104c7b28d790682045405a81590f4a10a42f38d25047e0e9a1a0c5e70fea10a402d8f6900b23b147e584131eca027c0488f15033604dc16c8ee302be031c1a0812d0d1a34940ce823f05850d0621485e708fa43c216ac0a3013e128c16a87ed07b61fd41a0805d20d220a21a0cd7908520f6c23b80591d8a04dc78a81150f310b563fa83db004241a475440c98fea393416a841d0192) (ReplayFast.packedGroup 6 0x59c209825d0baa0acc2eb86cf190a0fa467080b7017e00ac00b80290bb2096427f8339000e022a06ac0d50fda05b400e802317920e9412e85d50566311c2098ce1016e014405f862704b203ea0b3c41304ba175415984a119c202dc02880bf0046189c12f82590222046c60f8c6501aa0e5c0b68c47074a03ee0a8822919760b4c3208cd2811707e46764007874a175c2ea85930aa215ec045864f022e001c1ad8d00811717542eb85510a4e0e9485986df068e13ec2d885ad217209ec07d808b02ce05942c28aa70bb60d6c33f45db8bae175457981c513790d1e27d8d0f068e34822bdc4fb16f513fe2098035074a0d3464c8062894317541598c0087d3097c12c825d07d1127606f80aa87d3107400e802307d2130c25e8cbf077647ba230c0b715ed0fa62da86270b66118406f819a809f0fa402744618bae1b3c2ea846107d236b2209c25d07e10fa62ea85d9093a0fa420f842913950fa624e85d508260fa224ec5d70baa12741f48423038a2d7a24ec5d70baa176420f842915d111862eb804f12d22fe46058bf5096642a220bc42315bd104e21189e28787455c1e34281875234ba0f8ccf319be08d20f1c5d70bb2013424e41b38be206962c3867a8317062c0cfcf2d1ea607cc6e4418b831607dc0fa8d9a83173c640fc8da6824f1ab40d886ee82033b940fb8d86819707e40fa8d8881930afc4fd40c789420264055408d857e27ca005c7e50b2a16248bc800b0c123fe465f85bb0986126c2518177182500563098a5a8017002c2ca85870aea121420e80151456031c22580c9011a18b43bf88a514a61af44cc90d91495032651585950b0e2b6457d8ae315ea0f4446a89bf038a14b407282790d821b0c35086d118ea18841fb40c7802a40a424d407d830a1b6c25b40158b2a16248bc87e5002a01f40bb80ab0176031c176839e818f01f40bb80150b2a162470084a480fb1f942ca858922f2005465f830d083a002c2c38575090a031c2258e01094a05ec06488cf118a235446388c90bd601f2064c61914b6107452580c90c161c642ed80e10c5a1dfc382833d14920fe2064c41d149617545ab808d0c5a1dfc3c387050dba0cf456d8aa907a20b7c5a6810f07f1031e0f8849a811b179452a407d8c5a319c19e400b8fca16542c491790b0e002c080857b002a32fc065807d06c20d646c880c902ee3604046844b0806126c6b0845d021e118419f88b0811b16542c3800b019205f4065807d06c20d646e79179020215ec0bb8d81036636ac27f828114e60cec20b8413018e01a4049830d083a015c2ba8485024e28d450b823f0c5a1dfc35e8705132606941fc80e7011a078a093d1790c323a646248262819345e42ca8589020215ec00a87e50191032e065800b024e0d841ac8d74824f032c005812706b635ea065c595020215ec00a858922f21f940bd80c98ce602aa03ec7e50b2a16248bc800b020215ec00a8cbf024e0d6c6cb807d1baa095c0be825f04c202ec8e487a11a9a09ec3bd804b0192359a03ec5950b0e002c093835b0af604048bc807d050236c41e18dc880fb002c093835b1b9216542c3800b02021f942c491790af6005465f812706b6365c0ac80b9176e2ecc1d48057078636c411f80cb1b0a05dc3d080ab179202ec6a6877b00ce012c86d8d67218201f2065c23f00ae01a40c590db067e104c20b90fd03c6067c06586a303fd049e3f285950b1245e42c381010af6005465f85d51bee3c4c7c98c57201e095c0aa817b02ee3ea47618ee10cb2049c7188b7d22b23cfc0f983c31ecd049e06380b50062049c03c8219224a45aa32cc27b05021ab47b34127818e196409a812698af16542c381011f2616248bc857b0126097c05d87a107861dec7b3804d216919ce1628e01094515ee005882d070a3eec1aa8df6870b0d6c1a78dde8017002c3f285950b1245e40808de90ce600542c3838517923e243d08015015602ec6f483c31ec21dec026857a8f43112c251477b893a315c1ca82c4893b0ce4180839e802b0054013877b093a0ce21c2c00b1f8e37a433981010b2a161c8bc817b02fa05c40bb8ebd1dbe3e241e183851ec10f0e30c85d503660ffc1494385816e05547d28f11022a031c034823f05020e141d890c107861e825bec61916ad002e2ca858909fa18642ea81010016378c1b28dd716fa12946df8b5718922ac25becb7d1c031f9424c900f1af302ec1ca839e96fb16542c491d703e30e5423d912308a5002e30c85d50c521f942ca858922f213f465f83711e1a19cc2a981f116fa0f9c20183ff0946126c738817b02fa05dc08d80331d6e3e8423d8edb018215847b780eb001619c25bec59522f2161c0d98f5b1af22df4026822d03ab0ce401681d49af32ee41168c57072a126a0d9c619036507c62ca917906e219cc2c38619089607dc7ad81b399be2ee40d981f10efb00640168338836717542f9860b03d606cc00c877c9ad7012c06680f09a870f4421183f69a6b112426149dd866225f2400c449183501ce037807310011f863f087a88133027404c807500e22772699c52706c219ca24ec09d0132341c225849c897316f425c4d2580ea01cc2b5409b813a026c33285909a3b11346314caf8a6e07146a18bfa8f570cc43d54c8f8ade45fa622cbc319621cec2ce8cae985f43a45e14c2b8c4220fe29b883e9853)) (q (ReplayFast.packedGroup 6 0x177c29885fa85070a0c8124aad8a6e14ec556428397b6072c27c42538cc6094c1414bc58e0a1c4a5dbcfed19892ece7278d8d1d21030606087789763158c2e5423f847e08ec7a141f183e22a5a5c0c3d7092210625acc5e30bba288a4ffc2c116b106260ab8188884317944ff41a78842069a027c0b9009d2df62f3900a870b0d641c247b98be61ee25bdc5c523ed0e76224839c87070ea41c141b38a8606ca5afc61918911f4605787d09693186461247bf80ce1efa597c17321011c46212871095af15bc56b45978ba6165a596c5d11d111986312866095cf179c816478f8ae61e3a55fc5731a9523d68d488f490eb21d455f4ae5886a468256dc4a72329191613690fe879301fc65a436395b62b9c2468ae4831302c40c4405380a6059489842838b760f220b4c1690c560a0a112c363044a0d7c1ab83511bb10d8e3228b2d06d20d8c6f14b2d9f5e0dbc6eb4b159d063e0a585c44b09792c1e07780ed05f907be12981ee88cf469c2334b03a11616ec5d644d18662134481285c509a6102471e8e488eeb412c229467583d6337c26984f484ab292402f40e98be2357c85390f304aa1dd2020c3d10bc210d424085fd1b761d743ad87650e0a1c3c3718d4321da106c7d584b50082056408780e9017219d4895481b856e206a0d3c481034d2bf6390909105bd06ee0f281ba8c77112c20340d98896041c06680d9080d11a61e98d230c7611a257bc5cd189d2bd621891c495d306046da4ad186ee3bda567c54b00bd2aa629981e11ec129262a58a35918e1dec19384d3039a01141d140478672011c1cf4a178ade15cc4a949ff899615dc28649bd82ba056c55348db899e017c463c32718392316586843d11e121d6462842d10e923164628431087a2b3a462c8c50846231a465d14f11962b4446d842f1605264e201874492d33edc63a496382920e8a4a8cef11d3604546d3460f8896183a499c5d117e123862f188cf8b9a4512464c6a503f91fb60e2866e8d2b00f418a869500f519be2e9866f0c461a8436287ec900715cc0e387330d7a1fb643484e68fcb174c8cc47078902174c38347cb88f605041cf47ad891215aa002c3a900091e862b791cc8f0f144c3d6477b864e13e2347c3bb0d1d1d160258da906711d0629b8af48e4f122c393471785822d92175c4991de50946016820f042a094417546fd838a1bf413c4715886a2ec20fbc4dd0a3104068c284e681971c54065810103ee12bc78d41f79e3e07dc6d140cb819607e40fa8daf095e36aa38ac7151dde3d042578f3e8e2b1c5438b81f31df612bc7b647179b2e12bc6ff4715a15e3d9a381c58b10051c062c38f0a8dfb34ec274468f860214120d1c1a30d1e10f42218b028dbf258c58346db80ea0eec65e468f83462cec0d18437161519fe7538e670222370a33dcb2d091a2d22339c67311fe238420f88ee82272bf40898e39023e35ba089c1190226355a339c6732342236a339c435165d198e2dd85c9053d197615b8c08850b016c14246598b8a30722edc30d1ded161629b8b608af705f42514519872a15aa27fc5b9053913ce7ff8262893b3ffc8ac4461912222dc15f88a2882702d46b1428583520a121f4c1b503d50ec626784f6874b117425243978a2e14621c1c34f10210d2605e8396868f035c4a842ff80d608ec86d42858e8a322213fc2db18fe4482112c22505fe376a112c34f06aa37ca102c43d08862c520f8ca41057e27f20f1ca43057e27fa0b3c9371266252a07dd1351545022e7f48a3280f31c0c3a0400784ba001c1f8404f8752081201ac0c10761001e2ea825d056601e404580070baa176412e80fb028612848c48c1f006a013c08bc45519c900d62538111006a338405b811719ca11841d48cd8822f129c25d8ce907560e0c67480c1216609fc66c40fb81f6130c2ec800700f2459412e85d518ca128404580fb094e3384142811b016a0f3408b40fb80f2022c00385d904ba4594250804f19ca17542ec845480f309740b38225016e03ec1f48225016e03ec313808b006a17542ec825d04320acc0b380790cba435c0fc81f319da32942c981f119de13ec2a28cd9075a176c1a48431170103ee2ea825d03c617541a685d904ba0dbc1598b8081170d1c20980fb068e09740b38225068e104c2eb8cfb0116001c12f825904ba08641d180b70baa176467c87010cc60acc8f184a10d2e04441e38c1f074a0e5a1f4c21919f1089612e85d503c70acc67041678baa0acc5e9408b84b2097404580b5015e31748ac8bc48117022c0f1822f02cd078e07d816797de324207dc34d03c60e8a045c00704b2097410c808b192231cc8ac816719f22f7a045c3e9000e097410c834703d2022c6358bd702ce1a3a045c5d504ba03ec2eb804d03a606a400f8225000e09740b386270baa097410c814f0d1e2f3c5e5808b0dfa43f40fb8be717a6164c1558be917b209ec38a408b8e2e0f1c5f183a502ee022a209c25d03d10fa65ea834784ba08bc0f4c5d51b59059e2ec811b1946128207dc2b318c9022e2eb862704be2f24279806f19f9001e2ea825d056603ec00380cd0826175c3678c850052096412e82d3011503ee0538007019a033c2eb86cf190a104c00e80230052096404587cb0c4e0356044814e811716b42da829f03d207cc6524007803a008c2da86270b66097c12c849d01aa) (ReplayFast.packedGroup 6 0x14dc59046478c8e14dc6d94867961e4052323c5371d81155622a837c8a2f14dc5384021804217dc22a82650797149c1be423b8a6e262a010c26505a2163c2c68575094e0d342fa85f70a4e0acc57481e50a2e313c2428c43083a12ec166855510ce08ec010826f052e22dc1bd91e30e3108ee6328cd319b2338465d815b00ae02e41d483cb00d608ec3234c4f85a2163c2c684fd12e52ab62ee8aac95d317dc15982d10b1e2ba41378c4f10ce0a6c0bd9104989f0b442c785f705662ba413784c123b2462414d4ae98bee0acc168858f0bea0a7482b82a095c714dc5654aad8bc2231629b8b3e86e710c42228a4c85c30ccc115426586e6171c2e4826505c217dc27e82b308b2450418f8c4e86e723143a0857504ca0dcc2429095059927b624d84a302ee11ea462c26505c217d42fb845909fa149c28d88878b8a273c203437384ca0b842ec85f709fa0acc22c9095110e339c20b8d7707b6317c3fe8372910f17dc1598459212a3e52132c5f709fa149c621841d05660b442c6858f0e8217744f682650b8e23144438ff301c2214c14b868d0e3127b63a0841d0aea3fbc15d82cd090a163c2c685f509fa0a7c1a484c088f33a9c08a8dc280430acc14f817b21a2008203fc479026201fc055441798b61d0203fc39f08ea01fc1f042e193da105c17049ed85a215d420b8741059a12142ee8aad15d2130220bc53b0a6e105a170cae3110e231417089ed150d316e29d8bc68e8314ec3a04c5788fe120453d4c53800e2ac248fc91f134d313e2ec87fd0412234a3fec7fd080d10ce2fb853b0a6e10ca621c4fd0a4e30de25e890f09852e962ee847d09162e92571ca630a6a292a462c8a50a6a22ba443c9990a6a268a3c5c44515c51bee37d88870862270237dc423087a22222cbc8c509c7108c21888e285331e2c69a8c0b053113862708b3d088623c2270c42923690b8657282e1090227b427088a885c32b9417088e7167a177427142e185c222b2271c0e50bfa39747f9875d09c616a437d42e187a203942f082e10eba1c141fc84e31cb91386170875d0e0a1382020c48d0081138687684e109c6165a5f0c5c9103a0cb45f0451d8aea1472612c43108462372605c44918c127b624089ec97df03b40094b698c2618545b44bdb855e19725e4c51f14b12b4e6699002882f105c569412b82562b6232ec1990cba425c0be84c08a3f147c52d8a5304ba24e429b881f13312f1e86183628a3f27cc52d8a37114a2bcc4528fe90eb61b1c52680f9182a266206ac2b901a908560d8851e811b023451b41b7836e08525e0c57322b92bc62988af095e710c45264adf8bb2172c18383ff0735027e04f8adf1dd6046474249b98382070c4dc4adf813e361a02ec05d02a1233657988cd08622b7a5dfcd3701c22db67b18c7a960f0ae45df49bb9f9a26ea570c5c50a4927460ba91368593070c390873b0d522742009c013059129160098bee87c3004c1f0428380260a0a4e7c013160d243e009890e89a3004c26847ad80261eb236dc0130db525ce0098bc685fb004c17e470380261c0a2a3c0130a8d234e00991e090a3004c5ed40c78026031a419c01312e50c8e00983228c93004c3244829802620ca115c0130455208e0098b6c903b004c8f2437380260dca3d8c0131cb10c76009831c8f3f004c5e4468d80262f0212bc01304ad12260099030881f004c80740ab802602aa017c013005d0ece0098fe686972ef43b64347838a131c1338fc31a910c5669d872084bf135452241cd856e1a32023c047205104ae2118ae281e3004c24440a191a62b82048c2b91271017639b815280b70c7c20240598026022412c825f18f605444e791ef071e0e3432580290e6d00861a381068027004c207834a803f0bdc18a401d87a224ca009c01f1052016c00f801300ba0d2a009c81d087a0d2c22b801303320082009c059003a004c078812a80b71e7c00fc34b04ba2144050809100b6004c00f83b3055e07340c5854b0f62321427943b38696016c02c83b30b6a16b441182e50549208e02d80590b6a16b415043b387660d2e41182b9000e0d2a3bdc1bd0ef5302626386fc88d311fc2344c0587a203e481e4bf58806478a5f8cf250a0e3cba5b3cffd0b8a301a57ccbf116ce14e457c4bf18a6614b4579438586da43ac6fb436d86da0e146f44b2d965a09d42d185a9186d2d662a68d6c93b3188462149d18a5a3f7a269c5b9180906a626981a909e9104e7cd8f89076a104a4aacc530ab5104e7c48f051f263ab42098dc891af235c4aa49cf80e2316a366c9cf13a22762339c5e116b10b267f384088347068c339416182c20b2436690a518752fbe30d85cb07c30f8c1f0802e97d3130c0b884bc97b3184c5514a2189ba08342b34a19898e07145ec49d193ca12444e84799a0ea2d82335c48b090e2b8a092c48707ae19ac3cc841b024a0604079817e9143070c8cd489593ae108c4e64425912a10944508423112d1096212843d1441225644a8a0f086228625f3c17902da0bcc5584be3859e3dd2576c31923f5234e84a8aed0856234a141c54b0506208418e41018ae6070c0804ae1a12a23bc5708441167516f60bb83bb20e200ac2ab451d8b7a171c28e4bdf845a3a725ecc52d09d12f5e41a85c518212f5630b899e93ab173c4ea4bc5978a1d725e7c59d219102360468a5a9797))) (q (q (ReplayFast.packedGroup 6 0xae402c415582aa2be2271c5e71701001605a80048803152c27140d38802034a269c54d09a5027604b809c857b0f748d942358c4a0af411a446788fa119a393c47d0e4d1c562408714918b14fc0744675848e19d2419c5d31f8513464ee84d0813b02744194201960e08046284873a3562f0a433d0ed127920b6222842d11d90536346814c8fc313f461b47cf9ef61e660f8857302cd0fae2e684c919620fac2d5412b825610b421c8b0c8ea72c842408b608e83107426181a28cf7315c52f847d14c1197622a8f968c8f442c8db45fd93c212044e44585a31a44441ef8406852b0a5421a8429141d14ee21a8ea489c70cac27c431d864a0e8a092c1250a763734010825d059e1d4c2fb82ab19aa2b4a0c9cb2b03250b367d88435207d078e0f18a9c852b226c21e8a12850319ec2458b3684cb0c7460e4125824a14ec2938a34824b04941324205840a0a52092c1250a760c94293837a824b14ec6b881248477175c7ff4125824a107411d84bd098640dc2428181004217dc21288b90fc2138a11dc647024b08ec01084fd0a4e16548bc85750b1a25cc33984850bfa0b343ad8ae9118a1d046028124847708ec2c282810ea62fac3b386dd05b61f3a2c2c58509022ba2140c4fd047614ec78590010aea1634244818f056e00842fb82811de615ec7cc4281804219cc2fe875b1fda261c62b8866847714ec6b8823b05021972271c4e311891d0601087988cbb08ec01085f7055e13f4293859522f215d42c68973090a1974166892f15c515a60498097091108ee010823b0a7635c43a0856915c621cc2c24569804208ec29d8d71142e211c4168569086a259c2b8857316b921ce5748435126108ee29d8d7110e6178c39188dd0476161457484350bfa32ac3ae84b9123d237627e853b1ae23c2c2ba858d091240043238873059a121477988dc925f00843918931125e19cc87a45698ad224bc43045698ad23fa2498cfe90ece1b743ae872323860b6c54b8b9302cd05a61dc8168925f28b4497856f126128b62b885731461285e3238860908f285c8088ac88ea700843a947cf8a6e29023a9c53703e11d0601087410f9e1d4c2b88537108d259e29b897e920729bc21888ac91bb178c2fe875b1fda14dc543881914f921ce010853713f9211e5198a2d086a2182416c96712ca15c458e47cf804214dc49747998a6e28ca3a9c0210a6e28523a0c0210a6e28c229dc5f700be14ec010851e8deb0b14260462f9a6620b46eb83651bc5163e37a8dc306c23e0a2c1c5270e4915a63b386dd238515562f1826701ca10f47f945239a6e30540878cac8a2f111421c88dc89731af488e408395b62c5c23f89768093020c1cf4045808a01240a944179d660a7624287ce81a7034c8f140218042149c11780210a4e0a742ca9179082e098c6b885830867133c46344178a4e00843a6829c879717dc02f432d96fe1302117c5d70b2a08bc19683bd22022ee41168c20865b09741cf906d108d08be12e85950bae438474e858d17be0c84314822f07c90c6e52e842914c106b62e381ac85eb3714734811b1e0106b60d684f485a32e0c25142cb848e0a4a14ec5f700be0082117c557210e0e7c1178ab0853330944398b04852b23e421a88dc8503107462140218042099629b853115210746016801b03a106e62988902834b198c1f441938f322d1a0aac5370a762bc203fc1b90ad10086293802100fe1ddc81b8485083a16542ba82cd0a6e2a5a03fc0210a4e097403f85f5034a45e410985950b1a064c0aa85750bee068c13282990e81055629385950b1a064c165815509fa0a541d1813d0286418c05686430bf218f410187a705ea0d9402b8280852b17642fa804b08020c7c406881d16ae0e5c14e419389fa122203fc02109fa149c8bc859504c21634055807f032613040bb875280ff0084293917904c213f42ca858d015615d403f82950e8210cc14cc2cd090a105c8008ef2852b01fc2fb82658a4e15520d2c6ef034a097433342578126452a03fc5f50a4e01fc611840b081216542e085c50b92316c56f407f8bb2008427e852704ba316c132807f0d1e45e42ca826104ae0a5203fc26500fe00842ec8299097a105c84a865b16ae3e5214cc2650a4e008462d825d00fe1d042ee85d9083a2fac3ad8fed063e45e42ca82610aea1634317850505760a5601d84f284cb149c03f8741184e1074132848517fd099601087770bee116203fc07f00420b2c27e852717e6122203fcc6300fe17642fa82651846411c2048f0b0b8217242c3830684cb17642fa84fd0a4e0c6c19683ff103a172c5f9880c824b14dc482407f8b8a3dca010c26500420b442c6807f024a05f401082d10bee099403f858d024a05ec15985f5053e13f42938be106360dea092c4a51816128a03fc5f704ca008416882b30bb213f4293807f024a079414a829918d504962fb82d10b1e01fc159852720ae148a03fc021024a0f6c779826505a212e409284fd0b1a163c0f2807e85330ecc196837a824b099401082d10b1a163c14c8aad0aea0f2c20e85fd0a2e1d743ad87650e361c3c3718c4f0b0a31cc092853716a531ce27e80ab064a417a635c209072d12e62fb82b30bea149c25c829c98cf17641d988d2879332cc3bf407f9aee02ac03f83c9072200ba627cc4f0599316e2c38594989f12442468a7a95d3) (ReplayFast.packedGroup 6 0x32654780c9147d0bae17580aa8eaf1e543ab8d6690430c641c9839a8ad722ec55144e7898e142c34d84e6851f1a1c147430b8b920c2a17cc8e105f1136e26d825184a215aa40bca7913ee28ea38bc61316dd0a0614087169003173c73747c9884e226a3d5d15316a515ae1c9856a8f4344fc23b428185022d542438b408e2f0a045b142c185821c5c4ff848716891e7e2328df08f2b2ecc08d81151c851e1e01583388eaf36346bd42158b0e0854377425f8b0e097a0d8c1b10f0e028a379c7571b4d028605090950de51d5e7a4835b1e991a266d08f3b06b63cda335c04b067113c6792835b1e4d075627881d486c72f1c1b1866b15dd18be4aa8e928ab336dc6fe85591bdd0e1631783848bf3190c2fc834f0c79163e2c7868881eb2c5407a8f7f1b851bce3798441084e23ba379c8ff085e2cea344cdc91f260d6c7c4430b8b8e0c2a341c53f201103d607a834f1b79197605490ee8cb305f42bd80a905ad19262e787a08b4b20947c84585893633aa272c5cf06220f44272453b8d4a07fa297cd971ab6364a27bc4bd07362fa48504471897a130c2a2890e887b132c2bb907d081a142a212c445085a23a21fdc7330e8e2f0c8ad855a86e7320c17e88d2842f2c1c1228216853b1884759829d20f90be68108a14839716941fd40138f560cc460c81cb00250ab62648cb1123e3a4a143c1e1169d01ce039879e83432ea42ad8b9f047a0682141c283087210b44e04283936a108c4d941c9816e018a0dfc9170902247208ec3d71065044e29d89c108522712082c99b09022682062c6150b9a39d201fc47102ee4282008c105002200fc44f8431143d00fe008803f020a23b446f882d085223441ce88fc807f041421e84310022178c20e81250bee2c242c285fb0eba1af420e82ad134e34dc0708112802304142fb8011084a00fc0088105112e10a444d842d073a224a01fc105002217dc2128105002210c42228443143a0e74504401180220414092803f0bee1bcc37d808d8bc617ec25c875c802304140628011024a015420e808d13be06f45eb4011818a0414092811d073a004473588e8802304940088882818b04141b981050a5e015620e832b0cb21012008c5e30bf61d7435e8d3713be1d6c363826700aa0042046c885085a222201fc105011a072437d812505060a1a008c03f0bf61d743a386150b9a13245d48cb1037e1d5c06282f900221a22141c5e3130e17ea0e4c5e3024a17ec3ae86bd083a17dc0e4879509ee0a0c44644f7824a17ec3ae87470ade1324658891f1fed07262ec8d3701c2101c2e09002823b44e42f185fb0eba1af4399841d1a6e0384205909510e60cac323408d824a0414143808d0df6178c2fd87670dba1d7435e8d37023a0b7a046c105088a10c42f18125050e17ec3ae86bd083a14bc32e81c9011a261408e8d371331072640081c901c234dc3e441c9865620047f180ef0b8a19240e484f68cbb110c222843115ba107460d90e3227114be0828445024a17dc297839d179114be22184310bc617ec3ae86bd0e66107489c8b351a6e038443942878bee041414388b90bee0ab42ec9003059e118466a4287820a17dc45c8105088610c42fb828715760e7402f42878cba041422284310bc604942fb8bc9050e14ba32ec267132d14be082844308622aea143cabd0bf61d7430a85cd099232c43ab830d050d04160828a01020a04942f18fdd0eba1af429786830cba21fa341c1050a5e230434189a68a5f14bc09285e31fba1d7435e8105134e44744a3452f820a269c2978683824a2782297c1250bc63f743ae86bd020a14bc4a9865da23a269a297c105102e04942f18fdd0eba1af42fb852f15920a0c4d38db9156914be08281250bc63f743ae86bd134e0bd60e28e56820b041444882f5020a04944f8898f0bfe1d9c36e87630d4e1974884852f05bd19760e089268a5f046c0ff42f585ea17dc1facdcd00bd0bd6082812513fa17fc3ae87470e660bd21e7c5f705620ae449842f58ade13248d6891f17850a1e1e78fe2833f11645eb4105850e178c2fb82b1024a3f743ae86bd020a1a0c0cf81bd172e395c17a8ca311060fd42fb82b108ae23744ce43f58a9645e41fa8eb50d1a463438c42f58bee0ac4297805e833f0a1c2fb812505623a740cf892f08ae3ca476b86ad1e9d067e74e86ad033d041609282870bee0ac44108a17037a2e5c4ef88831062328c32e845b0226041417a48318bee0ac4297899d08b2283a297c54b0a8214bc41889a4942f0a1c2fb82b1125e197402f4a1381de03b4428465d824a1972497c2870f56304407780ed13ba214232ec5f70cb920862fb82870572342c09282830562017c32ec54b0cb90a0e02f854b08020a0c195882103962fba0cfc54b033d0a1e49789a3125e0a1c09285e31fba1d6c363875d0d7a099c4f0912122da30544c549e18bc63f744c3c75d0d7a1d9c36e8bbe925f04942f189e1125e261a507c5f7056223724f0c5e31fba1d7439981c51d25261e7fa8910850f04942f18fdd0eba1ccc35e8287130e253c88e89ae930f3a4c4b3c1c50386244a143c1250bc63f743ad86c712ce2af44d788bf01f2099c0f8828692cf0494497493184124182497cfdd0eba1d1c2b78d2b099230bc48fc1bd061a080246ecaf521ee44440b682f481bf0f3c20240d7a31a43dc06b80de80b3)) (q (ReplayFast.packedGroup 6 0x14402b8dbe87730ee41db8f8691ab2354483833f11e116962d28dc6925333d413c465d8b76197248ecf49076a3d42489c62b0cb5240e20e9037034522ee195895320490cde2e283370765222630d8e1684a7222461641ef84a607ba445c16b1c7d2226824871287130e2477b486b9d6a12923a5c5f30e95215630c8ffe8f1317d4870853d1d3a429c026878888cf0c342334843899e3ff241cc69322cd0c8619083351039208e115839e8fcb1c0c2ca432f9dee47bc1868381065d1f560e387e489af071426b47cf85721daa3ccc3db0c8a167a3c5c1c51ce51d5624d865a8dc3071449044b1838a269a0dfc1c3038a06fa255c1c50386246a254c4b1095612a477444b19dda12c479e46df8afa190c2d789b10cb506962f985d5034a0a6a34dc6131cf119ce0e181c510d50ca6194808720e5139e0e384e68cc71854459465d8b8a1724421417b8df205ec098463f887643522f1c5eb0a561f6434d8d1089cf14ac273459f80b6208c19980ef0815163e2b9858e8a13184c28443c987922df22c7c1c71001162e4f18839139504c61ed87a0818f3ff46098c070b12162c0988257018d05de0e3858d236205da1c7c1c702ed01fe1c7807e82ef173c0bb458d8ae6445a2b4c9e50902273228fc4db008d0b5e370801e85a718643c54085810a24ba0f7c2d30cc502ae00480ab0022059e30c810b800e400a055c5370bee002400880ab055613f426f810b0a3e163c0b384d50fea340c1c781ee82cf137c2c6410b8012004405588550e02042c20e84c30bf606043ae87670dba0b7c44489291225042e055800900221c042fb8855055613f47ee875d0e660b5c08581670b2a45e42c481ef956212944b941679d6a2ac430c892d094a0ddc3aa84c082170b3c26f81cf03d2334c0e18166815717dc00482b10022137c055851f0b1e15a422c8902815717dc00482b1002202ac3ae873303de214416b810a83df17dc00482b1002213540f788c10639042e08580aa8b1f0e543fa858d8aa2163a0f7c00901561d7400884d50b0e15147fe81ee85af0b3c26f9029061a0b5c7bd81e30f323ce216bc4df039e20c445d410b80120b3c3ad849b02160b5c7bc4569888a10fc48e888b103e21e2085c6cd04e2042c4ba42d79636002426f879902ce216c13882d683df002426f82cf0f9e07ba2b2c08719810e2604482b918f6033c0a7431b810e32d2058c0b10fa9011e1ca804685af268423e899e83df167c04182712082270c4e24195864a3552004c9770012049430c8529056e17dc8308c21055e11546728b190e021b7a0bbc63f20fe200208ed09705e5002612e8009056e04741c49060823b17dc5ed80090bb20adc61085f70012047433988511fba1d7439981771786400418691410a8a0dea08ec0090bb20adc61086730bee21447ee875d0e660b5c0de811c82ef269c4018946819f033c8f140ab97f617fc2fd85e31269002612e800912ee0c6c0c789771a520adc2fb82af04b61224055858d1e16116c6738b768157063c4bb81771a5207bc2b781950e46451c7ee875d0e662f0c18680ab0cf62d2a055cb83015508e62db8d40801317dc0bb9001056e0abc17990830cba425c4e8817d02ea05e46d4876922ce082401486290cda319465d8ce9188e307c5ca8cdd194a08e405a800885af3a4c0f7c9a704e2251a08ec2b7055e0bcc0f782090c52321465281f31729042e309810b0239093e066916682ef25dc815824f1a4a15a4800856502ee304c24d424fa05634942b484df12ee073c15b8c211302093c16b818f22d233a46328c8511ae12bc67049b1895e235a2b2d02b1a4a15924c0d02b1a4a15a44c0818f0acb1c0c2b2848893030adc2fb8f9892ef17dc5ed423384661c724b6c271127524d651784291445224e2b9889285a3318422482d08683186437780070681012627e8395009208c41cf4929892e24a2496cab11d6a129425e48898e66200c39089b090ab17742f1888910a901261ca8c550b6616c423a847b1ffa05dc0248702823b2604496896d023a25da444c2711269167e2e786770b3e2f540e3888885a30e541ed8325179a304c0bb82d0936b0f6c4adcffd180e15d44ad498f88920de24c3cc75176e1cc2476c5750e2d06861c081a090e72f1483b478b89aa234a08ec4c70239093e052824f10e5136653d8c2314c10d2e072834a88e313f423841bb89b206ea02dc3dd00b5134e2698b5882d3090c0b443478ba60d1a24ec8c309390be617c885a892f07144ef42eb9a4e125c1754443a20e10a422188ec88631e2c218842d11a91e2e3c588f0930b184c30a8b4292ab02a483549538b8a284c204491d887e2472497c01701de01720ddc26d0375249e2fa821103ae2b840db491fa3b6462c14d491d885a2cf2481c49b1f2a3e147c78dc506b60d8a0bdc17b06e923fe1bb84c291df186c11d48dd94be039445548d186ee12f2466cccb00bd230668191709177371479481f31e9e164c0ee48b98a4e2ee409246af8d5e3c8244fc9830ade25fa44dc4d50a49225e8d2821e90a32144481489383862002428c443085222a20d8c1ed036206a2132c85104c9222630b893e910b149c515812489cf0cfc27347518b9e1d4243fd0bf1c8121ce381856684a303c4128802e906717dc21288cc86372b9418d483186ee40a2412c481150d1e5651f84811471) (q (ReplayFast.packedGroup 6 0x19f400f8f4880f70b04055819280a3051483040239e9a008c0288ef1028e01e66528ca70c51008e0288ef100463a6c6d381111cb63294653873c80471bcc0288ef1230e396c70c816d020e008c03c803900f503360668bf480f702cc1e1807a81031a040914079875a0eac7aa88291ea101466d3818102423d3c040811b1cb625440d4807902f203345fa8f4720b2463413d87e91de601448b283a280a33d2417b8ecb123a3d4405a83e700a21a5470c405182f23d14052815d016a01440a48101020a08a45f3410187ce3d2417b80371e8a057405a8051149a20440b084490dd20404366867d03560c5c0e28f1880f3060403c41a983021be44a841059e8608fc08241619e923d0c32082ff001a435c3798344820b01a41638069187605843458610820308a41074099878a1f32027c04f1e91020677880811b4d021e8c38e9a81070d9c6d3408192a2046c8c98e5a80f3254408d87351cb5006600c80790106041413387950102187c13f40198cda006433d40818a8a2a3a00cc099010e04040df8083043201e400c81a91269006619a8087020217cc304877500f2040404182191562021c0e78099037e2b5431a88650376020400c905f073e0f84289822a837f020c10c8079072a06fc12a8d0322e20e7a12ac4dd18d906fe1f183950a321eb42e283290016301a080c10100421a3a080c0830432095419a868f010609c40824087810e2b3c22d86b7020206fc2a2c48114d5116e0438acf01320e541f187f50aa20ca407885931ff906fe547810181061a3c2ee904f0669021e29385430a92021c04180790f2a04143658335098e1c843358100818f0704310875d0ece1acc35e8565044501e637385f70cf60adc0418219018e15a4010872d18aa073c0438c9b0a8a01e422d8c96810f020c10c81bf11ae120404345698dce002433d861b056e34c419a40c78e5a19ec37380c70bfa1d4c6158568818f400406381248bfb400433d902b0e5a1b9c4ad8bfb0eba1d6c3a38fed0f06269c19085fc8f07188441f83348e5b23bc33d46e7856e19ec30d90450d1d031e81580c68d9729942408a888d6f299c2408a8a8cdb27d424089fa8a9b15343a64335904a298a041c0830d1e0cd43368621107e0412336c3f5150e1204336468f94d21204546468987c247c401743e382660f8c609466d87ea298a30fc2bf0f29105e0b88e3e8107175420b80831892186c33d408398aa020a20bc2b9066b24ec24089408643188420b8782835317cc2ea861b1a9e133419a83210b9629140d48b7a89cb187c31084e48cd71cec3628565a24209e4135818d8dba1aa416d82df03fe046c0ad8779090206321fac3f50a9208ba2adcd8320e1144e09987a0898b174459644b180be12a62a588ba83971b440e544958bb22152119c9c30ddd01163678045046620e40e9441381ca276462642338466073a0f8c0fb015607c21dbd0ed0e0a2ff21d3c3a7078244447888e77023637a21d3cebd0c0e3ae219cc3ff06710b7622e849a840b0efc260407982260814138807883db07b43ed81c5124507b63ed8988821300b40f6866d0212006c015802d045617e20f6c1ed005a19b42e183a70a4e16fc2db81d90a4107b601682dd1792123c2a181ed0b860e9e4f981e114a90b7602f8549091d09de07c8d1f074e1b2c24286d905b9037e26481c70b9e09dc75886bb061a037c2d543b384ce0afc82642758d7a1c1413a43938aee15bc4c3427584ea16a485843078042207a169c4d51aa10a5e344884106de0d5c6ce428d8bf62fec2ef8afa847b0aa42f982b282d3235c0c28967135e07044a7408792ca07044e340198036021c1cf8eb50aae0c6c87c83a30aca141426f866b070200648bc903b233a2a9484c8473098205a431384df003619ac18685950aea44042fa828d134e12c411e839705160a5c30584130e320494484423d860e08f416985a704e61b04350853909d90c1e26f85730196227a169c7230ea212a4545428d8b9e15bc2ad87490d6e1b9c3de81bf0f2622820b4ceb50cda05a488085f1238108f60658aea82d30aac0c54085939a02140b481e78bea05920f2c9cf081105a6004801082cb02142ec81650c360f6c40d8d071c7a00440b488d3063e47ea0b4c1651a0e186c2ec8085103600443cc83db098a05a20b2c1650b8a131427e888702d3273c204830d010a107469f8bc3096213a20b2c085015605a40b2803b04120a34084416989fa079471e80ab0bb2234c18f82bd0e5a0e8a0b2c4fb05a6079c5ce848f0a26080c32182090c7a04a4035828d0522015c1db823d015a15e40b281691dee17e46678b3082d318f402b868f0732196c24a80b302d10b4e42985930a49079604285d909be17042e490f909fa02ac1d981e505a60c1c29242d3a1f213f41d985c10bb247bc49381cf0375021605584d51a4a161c3fa86ef1ffa0e4c04286671136176471e82d2810b135430c8a2105720214633489b8b76226a4e6c021015527166e08dc708ca35f23c3c2c10012064e3c38193167d270e2b29180938304942ee88ce936310a472f4981864e017a4bbc41f091a12041e88b7d169a1dfc3c287050dc6458468d49758b26062a4a9c2cf00751aae0e386aa9117174c6a947ab869e2c4a3c3c1930f55054e0a9888b02a1005e00b8786926b18d477a492f9c9636440888e8a925b) (ReplayFast.packedGroup 6 0x3a41fa8a8684532684105801914c21c1435e80591dee0384186888e8417268405981bf151a08a41168a87041608be0108bfb151d08b605981bf151a00844d0854108022a240de85df125108a605987f7045212a45434229816606fc54689a1004209c44a080e1045210742ff87670dba2db2114cc63016506fe2f98bac835302cc2b88433151503a62ed84e8816703a405981a9037e2a247d988c4837f13ec0d48549037d089e73386071cf502ce05980e980be06a2059c1a90a92072407480b2835306a4456420b8eba075e0e290dc83532a3c5288a87134206a454684450a6a17fc3ae870503ae1ccc0e28caf1ad203842d384e9061a2aaa0ebca6100320c4431f41b1990e18e20d4c9a1150e29444568539038a018429d8a871342294429c81c503521ccc7498161151506a65288a8713422a3c54481b107ce071429588ad00c206a41868a6f067e10bc0ff86a50d46437438780e109c613620d9c1c5100614ea0d4c1c50a56286439d86a9035106c6309852b0baa298400c83110c9216345458ab7128106a603081fe811b0234546853113f6078427d82ab0022277c00081c503622a1a046ca8d0a6227ec12e808d128103264fd81e10bda13ec8ea8a6f01f20a2436487a514c202ce45689fb151206cc54381a914de03e429681d70192097405941d794de2a244fd8a51067e075a0d4c54f035106ce54489fb0a92134c5288a6f067e1ab45544127934202ac54691d50366294429c812683672c0c5378a610032344c456412793f6323c54589fb134207140558a8d024e2a24059825d151e1dc451f4127824e06ca064c4d3150e11344fd8665175a153c54481e10a5a03241678f590f723aba0ebc42f01f20e9c7c441c983920fd43c441c9934215244568a6f037e134c3bd81ba837f2a244568a6f0f2e29420ddca6100320d2a0dcc54918f106ae35e82f48353294429989fb03c226848ea81c5115a018463881fc816726844a0831505e90266059809883172ef41fc417994ee22d407c8a0282c7113445a817902c6062c04288ae831705e40b181b9139a05e60c48179115d06262a5832b06f505e6192841d0bfe1d7477b8883100621b20b6c4cf1c8d058e195888482c3161c169415d8a9213420acd07307b6308c09e8c12825b04fc609409b9b1e043c6b9400b8136130c26084fd025a175c0ab854923723bd40059179077e18142c890a7049a353c46290ad05160fd45cb880d0509055e567805f13020dea04dc09b159e45e41fa81992075026e2a48159204a04b477a815d02ae026c0afc90f0979057684f803b077a20320abc4bb017a3bd40ab85d7208a0cb4116886482b315240ab85bf0b72182c8bc9045045a333a0abc1570a92310405e84bb0bae34342df832d1dea31244324157a2f6055c567859482af164c27a81570b7e092c2eb827c82af0bbc409412d82b204b430c85d716fe133c681903a825b133c68185d7184218640968231017613ca096c4cf1a06175c30c812d02b2098c5ab815682b3175c61084cf045e089c8fe41578982133c1d18331118e130c0058456825b0e7c1ca86f48247152456740a39972028a089c1f317e1044683e860308410416450898b038227a2080c1ed19090036339800c81fb44448b1840881af44448b180d6819f410c3b640358bce12341e8841f0c26174473c801d0a1219e438b864d02b602e436983ad048600d420d40cd8bd60d0c7b840b7824a32c2057c3db07c626d471e80f0810f17642fc86288107362c6e540798a72323a031c5f10a864702027c5b9238100f615380398be64012011cc810f8e458c23b401f83862462006c87b03822232000c0011de23294653800d05463862000c6f31e9a3d2401180011cb6369c01980b500c6195c34b801f1e960ebc1e340378ac2075a00fcf4d1e92008c00f8f471b4e279c32b8697016e007c3d58f46803f0e6470c800d8002396c01c80231b4e1bcc0014001800238640a4807880030004765813f00f100060068ef11b4e00c40578001094e008c3488188801b04dc7658087001a369c057820a801b04d465040058226162a001c7d1015e1cba000c0051e8e3d3400f8d6b1d3600041d48f488003000c7a7800108223d22000c04f1e9200040af80368003000c7a78f4d007a0d340118001001a193c0e48da6801b1bdc8598345001a03f2027cda71e9a3bc401e834d0106013c70c40838172008c080404f80063d3c7a68023027a3b2c0ab876f0d321a5c0274005800a3bc40418f4c800b369c7a680031e9e12cc05c803d069a008c1e689e680073d340828da70046000c7a3801f194e1c7c70c8149208a1152001cef10006033474d4003807a3d241d4892d1b4e0ddc05c834d0046329c0ac8005082a3d4406786550fa2018c70c80030316058c11b849c819f126c22e8159003e1a2c09680cf1d95041601e834d1e9a369c05b802302863864080c0311091020e6d3802302861c7c70c403d807a007c4658f4e807b007c229400b8a923bd400583bf0d06440200fc01f1e9100de09b8eca803f007c7a78f4d06ae00f401b8a4c807b007c7a78f4d07ce0d341928f471e9200dc01e8e191e920c947a3834d003e3d3c7a683e700460e0c3768685088e12cc0a18ef0807b0e0c01e82d6806f10342088f5123263a6a00fcf4d08063d1c04183e70046369c01b89e70ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab47b686590f8e218a0b1c163116605ec11988af025a023405181e711061e2c23e87cf1155058e0b1816103cd05ee436817b1146220c11988af0ae604b404688b70c26028c3f6801908fa206c455417b90da220c11988af038615cc0b1812d011a22dc30980a303ce1fb44018771003211f435286d70efe224445581fb05b622a40bd81d905762df415285430a3908ce0b184cd03ce14fc0bb841d025a22dc3098725204a229c00c90f3061a17440de83f510da08cc45985710c4633dc36285a904e6220a0b1c8b1047e0aac0f388b70bca04b40468613014617540b188ab091618b43bf82d3115e0fec4598ab7172621b2169c12d011a22dc0b188ab091622c411f82ab02ee10742f2862d0f0a1b8c25a877f0e0a079c05185490372057445288a7067a0c341b64163916208fc15588b702ee04b430980a303ce186c624888310da058c15688af0372114a156c4c70b1d058e0f3861b189221b444188b70bca05dc0b1815d114a22a4457857309cd0aae45b85e502ee04b404681e70c42006423e816311561dac0ae88a511520ae4457888309ce21b211fc575116e22c42bb88b303ce175411f8ffd18aa0e542e287ca847f22c40f385750b2a22dc2bb88b302ee181c11f904b114a04b424d85a4847f04b404688b7090a122c5b388aa824f1524093418d8be246ea0bbc1e702ee18242f9889111521994458812d011a028c0f0818d115e1ab47b58427083e229426988a6831b079c0bb86090be6224445486651162220c45b86130146131c1a383d107ae229c4558c5f184e0c3407086fc82ef079c33288b10a9222bc2638883038a153c452812d011a05dc310801908fa45cc455873b184e1b143c64177916e184c05181e70baa1e2c44988b3156e21b2096c1e7025a113c872412d8016220c09688b302ee08fc45388a503ce22dc05185d5115e132402d864906221f640e387390e761b44155841d1152179c27283d104d60fe40c68dd31145063635c818d20c90aae0f388b71152178c155423f83ce028c2258c5f18b20c3419880e1115e2e3c02d4177825a08fc45988a5014605dc4538649055905de441812d047e22cc0f388b70c26028c22582c7115e15bc0bb805a847f22ac45981e7116e028c23f88a708960b1c457823f05550b1e198883508160e8c2e081491a6104b61568883114a22dc30980a303ce016c0e3812d0ae60e3c80d80e1061a0c44453844b081504b602d88a503ce0b1c1868311114e112c09684f680b7016c0f342c789be086426d82c707ce11fc02388aa858f028c44187c50e761b1435c86dd038e079c0e688a3171e09cc13590650ef20b7a096c5d5184231641ed812c855b002c45740a383ce028c15688af09a62294163853311610b1e15688af0b06028a156c2ad0a722292156c1e7014619a429688b08557199445840a3814622bc0f382ab03722292155c0a3115e002c0f3834d0a663ecc46288b08147079c05188a70a7214b445288b1115246f400c88b703ce46f404682ab116615bc2e885e711da412c0f342ab891a22da051c527014622bc2968c5b1161028e2938a2b061a2ee4453800b014622dc04680190aea22a420f83c883cf22a445b88b5058e0aac005808d03ce447c4598575181e0e04117884311550aae45782ad116622d42b782aa855b22bc16982ad0bea0d0412f42ad8c3222bc16382ad0eba1ccc4588721021621b2169c0ab11690b1e45a8125058e22bc294853511621c0445242c7801622d445c81bd10a200844488e6d11050ab645b8bfb11690aae41f8882851300842fd428585663e1213ec4c705ea07142968d3c83cf0a242b7827d03ce0a14436428984fa1d1c14485530e66177409282ad04fa079c436428984fa079c2fb85cd094e1854142879110f612c400c8676850b0fd4457427d8bba154c0928d6483cf17343a385710bba154c09285f70c2a0a140b6875b1fda1e7413e87150cee229c1ed829d096222c40f388ae850b22442a98571024a129c30a88e1003217642a980111ba609f62b886630b9a46444554263854e082202dc86d04c6112c02d84bd090a215c37891ee84c7175426f82b918aa022477b80170e8a01720e5c1c504f21bf40e586c284ab15bc4e0424b8e66071458f423f8aee112c25e83fb090a42aa018c5e11fba1d943718d05223e12344de85810afe46bc25a40038062000a11bc61b0ab508c61818338845f17844d8422d8ae61aaa114cd0d119904a623f8b70802727740094097a13e186c39b8619015a00ac1f280a9012e05ac01d91c7025216f4489420b8c2a0faa0eac5e50879072602681d4835315bc156416d80422fea093c0a3177103a62788d9a81932b3c3a6805e816705b402f408d816602340648a8d01d22a1c093854114c1049e04680c9151a03a454390e1061a2a3c1f38019045903a607489fb134214dc24b40c9811a03a44628127150d023654480e91342023406488ac81d302cc0748c8d150d03a60748a3f04ba02cc0748a3f007a2a3401089a104e22502074c9a1041603a45468a6f039222b40dd81c5150d03a64d0802103522a1c138822f12821d7439986bd045206f413985a701d106a60d4820b003229848708a8f061a08b62808a6e835300841058019134208b44a08271150e06a457b8a8e845b008454485df0bf61d7435e8733134208a40de82730b4e) (ReplayFast.packedGroup 6 0x846e985b30b62256c40741278eba1d1c06d87fb1752125440240db8e3601a403680db0fd503762eb875d0e3601a403680dc821b1ed438d86bd0d6601a4036806700d606f411082730c4215c42d4880508da47d41ca87f081bb203c005808d08d6374c3f840db97361fc2009c0130fd5019602a85fe806f202410180650fc600dc06d808d0f6a17cc033806b02c61f040c281c1112e0b7a01bc03700d201b40338953059e1f8c40787d3057e3b6406e8e24806f043424282c701b61f8c3da808d101e036c109810d05da1e9c01b86d7204e1e6a01bc5f3006e1754034806d00ce1acc38d846b0fe211bc0db9065024e1fea109c80f0fc60434176806900d6023410982cf0fa60afc766421380d201ac2f98163030a105c764410d80d6043410982cd00ce387c66680dc84271fbc407820f891a0232086c2cd01b61754033911b0cce00dc6ee820f042608dc052813308e606dc2f985f1021a1ffc17382b505ee0bfc70d85071c450bfe315880e85ef38a47178e09082a205a173c0db22360372107c563059a036c01b8d03041e00a45588b6720dd0b3606d82cd15aa0b3406d806900ce158c17388c11c250b9e166856301b601a403382e711823842173c2cd0ac6036c046806900ce12bc68191712076382a166c06900d63b442ea87bf0f4e01a40358ecf011a12bc1518ec881bb17548f440db8112036c033806d17ba312206dc08901b6019c0358bd11891036e16687cf0112019c61880db0be617c416787ff0cbe0b9c15a8b2f05ed036e3e78c310baa0bfc5f282e701b6037411b861917610b9e16687cf011201a40338e131c2a0b9c70742ff8f9e2d7c6c142f785ee1fbc03382e71c5e105470442f780ce389c7118e07082a20ec422848b106d0b9e31587ef10b2121c42642cd8f9e126a07fc14f06ea05c4098406581fe019215ace1d1c66141c71642379b0637ec837406580da019c03580650f4e446c5e88cc7027216f42604065846e113c03284c319a22fa40cb854f081d08de11b82b520890b1e3f187d3219e203a15ac79b056a1fbc21787e6856b19943f387ef00d2019c3ff833f1c56050476e423788961fac3e0879b0f6a002c033806b01ca2afc3fd420390120adc15a80ff80da01ac5af8c490c361e9c10180ff1bf608da15ad04500d61e9c88d820285570614616429d89620062117c42920ee12343ad870f223e2a9c12184e3045e3fac19d8386852b02ac0108271135627342ee85fb0eb63fb43ae87470ae6184c467881f052a023423e80850f86267c4d280af07b60a744d3407f815201fa14ac0190ae60a5416691a313560a5600c85730bee0a540028860852b184c00c8573060e30f414a8860839b21fc4974113a18e074a017cd0b005d020e08980828347188c36282790382252206fc4c70a5a224a04fcc01180618a203cd05105560ad40e681a301be01e444182b7058e066461a809f1a621f5c6a389b912290ad6155807911060bfc04641a3855601e444181a3011a10ac4448e170d9a126c69c41a391120ad482281a3097a130c5f484a505ce0eec01d4079a06e01e20e6c3c10f8e12fa06fc2ab20a217545cb918d1ffe194c2bc84110c7901e606f81a300f20bc463d4079814601e40e690510556037c15b80d705ee039453082ff88560bfa17bc1cf05ea38d206fc0790346073406f82f705ea16bc31c42f78baa400c0448ef705e2198217ac1c11029073617b854d1195037e6518b9707ea1b3a03cc0792002101a03cd05105560adc06b82f5039a2c0c07083030bde099c17f8079114a005452980f9085615e45758e1701be24e203cc42f084e23e403c88fc86072c0c155905105fe0c0c21787c8860722942158a0a85ff194c31c42f7856e194c69842f59a62170441a42ef8876104a169c52d12d10aae31c82ab0b6e40e2163c199237102de05b801f13a502de0e280b6855718e43298a4d0c7a0d5c32142558d9e328a0eacf2b03e6371a0d1c60d0b6e18e20c3c23d0fbd042608483e4816f07044b74055816e061c0d1864700aa42520d1c0b703460b4a05bc0b7105a0bd422181a3873a061a05bc56f0c2a02dc0d189c109c1068e2b78187016e049457b89d5061a263c2184187830e02dc09288d911be185c0d182990ade1fb437d41a38bee002c0d14187883a0b1c09282ff083a17dc43a8597030e0bbc14c41878c2a095405bc41d0556049405b82f705fe165c2fb8875206e00440c381d514b90bfe20e83db18be318441a830d05ea10c4403842485ef02dc20e82c791be20b463082f4830f107421c8423149a0bbc0c383e70531061e1f3812511be0fbc1f683e715ae311444a40b7858e02dc1558125073a0bd42228187061a3bdc441827110e1061e15580b7058e0e7417a8445085a18840c3808511d50bd657988a4858f02dc20e82ab073a0b1c41940b7816e10742fb829910ea0bbe1938378816f237c09280b707da11fc5998cb0816f0aac20e80b701120c2205bc0b712be2c342ee904e816f0aac20e85e1016e0c3427b42d7885a2cfa169c00b106507560b6875b1fda1d8c35882ab0846107409281d508e22992155c019011a10742fb847d087e10a45268c6111e908fe18884128467188c3a886c510d105ee07284c482ef269c0928e928147028c45b812d02ee079c0b185f10c0217cc30288b111220234454848d03c2)) (q (ReplayFast.packedGroup 6 0x175406a917b01aa081404985d50bb233b409281b102070664481811681ab03541028093020633b43f281248207035410285d5055e008463e81030baa0abc2eb8291020e32dc3678c9b03e62ed206ac20518a6063c0ba85d5055e008463e86270bb203548b38173020730e40ae80a281ab1754157802118fa175c367812f0206035464d8c3902ba00320bac0a7014a189c67682f3004205f44b98174840b0814629818f040a175405185d7000e073c08081ed1716062e62e85d5055e189c2ec818b02e6040c8b342058baa175c1028261800e07b2102c0070baa175c2ec81cf020207a417884890e8216541028455192d024e1308092849b062c08d873517f1024e05e8093014617541598c6507e2046c0248735094106c662987e482eb189c2d982f302fa05d467484770bae17543c3418b8bae176408d811517da095460b40498092307a0aec115176904062eb85d5039e040206fc5d7128607044d14049972a0454632403781120e4418c83a0802b0054024803700f22934452844b14b617547ff82b70332374c5258a4f04c6124438889f2806f00dc4cc80490be200542a187df1496199445280e5149a0f4420e80df0696062c23f830d00921754527861b20be1654801886480c717541318ffe802b26640318015009205741268aaf054e06c430d82810b0906c600a824d02ba2abc83181b0849b05740318049049a3a6451b424d8a8601220aec01514aa012402780df0092294c2a18161114a09340ae856f14ad05760468a4d0ba6057452d424d811a06c4310824d20661b64813424d811a11f40d883db149d037e02481bd049a037a13ec56f0e0d08862b987d4836300dc7dc804880c7012403180790baa114c6e9906306c61d5206fc1c514a5018e0248063006f295400ac0150092013c529852d006e26643c58a56802b012430c8c490362294c1108915006e005406f42758b5e418a110c049009e00dc00a8a530a5a0ab449c41b1809e012201bc037009206c41108a8508fe11f456c8aef089602245af83088443186c62480488363088401b895d137e09ec0d84221806e08845064037933209d43108049009e294c49c80370e623fb434e80490c4217546248ab70c36295c527845f1d6509d61108999036301240278a530e421cec36281c3043209e40e789f304ea28dc15381b084eb14b40d98afd02362292110c0490442013c52942218c4209f44cc4187830e183a02fc9dd18320882024c05f14a6296402480aa806310a4018404994b2017c024423b87a6122c233833c8093294c02488a4837302ac0dc423796d219da0dcc01905f1013e0dc804e82bb184c8af404f82ba013c11b8078835b0064445404f809e0fd42a481ad0f1219d20d6c04f07ea1e242a4804f0be60fd40d68ab104762e5c08386ff054908ee1fa8eb504e9013e2a4823b009e409211dc54900160c9c198823a84eb152461f910084430cdc11042718c2e23da11dc2a9229908de005845284531afc2d4893284430cc48a0421f90ce24ea10ac2130eba00842e6867715ee2532109c0210bfe0a242ef85e117f601545a087010861080e0db8a6283c324e4188891109be205417780a2836f25b44cd40b18c420b7c16d822302b602c2009c013109d00c60098030806b004c01a41ab80261d82029c01300a505b6009885c8257004c31b4091802618ca024c049038a2662024c1b7004204ac13880490bb20244610412b8092176401089bf02da1d740d58c21042a0214101404983c2137c010812b137e26cc14185dd1a56269c1098873136e012428f4213937e05b43ae873300420a0c4d9801501c2016448a857309da0fcc42d412b804204ac0b6875d21ba0394525412b95b204ac072910883c300840de81e1042606ac3ae828c842707840de80210c32084c83082030121085615c8914842707840de802102ce0a343ae8203122a255c07290dc840709c42b989ba83c306f426f81b70682073a0dbc02103561d7410141ab8e663a4c52b41638dde2ee40aa4159848e0a6a093c00b0aa1043603c8ca881bb10ec11f40db889601e2036c42f08822ca2035c2790c421b04350803680d3078429981ab038a2322033c0e504e901963a78ca2806f14b47474013806e004c3ae8127101e004c3ae81b7006d004e3e080db0d660194033806b00261ed43c787fb099e0434608401381b6019400981bd00d21fec19883b080d3036c0e28013806e0f9c38d86bd0e660194034806d04f209cc72b80e10b4e16a42ce87d3002600843fd84e91fee0c34310815908da1fc206dc0dd01b6012403240dd82c603743da81bd0d66019c035821e82c71fec359806720ca1ed206ec065099e08a2032c0dd006e04944028065175103764028037024a0374032c7490ebe019206ec03701ba0b6400881630ffe084c2cc85a705121d7435e87fb1d3a06f413987c08427058c3ff806d00d6157c2ba87fb006e037416c80110a7a0d720b1c06d00d6132c684855d10be15c41fa87ba81bb1f8c06e803702c6049c004416382c61fea0dbcbfb0a4e049410a85310ffd058e005816301ba06dc01b8069109a21645d18844836f00dc2ee816d036d080e0108064836f00dc2fd8bcb0a4e049410a87fe82c7186c3f180370476058c00487fa82c7037401b812782da203a06ec7e30eba037409387fb006e00243a38ba9100a) (q (ReplayFast.packedGroup 6 0x220c03480150a2e022c4c880150a2e014c3ad8fed012632b43d48181030a121404cc4c10119024e03480150a2e26bc045c0530eb61b1c3ae86bd011602640498a150a4628e204cc0530ece1b7444e91c3117d024e029875d0d7a36e44fe408b946624142aa8b2080d3002400a842500d2002454b4069809200245f58069003e1d6c38785f714e22b9c0f34069801227f2029cbeb0115012630d803d80063ffa00fc093009e014c00f8ac3003e014c45e803d002a01840248a07012626b41548069222a2b12031c0f50029014e01e809300f2012431c82090c0e123c0298bf3227a0422029c093009e012401e80150d5a14e42e18287144d01260498063009100f604c8093007a113c81a803d0126113c03c900d055100f64cf8093009201e4226803d14fa2a143098053144a2264508822104ba24aa029c093009201e42268a7d150a184c02988e516522c04110825d12d5014e10785e90032024c03c841d00a6298447980f9019d014e52f902f0145012600f8a3c807b007c0498049007a22f2024ca85003e014c0568049091a2b02056c01f015a024a029c01f0126014c056c03d1571014e542801f0126012456089ad00a606fc51c40538856179c13d848112ee20bc06780e50e0a03dc6348729048612dc3d782c3030606740294049807a024a00fc99f009202f405180ad030a007c54285d3012615cc06e82df0dae200c29c80c881bb129c309801922b902f600f80a3009202b40c28afd14fd02b6024808d017a007c0e380a3012602b48de801501ba297a056c0bd0126007c0e38573014603cc056844f002a03748b98b10815b028c542801f038e024c05e80f3015a040406e8015201a153c8dc87dd02bd04063908b1081e71cec36288dd04f102f6049801f038e15cc26f8219150a112c05680bd037e073c14b8014817b024c2258665021a28a42dd84c70c761014070830d22de09e2056c0bd1e1101b61f380e50359007e536801f150a02b424d893f091a024c32d8c48803f007c0568b29013202b45a381c5015a028c0dd8093089a005404c80ad168e24fc29c8c490412181c247401f815a24fc04c80a30126007c5a38b2901e617cc0e281bb01262eb4624801500da194a079c0ad003e2ca404c8b47150a028c51280f9038a0f6200fca85015a126c16c893f0572028c00f80f314360ecc070808902a503ce15c80930856123469c9044803f2a14056849b0146024c2f9804901e640e400a914f00c2007c5878df881e724fc04980a30be60ae48228bad0ca6037e2208014815b02b44b58a85015a037c49582bf04ce024c05182771a3e112c36487a512c1037e04c80ad0146024c2f989791e62073c00a80610956024c43b801f1b42112c4b040ad815a028c024801501260ae482285390412123c3038653085e29b2056c093201a000c16c900307160b3c05640c98cd2005204cc04f012501260248093950a024c54180990022032446d8a7c81932a0c0558099950603cc06f80c901e615c4541821501321fcc14e8a7c81e724fc07983f514f903ce49f80c91506084c3ae87470e6600842ee81a88193032449f8a831502236c53e80df860e267a064c0031692400a049c003056e30840498a8301920024109875d0e8e1ccc0108a850bba06a4540409380062a0c0648009150a0adc61082130eba1ccc01084df09563a4c04981768193032453e40d58006215205ec2bf0d761af47f686d70ee61ea204fc311002902660058a7c812725ec1838b508093013c53e404180ce1ca200fc1c5047d001e0e181fe8007012400f80030bae17542ec8007039e2e2c0f691cf08ae2eaa00fc5d70432073c10c801f0092010400185d70baa164c2a88527002a16c42d685d916ea2e9c5c58bbb03da0eb40828b950a4a2e84123805706ae45c46678bab05ca2e142288b99017226f4253824302d901260248003002a17542ec8d1506be115c6964049800600542ea85d906b60dbc22b8d188083000c00a8b89000600542eb85d50082058c09281ed224e324200fc0490432007c02082450006175c2ea85d90126333c261801916322dcc64b821d10b607b2049c101000600542ec8c8519ca10e43d182828093000c5c640418006175c2d885ad0baa149c0aa8c5b0422148200fc003003e0054020835b1992086c64840419722086c5c5401f9916086c661400389fa007c0498041017a175462982b307e2066c2c98cef00062f4c46181e903e6000412380072075000e2ea82b3069a0264672804900050266253834d06ee12ec1dc8ce10132335a024c6270232047c60f9187013d01062ea85d905e2040a00fc0d50092007c5c580a318ba062c126401f812617542eb82610baa035402482af04261d6c387875d0e361c1415985d901460b9416c85d70b5a16d431385b301be1bec08b81050bba05740e1801f09ae0f44020808d11fe1ddc82f8485083611a4079812f123505762ee82130eb61c3c3ae871b0e0a0b642eb85ad0b6a189c2ec85b313a6271c1e88041011a23fc3bb905f090a106c23480f313b604be152824705d5037e2ec85d7038a0a6406f811795a231ec63b8bab022e045461940498bae012464280070019035631385d911861c72024c04901a9045e31385d90df2093a024cb9518ca189c2ec8049023605cc127809e81ab31943138b950092046c39a809e8127) (ReplayFast.packedGroup 6 0x24008870100a5015600885f504be0d040084049993e0042009c02300bd00460238011002602ac08585f71a89004e0048013003e004412e8943012e073c4d1812b038209d453140138022084c30d810b01f20adc03d4011802617dc5ed801080270234009806904261d9c36e8049001209745209027115d004e024800900260234011808900b209741d180e100220c34109875d0e0a0ff45314013811a012405e804504261d94371875b1fda1d8c35381bd069a01540928009018a20646168baf174a04640ad80b90ff2004a062c009152d02f612e8010809300242e680bd0032012400882130eba025c11b4049817a00640048049018a025c10a40c580122da40928097037102f600480bd0046014a05ec0090b9a084c3af808d0156206c00f809704e102ae109807b801201ec04bca930ae2250a03dc75d00122da409285cd0cee01760048943134600240638a40808f0fd452483ca806f07940154009808e30ac03d800914ea02ac10980c50eb9002601b8015008e002430a856f1cfd002602380ab04261d740eb80ab04261d743828037002a33c4004807b008e00840708a67038a308c1868b2680130024055802104261d74023807b0572022404b805d074600a4186864b037a2c9a04bc0e103ad01ee30c810b001100de0048023008e02ac109875d057202243b386dd0bee079c01b80bd21ba03840728c7b02a2025c0c0807b05be28e205ec1c5008d00de02380ab04261d7400485f703ce008c15c8ffb0e8e1c14399802114d6165c0728bcf0e2606a400f8aa1065200dc1ca8689041a07da023c00902ce02ac01082130eba1ccc4d38bc3061a05dc0de87470ade00242648200801302f4023800904261d740108127100603544d34127817a251c06a80468203012400f40bd808e0024109875d0e66008426f8e93020a011c004802104261d74399884b0202007c0238009042615bc3af85cd017a011c004802104261d743998e9317860c344be82b7047200b408085530eee0e6c1fd825b20260eec2de8577029a1b840b28da88203012402340af8b820402043c475003d02161ba801e808f011c043812d010e021402387230156084c3ad802102621d1c39985cd0cee252c4a387b3122224ec2ee8bc31d26082c186830f062609ac0d0839a810f04c405580211006011c399884b134d021602380ab004204c439985f7010a008c00a8087052a200c4d38bc3061a049c1c240878046005404280470156084c3ad8fed004204c4399812f025a02bc094830d07460e6c04381470292130415e9012825f021402380ab04261d6c7f6875f026217340968129017a007a096c56f128d04a61ed87230e8e173433b894b128e0c844a240af97862632023c047052a252c02381310e361c14057802300320a54046893b086a08ec00f9029061a087a057c047052a154c0558021002a02343db81e1127602bc00f822f1279011e05584db02520054010813109be04bc2b9880313562bdc09681b7008e11fc00f412d89fa26ac109875b0e1e008404280af025a269400f84451fd62672097c4fd002a084c3ad870f0042252c0f0893b010a02bc4368945003e11147f5893c825302ac098871b0e0a17dc011812f083a04f42608485029e050c24c801f02ba0cf48ad812882bb02ac01081b6829f35e4162414389fa1f94418886a827b13f430c802d0322065c0a384bb0fca23441d1412f89fa208418d881d0e02130c25e8be9032e04bc48790870e060acc68181dd09fd04c63ae8213015504be75a868c8257117423f8214823b18643258693029d046612081fa822f144428a802a821b24944ca82c913d5042611283790029013602680171045040e09586e8808b007c30d810a8007000c02241018006197207ec00307d103e60018c5481ef000c10b40f580060dca079c003072d03be00188d281bb000c16540d180060a4a067c0030545032600189f8815b000c068409380061912045c003036901ee0018b7e80df000c0d7402d800618a2015c0030b9500962e78bc080472c0c192898f0312008c012801b093601ec0ca806e804b008c015802d004a006c18e90470952052403d86f120c101be167809280570c7404480ef01da01bc128808b004605240a1813d00360c9407e802a81270ac40f88f788057418424d817f00560ac400880928117006c011849b059e418c32d82c10156064c021c12309a100ae157811c80470b4400d80231036004415880fb059e05e4751401b864a3bdc00d40278006308200dc003064a006c5768c23063a411c1c69029073a0f6c30d813d0ed204c412b80a509e5006e056839d16060c7464681cf0036050c064401b800602b418e904700361414053806f064a022c0218b03081216ec2e0802705c6426c14f4027856607ba00dc2bd063a050c00d802b004e00b458180ad073a09940e880c98192000c24d86df21350326104814920c102f6138808c815b02f40ca831d0192000c19280ad081103262e280c90ace0c9482f8864819302f400183250812347430c86672136197205ec31d000602b60a48c208087172440e80430811024e1608cea81171cd408383df081101a6055805380d2290400a805313fa022c4f4898b05ae0704736408b93fa014c4a189a3057e099c13f405380a601a41e7405380d2005428b808b13d201a400a85170116)))) (q (q (ReplayFast.packedGroup 6 0x2c002802300be004c004856f099200542e78005017a0174063808d025e0544018801122820c3478e84eb1cc6428a018c2710dd6138a005c0050046002c01882b300c500c60028333001200d402e8573018e002c011803100ee0e6401b84c3046240cc35a8222806f06440679087007500c60028009006a01740638023014602f40ae80310016005401b828503020ccc2b98023046240cc36c82de806f0e7c26184c1080600fc0a54035802a18f40854031801602e200ac0150572001400582b31261005605a800900ba02ac05e804702b6049c00a80050b8a0044018877f02ee200a00ac0b5001201740e380ab000a00dc05e804702b6049c02985731c7a40cc00a8781006200d201bc00b0172016409583d8806b050c2fa80ef00560c7c0a3830a8063002c05c80bd038e124439590170aea01642fa851b0a4a149c0ec88030d4a07ea00ac005001201742b980b5038e40cc3c08e3d01f602ac02380bd006a028c0ae84a70062056c093801500a6015c1f385bf0b8e16e426a82fd006e017c05f830d1e3a437c3de80f704d2038c398809109061cac77c85750a22165201ac00901f602d4005805d0ae6071c05c80ab008e00c400280bd02b6049c029808d025e405c02c847d0286004404984590b3d00c633781730341002e12e8031001600d2024c2dd1f2100c6052800504ba012448681250012008c0588031011902c60bb8e728063001423e8030814b035402f4087802205344f6814d00a9012612e8087009233fc09e8004810f012400580050802067a02ac011010d012612e81cf024a011c051855102aa01846d2404780460012013c0a520a5001602a800501ea02c2002c04701f6006417d8133009202cc04686790daa001401383d30916119c4ac40278202009a058c2fb0266011c00c80fb016219e4368808d0166009c15b80a3104e03e2058c04701f6006417d802704ba04cc09640478016009c12e8035839e049415b8046804f02d405c80b10032009c17d813301f6015404680ab0cee05ec3bf80348163015405a800b0012009c09980b10d821a8405580e700ba071c3e2822d0f7a017c2938c5b024d03d607280a2816302e40058009004e04cc05580e700ba071c05882730e76312a073c00b0c2600240b3810b00be050c264847f038a1d42058c6b90dba002c3098009094e071c75f81a101ca039c05840278172015405a85db061a0bec0998157024604a400481cf01460acc0728e51004e017c07a805c804f258c0134129801604a20abc0fb0e0e120433b877f015600d601a80bc824706f4092812309f100d688180348267055c004857300ba055c004856f026501a603482dd1f9506fe2978d91032a363a0d3c1a7138a063c7c38ed308ca3e0203dc07b02fe06646e1407b80f637220ddc1bb1b7a063c7be41bb833606246df41b9829a0e6a0dbcd611cfa05fc73841b59bda11946fa41b182be36fa0d7c6dd204d01d603a814e835b2de419741a7834e3e2a098c4c702620ab20d5cdff0f3e36120d4c1a91e1a3c4c0bf8d90835306a40c781991b2d06a66c781831e21026e0c181990135069e7c884651da9068e31e81990c8506862e78232830f004420340db81b6061a062c137010901ee0c78f9280d30314034848700f506761a68344802b0cec00a419b869e00520ccc359002906561ab801483270d5400a418f86b600520c5c35f002906261b3801483070dc400a417f86c200520bec36900290186030801482f314cc00a41778a7200520bac365002905ce1a9801482db0dac00a4165887600520b1c3510029057e1b7801482bb10bc00a415b867e00520a8c4270029007e23b801e829f11ec00f414d872a007a0a3c391003d050e30d801e823b0ae408e413d809e12c201ac481006904ce0b3805e81f303e400f41318c422aca08ccefd0c0e3c3a089ca39004a245a074c1cf002a264c38c800d01d103fe037811281ef099c02c40f5838e15bc86f8ebf061a1b041d1846300ee088a066c2090215004e00982b91fe20974004870b026203d406680ab011a04f405e40f58046005404482b900be02ac04680bd084e03d4394877f16fa04642fa8143003e186c1ed8c2901fe024c07b8e3d228204cc2a3868882870aac05140f58046005404482b90ade1854399867708fa007c30d83db185203fc71e9141103a04cc18680f5178614ac093413da19a18c2098c25d017100260048a94825f002457f412d8012068a095c00902f104a60048a8c824f002454d4125801207b208cc0090ad503ee0048bd8819b002407d40c780121f6a062c00921f502f60048a768173002452340b5801226a2059c009139502ae0048aa280f700245a2406980122d9202fc009153d0176004894880b300245014055801229a2029c0091015012600489ee808f16bc01640319036007a010cd77003d00461ed801e801300240b380108013011c024800915220084018804700122f2c3ae84b9134500860238021001227f2018c0470012250a010c0110bee236c004801101aa014c10987670dba1d6c38787630d4e008402489a312862a5c5208a910ff20174101914903820b7c16d902303be056c0ff80b514e2108c01881ab09260332018c2130eca00840d3803080a7004406a80110bee02cc01080230bee01242a88015039e0acc7968dc900c20032024c0550092) (ReplayFast.packedGroup 6 0x3d45c740018122020c079814d0106020422980f30412007c000802904da092403183ff01f9007e0408453008e137c04a802700c6264c1ff801f0df202ea00fc08109be018c12c80e880030824019804709be07ac00f81d3007200040dd40398106007c040845300721be48c5808500c608ac0d3401f8102114c19980628003020402384df1326020c057800100b21c640a880790202049c00f4047802a020c079814d1522011c474890511f2056c2468cdb1f0e0204229808301e60b74013801101fa03fc6df909d0001011e5488073008e01ea039c08108a6020c079807305ba009c0a1801101fa040448f40738102114c548808301e610740698047166a02f40bc8061030a050c0088085031203fc0b58d9b024a01cc05b404782b6011a069c0611b8d02ee01981bb0296007c1cc81a6815b005c03140ab80e2063c0c18fc11fa2119476f40838122020a043c82f035e1c32041c209002a042c0e786ad12ea0374041408181560202041c0010d5e020c09a4081806602040d88f84810306540c78dc480b3051414d400b898612f400586db10560e7a002c5270226057c0c78004806300c4025c04b1bce06546fc404b82be063c7e54049890e0232017cf3b03163cd2015c28b022d007604080588037021c08480b5009600cc00d816f0092021c07b864301a60074015830509fa4184076810b029204fc078839f025604a425187688057006c019816f0092021c07b80b50c86007406980b3009602b4015826d0f620c7c025802f02920e7a043c049016a006c01980d7010244cc02c4049803602d405d80488103020404340bb8066035c32180150216264c2ca83a30176055a02ccdd91f7605fc7d74049803602d4019864300920144261404982de042407b801d8e8a13bc02c401b8046006c05a801d002a09546cf8037009104660198f3f01ae3cea061c1690019006e05a80c3003603ac01f86ac818700cc05980330232190c14580c28233091c8bb81ea800b04640024113837e001201ec03d022505a601e816881b7036c00241898a5e00120bac03d12a9025601e8094805f00f40174153807a054a0b9c18d000905860b0800482df00f411e416d807a05ba0abc03d10c905563a5800482a30694002414da00a00120a3c03d108d051601e91d882834034002413d9616001206cc0d9000904d601e81e282671f7c002412f8a060012096c03d207504ae01e8eb4825300f45584127807a3742092c03d0d0d048e7988004822b46f4002410fa0960012080c03d20a903ee81c800481f3113c00240f78c120012079c5f3000903be2f8800481d7113400240e7807a2b1a071c03d1471037601e82ce81af181c00240d5807a21ba067c03d1595032601e8acc818f112c00240c1807a265a05fc03d1481019601e8936809f00f4521401d801e042c002803d017e00dc05a8ab11d6a013c1be841d089e113439a84a31c7e006403280c10196012447c8a6111ce21e4649857300390306002803d089e113471f80650092030205fc03d00660aa401b800f016a00cc14580bf0187030c06980f31e15030e01b837a81833a5408a8ee8817f001412380dd03d6034c8bb844d06fd02d600280b50a9e001473e80bf009e35840fc81cf1ca902fe606810a817b2cfc2458b34816b001405a8e7d044e39c40c58d60816b149c0db40b3807a0aa2058c0050286013c6248964811f00f4147407b807a28ea016c13f0059012602490b71ecd01260fa90ae8073001401e826f005217cc0f582a120ae4772019c005006600e401e80b108c22f8a019c0331f1e3e0c0c58dc2806700cc7c1806319c601ec085800501620724793804f001900ce002844b07ce02cc73380b11b8600cc02480b51daa030c0758671026a023c6508ea6811f00f404780950d0e0d2205acce3027600b2024c0051b863bfc0598e670066112c1f380b1016a3b5406180eb0ce204d402482d4816b02cc1f380b519c602e60a0802c816b3bfc73380b11c42052c37c80c11d4d01260588043009102ce6718f8300f6018c5fa8993000a180427780ac8163370c03080051b8600e40598eff01620f0433f40b3823611e48888e6681630014671911108f23bfc0a29044814b001408c8527014a2352055d0350009029e483815d14e50296030852e81433c8c6cd81891e4d01fe04f81ca80e306ac038819900fd01c60388de680f30b7402181d480e337842328d7e807b001403c8071007901d60bb8d5880e301d403840939aae063c7324071800a3a6403486250b6e182c06b814300f2113c16e80710cb615e402182f10afa043c2568da9012600ec886849e812718942ab80a70d3e0322037cb9700de0c8a048d115000902060b681731bc501de03b818302ea020203bc0771bbe066c6f440879f8e064c6fb40818332375a03fc1b51b0101de0c4818f1f6901c600282b700f2411403880758c0e0822038c005056e411403c844d00d3068c247405f838a0d2a02ec0e500ce020202cc0ad23c5010e02191e71201010e248804280a7150c002404780c236fa021c48b11cd00fe3328004806f153c0024035890e122c4eb40319f8a3f4c0c58df4802b013c002401380e201d2004c06103fd001600280430011002e01d83bb07c9002605a80350012002c0028013010e162403f4013800a008c005801508b2028403440098156)) (q (ReplayFast.packedGroup 6 0x2d8400dc087167d003600082190bca003400d8a61030a009c39380b0804f107407d80de8037006c000801900ce1ca404682ab008900960518015007201e4004801d0002042c0a08179091e0244329801b14c500860d680448013000400e8007004200e40798015120a2c84067810501ca09e436086bd0d4e1b5c8138b61024605e40044021802a001c01080a301ca009400685e5004e1b5c3bf862d090a0b7c81381810131009e00386bd05ea09e2012c015003a02fa011c015017d0086000801d002a298a00ec001003a008400680070a5a0714011810b02ce299c1c9862f05760e0401d4023803a00840038613000214b4071893b015e028a010c01d000229aa00ec00701ea001c015801d038a0b4c010852d038a4374263861d1812002c13c830f06261aec36186d1004623c41e883f7083a03ec0798a0480471dfc39f85e5001a18b4285802500460f4463740258ba609ac1ea85aa803b001c010807900360072010c1c500d5007600e852d038a4374263802114323a4c186830f0626166c13c86c30da21db438983f707aa008c0dc8b4280471dfc39f800d0c5a142c28683b500ae076c081819c80431ce439d86d10d8a3e7200ec52d098e027c37e401b883a03ec0b24007800e00544d140178002020426080170e8a462c0394007800200840bb801d1106018400d8023122e272400387208047006c010888300c2027c488817700ea001e37280068037000401081770036266c04f89d50045006e000801b1335008601c8001004e184c010801d018205044418019011a00f40128921123200344bb40278002137c01081cf006e00740828925021a27ac2b98141098e14b400c8c9d1001008601b802101f21f82010c88300f203ec20e80210047059c4d340218002023400c85cf0c2a15bc013401d8002173c0608161007e20f44d3841d0ade007401081150032023444181850046009e0608c95006a0112011c001011a0064492869b1231008600e8177122200460298010803b014c26f82190386073c00e81771b4a0184441401d8002058441e80c1022a006404680251105006e23f8044802703540e381a08023123c085400b82ee01fa002c2290b42168c68b400180460004002802f01190016002800b012201440c3400b807203cc09980f7011e0212002c03901e6006c005813305ba0012005c00b002200e4009804d0122014420380490b8a0f7c0b88107074a05d41df83bb0eb233cc2b6801d1532028c030815d0ab100760ad800d1f9e3f240af8dea8017004400d80390026013400080f3011a031c09984bd17d2065c028852701b200741d28407015205d41df83bb0b8a0f743ac81d919e615b40058b6b0052242a005c0c70016029c48380610ab1002e18683d70bd6056c265850f0e7e1d0c39986d3178610640ae800b1209004600d8039002601340798a730022031c09984bd17d2014429380d9074a101c0ba83bf077617143ac81d919e615b453c811114e9006e0008485027a0232009c02f002300040464005800a018c7e281831bcd00167ec8dff031e3f42000c001012202042018069008e06a400884a7000a01dc00980b9073d004e16e805900e2046c02140118002024402380810806004437c8073014500462018f16800b00040488047007203cc0a180110026001402a80810042011403780cb01160b82002c0010122129c0408403008e00141768f16800b000404884a7002202744f640018002037c0514001807203cc07b8047012a00e402380010ca603cc07b8011030e038400d8005095e00c41dd802d029d0006329809b01e603dc25380110026061c20287fd01c2006c00284af009615ec01389ed23260c0440e82a50002024a04dc0f301ee025601f84a705ba0124018807b0916010c0c280a4808f129c0928207012a011c0188049091629e204ac4a7012202540348857025902160428137027604e40a94073813601cc0e6409b835221fc04d8756805f031c261400d97ee149c05980b5014200540e780ad1106003401780ab1b3a07640ad816303fa1a9412588e8805f073c048815f005d02b65fb80b3014202d400a81cf0122057405b80ad023e04840be818b1ca63ccc77380510e8902b65fb80b3015a02d4050801502ba02dc2ba84fb039e077405540b597ee00dc0598bf7012202d400a800d039e368479b8527031e046205ac0b317ee024400a81cf00c2368440a81c10386268a059c167015902be0d98afd023604c2056cbf7012215dc01b80a314ea00a6030815d005102ae6cc85071b3901060c2843700823652050c575021d00ae13d8038800300ac000409381a20002048c0d70001020e07d807981e600e2028c0510ca6190c0ca863c809304f40248030809b014c000804d012a01e4667408186f6007203cc04d024a05b477b880d0215013607780db025e005400e804d22f204b203bc0b500e701cc0cc81831ab901ce6b3818f1ced01363be810b0112013411a4063833205fc6fa405980e202ac7ec817f1f89011e0628186807302cc000403381f203ac530402982b6379200ec0010212035c03b801c8003020400080f900c600a4000808101f200544c98093006500a601480010106020407c801502aa033409480ad020d00a60708209021600a404182e902b204b2014c015039e000404080f90e32003407480a0803f) (q (ReplayFast.packedGroup 5 0x1074026803501460394002856f0ae600044c1400f8016001c0018009022a00640078901006a017c59e400f8016001c001800902c2045400c800f0022242c02f80268023002c00a800d0006173c0048115003218542b786770dae0044813802a8023000c30a80070ade1c1c051400f800e000c004816111e2008c5a1898504f9000e00a800b00120454003800d00062d84012801b1209000e00480a30006002c00a800d022a00640b9841d006a007c0184003801600540048173083a028c00381150032019c36b8003069629c2001c00b002a00340038009022a000c00781c1204e042c4bf40098026002400e8019014629cc0088021002a2d6c0088019002d008600a848d000e010400640138026002a00ec0091539004e07c80128007000c20e801280070054006800b003a028c00980f90032000c019802d003f123403e400380160054051801301f200640018021003e2cd2010c00b0146004c07c8019003e002c001801d0c26028c00980f9000e00240e2806d14e615bc0b08b388007002c051801301f2006400b800b002a03e400c80070012021c1a58b5b00ba000c061401d80160054051801301f200740678025167e2d840438006803b0054006800b002a173c051801301f2006400e8033004606140038009038a00a40268161170e361c01381cf0ade4554022401d8016028c00980f90032007459e801f830a0174003401d8016004c07c80190146005e02f80068027020c005c015000e002c009803f02c2107400e801f002e006405180e5012e001200bc00b00a6013400b80a2803f002c001c04d0572042c0448003023900760038013013e002c01f841d003a011419e87090d421c343628177038a220200ec013000e007407a809f007100760f080138026028c0308177000e06cc0e2800b00a6013400e82b900063692005c00b00120042005c009006e027c005890702ee007c02d887d004223ea00fc01f000d002e01b809f000e039400580450012001c4a2803982ee2e3a005c00701ca00dc23f800a806f0024548400180020e2201ac00114c10066000801880070004001403180022c12017c001161100b60008a5c80570004471402980022c8a013c001164900960008b2080470004586401d800224ea009c00114c500460008a64801b000400980bf02c20134008810f022a0e240a38157001a0c3482f4011800202fc00380e3013e05dc008801f00c9004605f81770022004e004804e801b000403d80370032004c0b0800c8027000400c80e30012039c064841f076d0036391800101c6001c0bd8012801300740118001000e002400e8079002a028c012800d1642) (ReplayFast.packedGroup 2 0x51800b002a0014000800d001e184c00185cf0012058408a801902e610740c2801f005e15bc88c400580160054000800d001e184c00380030012058408a801902e6107405187070042061407282210ade094c02289708003002c00380030012058408a801902e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34226 : (runProg 6 (evenMask 217) (s34226,get4 s34226 0) p34226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h68 h76 h78 h84 h88 h90 h93 h99 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s34226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4405 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,(R (R Z5427 u29 29) u93 93),Z1023,Z1023⟩,⟨Z2171,(R Z6130 u28 28),Z2171,Z2171⟩,⟨Z3105,(R Z6882 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4782 u76 76),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1358,(R (R Z5562 u29 29) u93 93),Z1358,Z1358⟩,⟨(R u62 Z2360 62),Z6348,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3433,Z7167,Z3433,Z3433⟩⟩,⟨⟨Z519,(R (R Z4888 u76 76) u127 127),Z519,Z519⟩,⟨(R u65 Z1692 65),(R Z5753 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,(R Z6602 u99 99),Z2625,Z2625⟩,⟨Z3696,(R Z7449 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z758,Z5293,Z758,Z758⟩,⟨Z1871,(R Z5964 u68 68),Z1871,Z1871⟩,⟨Z2843,(R (R Z6774 u68 68) u104 104),Z2843,Z2843⟩,⟨Z3883,(R (R Z7748 u28 28) u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4482,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1101 u30 30),(R Z5479 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2244,(R Z6196 u28 28),Z2244,Z2244⟩,⟨(R u62 Z3191 62),(R (R Z6996 u28 28) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4811 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,(R (R (R Z5583 u29 29) u93 93) u127 127),Z1391,Z1391⟩,⟨(R Z2451 u127 127),Z6400,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3505,Z7225,Z3505,Z3505⟩⟩,⟨⟨Z564,(R Z5203 u90 90),Z564,Z564⟩,⟨(R u102 Z1744 102),(R Z5778 u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2663 u99 99),(R Z6650 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3742,(R Z7522 u28 28),Z3742,Z3742⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z6002 u68 68) u99 99),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z2943 57),(R Z6802 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4010 u76 76),(R (R Z7777 u99 99) u104 104),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4614 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),(R (R Z5515 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2260,Z6240,Z2260,Z2260⟩,⟨Z3324,Z7050,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z389 1),(R Z4834 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1563,Z5625,Z1563,Z1563⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6464,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3568,(R Z7284 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5228 u29 29) u93 93),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1779,(R (R Z5810 u107 107) u127 127),Z1779,Z1779⟩,⟨Z2695,(R Z6716 u68 68),Z2695,Z2695⟩,⟨Z3789,Z7564,Z3789,Z3789⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5373 u90 90) u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6036,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2959 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4259 u29 29) u90 90) u93 93),(R Z7821 u99 99),(R (R (R Z4259 u29 29) u90 90) u93 93),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4702,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5544 u29 29) u93 93),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2299,Z6300,Z2299,Z2299⟩,⟨Z3378,Z7104,Z3378,Z3378⟩⟩,⟨⟨Z440,(R Z4866 u76 76),Z440,Z440⟩,⟨Z1633,(R Z5678 u107 107),Z1633,Z1633⟩,⟨Z2572,(R (R Z6550 u28 28) u104 104),Z2572,Z2572⟩,⟨Z3632,(R Z7390 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z719 7),Z5269,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R Z5842 u127 127),Z1828,Z1828⟩,⟨Z2761,(R (R Z6743 u68 68) u104 104),Z2761,Z2761⟩,⟨Z3861,(R Z7616 u99 99),Z3861,Z3861⟩⟩,⟨⟨(R u20 Z926 20),(R Z5398 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u121 Z2126 121),(R Z6084 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R (R Z6863 u68 68) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4415 u29 29) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1047 u29 29),(R Z5445 u107 107),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2187 u110 110),Z6148,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3118 u128 128),Z6916,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R Z1365 u28 28),(R (R Z5567 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2403,Z6368,Z2403,Z2403⟩,⟨Z3445,(R Z7195 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4899 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1704 65),(R Z5757 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2633,Z6614,Z2633,Z2633⟩,⟨Z3712,(R Z7461 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R Z780 u14 14),Z5301,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1895 u38 38),(R Z5972 u68 68),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 Z2854 120),(R Z6780 u68 68),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z3895 u76 76),(R (R Z7752 u28 28) u99 99),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1105 88),Z5483,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2248,(R Z6206 u99 99),Z2248,Z2248⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z7008,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5590,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2456,Z6416,Z2456,Z2456⟩,⟨Z3515,(R Z7253 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z621 u14 14),Z5209,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u102 Z1751 102),(R Z5789 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2668,Z6668,Z2668,Z2668⟩,⟨Z3759,(R Z7527 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),(R (R Z6012 u68 68) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R (R Z6811 u68 68) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4026 u76 76),(R Z7789 u104 104),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4644,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z5520 u29 29) u93 93) u127 127),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2279,(R Z6256 u28 28),Z2279,Z2279⟩,⟨Z3333,(R Z7075 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z401 1),(R Z4841 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1579 u29 29),Z5639,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2512 57),(R Z6474 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z7295,Z3574,Z3574⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5233 u29 29) u93 93),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1790,Z5818,Z1790,Z1790⟩,⟨(R u120 Z2703 120),(R (R Z6724 u68 68) u99 99),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3805,(R (R Z7590 u28 28) u99 99),Z3805,Z3805⟩⟩,⟨⟨Z897,(R Z5377 u90 90),Z897,Z897⟩,⟨(R (R Z2054 u38 38) u56 56),Z6048,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2963 121),(R (R Z6846 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4280 u90 90) u107 107),(R (R Z7826 u99 99) u104 104),(R (R Z4280 u90 90) u107 107),(R (R Z4280 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z5549 u29 29) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2318,Z6316,Z2318,Z2318⟩,⟨Z3385,(R Z7133 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4870 u76 76) u107 107),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u88 Z1640 88),Z5687,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2584,(R Z6558 u28 28),Z2584,Z2584⟩,⟨Z3644,(R Z7406 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z725 7),Z5275,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,(R Z5859 u127 127),Z1833,Z1833⟩,⟨(R Z2769 u118 118),(R Z6747 u68 68),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3866,Z7627,Z3866,Z3866⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5407 u90 90) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2140,Z6098,Z2140,Z2140⟩,⟨(R u57 Z3031 57),(R (R Z6867 u68 68) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4382 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4420 u29 29) u93 93) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1072,Z5465,Z1072,Z1072⟩,⟨Z2198,Z6168,Z2198,Z2198⟩,⟨Z3124,(R Z6927 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4799 u29 29) u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,(R (R Z5572 u29 29) u93 93),Z1375,Z1375⟩,⟨Z2413,(R Z6382 u104 104),Z2413,Z2413⟩,⟨Z3470,Z7200,Z3470,Z3470⟩⟩,⟨⟨Z548,(R (R (R Z5194 u29 29) u90 90) u93 93),Z548,Z548⟩,⟨Z1726,Z5763,Z1726,Z1726⟩,⟨Z2643,Z6628,Z2643,Z2643⟩,⟨Z3718,(R Z7472 u99 99),Z3718,Z3718⟩⟩,⟨⟨(R u78 Z788 78),(R Z5321 u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u102 Z1902 102),(R Z5982 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2877 u127 127),(R (R Z6788 u68 68) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z3984 u76 76),(R (R Z7760 u28 28) u104 104),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1116 88),Z5495,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2252,(R Z6216 u104 104),Z2252,Z2252⟩,⟨(R Z3234 u64 64),(R Z7029 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5596,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2469,Z6428,Z2469,Z2469⟩,⟨Z3524,(R Z7265 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z629 78),Z5218,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u102 Z1755 102),(R Z5794 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u20 Z2675 20),(R Z6680 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3775,(R Z7532 u99 99),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R Z5347 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R Z6020 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R Z6816 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4190 u90 90),(R Z7799 u99 99),(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4650,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5525 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2289 u107 107),Z6272,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3352,(R Z7085 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R Z4845 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5665,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6492,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z7340,Z3610,Z3610⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5242,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1820,Z5824,Z1820,Z1820⟩,⟨(R Z2716 u84 84),(R Z6733 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3824,(R Z7594 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5383 u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2086 57),Z6056,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6852 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4310 u90 90) u127 127),(R Z7830 u99 99),(R (R Z4310 u90 90) u127 127),(R (R Z4310 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4772 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1296,(R (R (R Z5553 u29 29) u93 93) u107 107),Z1296,Z1296⟩,⟨Z2336,Z6328,Z2336,Z2336⟩,⟨Z3412,(R (R Z7153 u99 99) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4875 u76 76) u107 107) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u88 Z1649 88),Z5693,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2602,(R Z6568 u28 28),Z2602,Z2602⟩,⟨Z3656,(R Z7413 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z740 71),(R Z5281 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1837,Z5930,Z1837,Z1837⟩,⟨(R u62 Z2781 62),(R Z6756 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3875,Z7682,Z3875,Z3875⟩⟩,⟨⟨Z969,(R (R Z5418 u29 29) u93 93),Z969,Z969⟩,⟨Z2151,Z6104,Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R Z6872 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4391 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5471,Z1076,Z1076⟩,⟨Z2210,Z6180,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4805 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R (R Z5577 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2431,Z6392,Z2431,Z2431⟩,⟨Z3475,Z7213,Z3475,Z3475⟩⟩,⟨⟨Z555,(R (R Z5199 u90 90) u107 107),Z555,Z555⟩,⟨(R u102 Z1739 102),Z5772,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2657,(R Z6638 u99 99),Z2657,Z2657⟩,⟨Z3733,(R Z7491 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u78 Z800 78),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u102 Z1957 102),(R Z5994 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2939 57),(R Z6793 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z3994 u29 29) u76 76) u93 93),(R Z7765 u28 28),(R (R (R Z3994 u29 29) u76 76) u93 93),(R (R (R Z3994 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4594 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R Z5511 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2256,Z6226,Z2256,Z2256⟩,⟨Z3320,(R Z7043 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z343 7),(R Z4828 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5617 u107 107),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2479 u64 64),Z6448,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3534,(R Z7274 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5223 u29 29) u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1762,(R Z5798 u107 107),Z1762,Z1762⟩,⟨(R u20 Z2682 20),Z6692,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3782,(R Z7550 u99 99),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z856 65),(R Z5357 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),(R Z6024 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6827 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4230,(R Z7809 u104 104),Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R Z5530 u29 29) u93 93),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6288,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3372,Z7093,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R Z4860 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,(R Z5671 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7364,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z710 7),(R Z5249 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1824,(R Z5837 u127 127),Z1824,Z1824⟩,⟨Z2735,(R Z6739 u68 68),Z2735,Z2735⟩,⟨Z3854,Z7603,Z3854,Z3854⟩⟩,⟨⟨Z917,(R Z5390 u90 90),Z917,Z917⟩,⟨(R u57 Z2099 57),(R Z6074 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6858 u68 68) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4330,(R Z7846 u104 104),Z4330,Z4330⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4777 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R (R Z5558 u29 29) u93 93) u107 107) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2345 u110 110),Z6336,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3422,(R Z7157 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z503,(R Z4883 u76 76),Z503,Z503⟩,⟨(R u1 Z1668 1),Z5700,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2612 u118 118),(R Z6584 u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3668,Z7420,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z748 71),Z5286,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R Z5957 u68 68),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨Z2837,(R Z6761 u68 68),Z2837,Z2837⟩,⟨Z3879,(R Z7738 u28 28),Z3879,Z3879⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z5423 u29 29) u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2160,Z6114,Z2160,Z2160⟩,⟨(R Z3092 u64 64),(R Z6878 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4397 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4406 u29 29) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1027,(R (R Z5429 u29 29) u93 93),Z1027,Z1027⟩,⟨Z2177,(R Z6132 u28 28),Z2177,Z2177⟩,⟨Z3106,(R Z6894 u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R (R Z4785 u29 29) u76 76) u90 90) u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1359,(R (R Z5564 u29 29) u93 93),Z1359,Z1359⟩,⟨(R (R Z2370 u14 14) u38 38),Z6356,(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨Z3439,Z7170,Z3439,Z3439⟩⟩,⟨⟨Z531,(R Z4889 u76 76),Z531,Z531⟩,⟨(R u65 Z1694 65),(R Z5754 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,(R Z6604 u99 99),Z2629,Z2629⟩,⟨Z3707,(R Z7450 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z776,Z5294,Z776,Z776⟩,⟨Z1888,(R Z5968 u68 68),Z1888,Z1888⟩,⟨(R Z2848 u56 56),(R Z6775 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3884,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4486,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5480 u107 107) u127 127),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2245,Z6200,Z2245,Z2245⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7002 u99 99),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4813 u29 29) u76 76) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1392,Z1392⟩,⟨(R (R Z2452 u107 107) u127 127),Z6404,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3508,(R Z7248 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R Z572 u28 28),(R Z5206 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1746,(R Z5782 u127 127),Z1746,Z1746⟩,⟨(R Z2664 u99 99),(R Z6652 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3754,(R Z7523 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R Z6004 u68 68) u99 99),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2944 57),(R Z6803 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7778 u99 99),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4618 u107 107) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R (R Z5516 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2261,Z6244,Z2261,Z2261⟩,⟨Z3325,Z7051,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z392 1),(R Z4836 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1574 u29 29),Z5626,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6466 u99 99),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3569,(R Z7285 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5229 u29 29) u93 93),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1782,(R (R Z5813 u107 107) u127 127),Z1782,Z1782⟩,⟨(R u120 Z2697 120),(R Z6717 u68 68),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3791,(R Z7568 u28 28),Z3791,Z3791⟩⟩,⟨⟨(R u20 Z877 20),(R Z5374 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2035,Z6040,Z2035,Z2035⟩,⟨(R u121 Z2960 121),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z4260 u29 29) u90 90) u93 93),(R (R Z7823 u99 99) u104 104),(R (R (R Z4260 u29 29) u90 90) u93 93),(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨Z163,(R Z4706 u127 127),Z163,Z163⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5545 u29 29) u93 93),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2308,Z6304,Z2308,Z2308⟩,⟨Z3380,Z7105,Z3380,Z3380⟩⟩,⟨⟨Z454,(R (R Z4867 u76 76) u127 127),Z454,Z454⟩,⟨(R u88 Z1634 88),(R (R Z5679 u107 107) u127 127),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2576,(R (R Z6552 u28 28) u104 104),Z2576,Z2576⟩,⟨Z3633,Z7392,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z720 7),Z5270,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z5846 u127 127),Z1829,Z1829⟩,⟨Z2764,(R Z6744 u68 68),Z2764,Z2764⟩,⟨Z3862,(R Z7623 u104 104),Z3862,Z3862⟩⟩,⟨⟨Z943,(R Z5401 u90 90),Z943,Z943⟩,⟨(R u121 Z2128 121),Z6090,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R (R (R Z6864 u68 68) u99 99) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4371 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4416 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1049 u29 29),Z5447,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2188 u110 110),(R Z6150 u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3119 u128 128),Z6917,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4792 u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1369,(R (R Z5568 u29 29) u93 93),Z1369,Z1369⟩,⟨Z2404,(R Z6374 u99 99),Z2404,Z2404⟩,⟨Z3446,(R Z7197 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4900 u76 76) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1706 u99 99),(R Z5759 u107 107),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2634,Z6616,Z2634,Z2634⟩,⟨Z3713,(R Z7463 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R Z782 u14 14),(R Z5302 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1897,(R Z5974 u68 68),Z1897,Z1897⟩,⟨(R u120 Z2855 120),(R (R Z6783 u28 28) u68 68),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3915,(R (R Z7754 u28 28) u104 104),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4510 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5487 u127 127),Z1108,Z1108⟩,⟨Z2249,(R Z6208 u99 99),Z2249,Z2249⟩,⟨Z3231,(R Z7018 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4818 u29 29) u76 76) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5591,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2458,Z6420,Z2458,Z2458⟩,⟨Z3517,(R Z7254 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z5214,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1752,(R Z5790 u107 107),Z1752,Z1752⟩,⟨Z2669,Z6672,Z2669,Z2669⟩,⟨Z3760,(R Z7528 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5339 u29 29) u90 90) u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),(R Z6014 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2948 57),(R (R Z6813 u68 68) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4030 u76 76),Z7791,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4646 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5522 u29 29) u93 93),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2280,Z6260,Z2280,Z2280⟩,⟨Z3337,(R Z7077 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z402 1),(R Z4842 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1585,(R Z5642 u127 127),Z1585,Z1585⟩,⟨(R u57 Z2518 57),(R Z6476 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7322 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z5234 u29 29) u93 93) u127 127),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1791,Z5821,Z1791,Z1791⟩,⟨(R u120 Z2704 120),(R Z6727 u68 68),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3806,(R Z7591 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z909,(R Z5380 u90 90),Z909,Z909⟩,⟨(R Z2055 u56 56),Z6050,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2964 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4290 u90 90),(R Z7827 u99 99),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4768 u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5550 u29 29) u93 93) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2319,Z6318,Z2319,Z2319⟩,⟨Z3386,(R Z7145 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4871 u76 76) u107 107),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u88 Z1643 88),Z5689,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2585,(R Z6560 u28 28),Z2585,Z2585⟩,⟨Z3645,Z7407,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z733 71),(R Z5277 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1834,(R Z5865 u127 127),Z1834,Z1834⟩,⟨(R Z2770 u118 118),(R Z6750 u68 68),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3868,Z7628,Z3868,Z3868⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5411 u90 90) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2141,Z6100,Z2141,Z2141⟩,⟨(R u57 Z3032 57),(R (R Z6868 u68 68) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4383 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4422,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1073 u93 93),Z5466,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2204,Z6172,Z2204,Z2204⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6929,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4801 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z5573 u29 29) u93 93),Z1376,Z1376⟩,⟨Z2418,(R Z6383 u104 104),Z2418,Z2418⟩,⟨Z3471,Z7202,Z3471,Z3471⟩⟩,⟨⟨Z550,(R Z5195 u90 90),Z550,Z550⟩,⟨Z1732,(R Z5767 u127 127),Z1732,Z1732⟩,⟨Z2646,(R Z6632 u99 99),Z2646,Z2646⟩,⟨Z3719,(R Z7481 u104 104),Z3719,Z3719⟩⟩,⟨⟨Z794,(R Z5322 u90 90),Z794,Z794⟩,⟨(R u102 Z1903 102),(R Z5984 u68 68),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 (R u88 Z2911 88) 120),(R Z6789 u68 68),(R u120 (R u88 Z2911 88) 120),(R u120 (R u88 Z2911 88) 120)⟩,⟨(R (R Z3986 u76 76) u90 90),(R (R Z7761 u28 28) u104 104),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4586 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,(R Z5498 u127 127),Z1119,Z1119⟩,⟨Z2253,Z6218,Z2253,Z2253⟩,⟨Z3317,Z7035,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4822 u29 29) u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5608 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2472,(R Z6432 u104 104),Z2472,Z2472⟩,⟨Z3528,(R Z7267 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z632 78),Z5220,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u102 Z1756 102),(R (R Z5795 u107 107) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u20 Z2676 20),(R Z6682 u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3776,(R Z7539 u99 99),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R Z5353 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R Z6021 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4197 u29 29) u93 93),(R Z7800 u99 99),(R (R Z4197 u29 29) u93 93),(R (R Z4197 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4654,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5526 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6276 u104 104),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3353,(R Z7088 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R Z4847 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5666,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6534 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,(R (R Z7355 u28 28) u99 99),Z3611,Z3611⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5243,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1821,(R Z5827 u127 127),Z1821,Z1821⟩,⟨Z2719,(R Z6734 u68 68),Z2719,Z2719⟩,⟨Z3830,(R Z7595 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5384 u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z6062 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6853 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4315 u29 29) u93 93),(R Z7843 u104 104),(R (R Z4315 u29 29) u93 93),(R (R Z4315 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5554 u29 29) u93 93) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2339,(R Z6330 u104 104),Z2339,Z2339⟩,⟨Z3413,(R Z7154 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z493,(R Z4876 u76 76),Z493,Z493⟩,⟨(R Z1655 u128 128),Z5696,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2607 u118 118),Z6572,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3658,(R Z7416 u99 99),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z742 71),(R Z5283 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1838,Z5939,Z1838,Z1838⟩,⟨(R u62 Z2790 62),(R (R Z6757 u68 68) u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3876,Z7684,Z3876,Z3876⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5419 u29 29) u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2154,Z6108,Z2154,Z2154⟩,⟨(R u121 Z3048 121),(R (R Z6874 u68 68) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4392 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4466 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5473 u107 107),Z1082,Z1082⟩,⟨Z2212,Z6184,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6962,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4806 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,(R (R Z5579 u29 29) u93 93),Z1388,Z1388⟩,⟨(R (R Z2448 u107 107) u127 127),Z6394,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3500,(R Z7217 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z557,(R Z5200 u90 90),Z557,Z557⟩,⟨Z1740,(R Z5773 u127 127),Z1740,Z1740⟩,⟨(R Z2660 u99 99),(R Z6644 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3735,(R Z7496 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5330 u29 29) u90 90) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5996 u68 68),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R (R Z3995 u29 29) u76 76) u93 93),(R Z7766 u28 28),(R (R (R Z3995 u29 29) u76 76) u93 93),(R (R (R Z3995 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4595 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2257,Z6228,Z2257,Z2257⟩,⟨Z3321,(R Z7046 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4829 u76 76) u107 107),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1553,(R Z5618 u107 107),Z1553,Z1553⟩,⟨Z2487,(R Z6454 u28 28),Z2487,Z2487⟩,⟨Z3563,(R Z7275 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5225 u29 29) u93 93),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1767,(R Z5800 u107 107),Z1767,Z1767⟩,⟨(R u20 Z2686 20),Z6704,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3783,(R Z7557 u104 104),Z3783,Z3783⟩⟩,⟨⟨Z859,(R Z5358 u90 90),Z859,Z859⟩,⟨(R u71 Z2018 71),(R Z6026 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4251 u127 127),(R Z7810 u104 104),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4674,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R Z2294 u76 76),Z6292,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3373,(R Z7097 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R Z4861 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5672 u107 107),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3618,(R (R Z7378 u99 99) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z713 7),Z5250,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,Z5838,Z1825,Z1825⟩,⟨Z2740,(R Z6740 u68 68),Z2740,Z2740⟩,⟨Z3858,(R (R Z7613 u99 99) u104 104),Z3858,Z3858⟩⟩,⟨⟨(R u20 Z921 20),(R Z5391 u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u121 Z2115 121),(R Z6076 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z6859 u68 68),Z3018,Z3018⟩,⟨(R Z4334 u107 107),Z7849,(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4778 u76 76),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1341,(R (R Z5559 u29 29) u93 93),Z1341,Z1341⟩,⟨(R Z2346 u110 110),Z6340,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3424,(R Z7163 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z514,(R Z4884 u76 76),Z514,Z514⟩,⟨(R u1 Z1672 1),(R Z5701 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩,⟨Z3689,Z7421,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z749 71),Z5288,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u104 104),(R Z5958 u68 68),(R (R (R Z1867 u68 68) u99 99) u104 104),(R (R (R Z1867 u68 68) u99 99) u104 104)⟩,⟨Z2839,(R Z6762 u68 68),Z2839,Z2839⟩,⟨Z3880,(R Z7739 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R (R Z5424 u29 29) u93 93),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z2161,Z6116,Z2161,Z2161⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6879 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4399 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4407 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u29 29),(R (R (R Z5430 u29 29) u93 93) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2183 u110 110),Z6136,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3107,(R Z6896 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4787 u76 76) u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1361,(R (R (R Z5565 u29 29) u93 93) u127 127),Z1361,Z1361⟩,⟨Z2401,(R Z6362 u28 28),Z2401,Z2401⟩,⟨Z3441,Z7188,Z3441,Z3441⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4893 u76 76) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5755 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,(R Z6610 u104 104),Z2630,Z2630⟩,⟨Z3708,(R Z7451 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z777,Z5296,Z777,Z777⟩,⟨(R Z1893 u38 38),(R Z5970 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2850 u56 56),(R Z6777 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3885,(R (R Z7750 u28 28) u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1103 88),Z5481,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2246,Z6202,Z2246,Z2246⟩,⟨(R u126 Z3199 126),Z7003,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4814 u29 29) u76 76) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,Z5588,Z1393,Z1393⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6410 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3509,(R Z7249 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z599,(R (R Z5207 u90 90) u127 127),Z599,Z599⟩,⟨(R u102 Z1749 102),(R Z5785 u127 127),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2665 u99 99),(R Z6656 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3756,(R (R Z7524 u28 28) u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1977,(R Z6008 u68 68),Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z6804 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4018 u76 76),(R Z7780 u99 99),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4619 u107 107) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5517 u29 29) u93 93),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2262,Z6248,Z2262,Z2262⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z396 1),(R Z4839 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1577 u29 29),Z5627,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2507,(R Z6468 u99 99),Z2507,Z2507⟩,⟨Z3570,Z7287,Z3570,Z3570⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z5230 u29 29) u93 93),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1787,(R (R Z5816 u107 107) u127 127),Z1787,Z1787⟩,⟨(R u120 Z2698 120),(R Z6718 u68 68),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3801,(R Z7588 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u20 Z879 20),(R Z5375 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2052 u38 38),Z6042,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2961 121),(R (R Z6844 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4266 u90 90),(R (R Z7824 u99 99) u104 104),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨Z194,(R Z4707 u127 127),Z194,Z194⟩,⟨Z1235,(R (R Z5546 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2310,(R Z6310 u28 28),Z2310,Z2310⟩,⟨Z3382,(R (R Z7130 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z456,(R (R Z4868 u76 76) u107 107),Z456,Z456⟩,⟨(R u88 Z1637 88),Z5680,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2581,(R Z6554 u28 28),Z2581,Z2581⟩,⟨Z3641,Z7398,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z722 7),Z5271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,(R Z5852 u127 127),Z1830,Z1830⟩,⟨(R Z2766 u118 118),(R Z6745 u68 68),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3863,(R Z7624 u104 104),Z3863,Z3863⟩⟩,⟨⟨Z958,(R (R Z5402 u90 90) u127 127),Z958,Z958⟩,⟨(R Z2131 u107 107),Z6092,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3029 57),(R (R Z6865 u68 68) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4374 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4418 u29 29) u93 93) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1056,(R Z5453 u127 127),Z1056,Z1056⟩,⟨Z2194,(R Z6152 u104 104),Z2194,Z2194⟩,⟨(R Z3120 u128 128),Z6920,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4793 u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R (R Z5570 u29 29) u93 93),Z1372,Z1372⟩,⟨Z2407,(R Z6376 u99 99),Z2407,Z2407⟩,⟨Z3447,Z7198,Z3447,Z3447⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4903 u76 76) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1712,(R (R Z5760 u107 107) u127 127),Z1712,Z1712⟩,⟨Z2635,Z6620,Z2635,Z2635⟩,⟨Z3715,(R (R Z7469 u99 99) u104 104),Z3715,Z3715⟩⟩,⟨⟨Z783,Z5303,Z783,Z783⟩,⟨(R u102 Z1899 102),(R Z5976 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2857 120),(R Z6785 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z3939 u107 107),(R Z7755 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4554 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1113 88),Z5488,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2250,Z6212,Z2250,Z2250⟩,⟨(R Z3232 u64 64),(R Z7019 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4819 u29 29) u76 76) u93 93),Z334,Z334⟩,⟨(R (R Z1443 u76 76) u90 90),Z5592,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2461,(R Z6422 u99 99),Z2461,Z2461⟩,⟨Z3519,(R Z7255 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z625 u29 29),Z5215,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1753,(R Z5791 u107 107),Z1753,Z1753⟩,⟨(R u20 Z2670 20),(R Z6674 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3762,(R Z7529 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),(R Z5344 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R Z6016 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R Z6814 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4042 u76 76),Z7792,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4647 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5523 u29 29) u93 93) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2282,Z6264,Z2282,Z2282⟩,⟨Z3341,Z7078,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R Z4843 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1600 u93 93),(R Z5646 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2535 121),Z6484,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3608,Z7334,Z3608,Z3608⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5237,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1818,(R Z5822 u127 127),Z1818,Z1818⟩,⟨Z2706,(R Z6729 u68 68),Z2706,Z2706⟩,⟨Z3818,(R (R Z7592 u28 28) u104 104),Z3818,Z3818⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5381 u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6052,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6849 u68 68) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4294 u90 90),(R Z7828 u99 99),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4770 u29 29) u76 76) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,(R Z6322 u99 99),Z2320,Z2320⟩,⟨Z3388,(R Z7147 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4872 u76 76) u107 107),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1644,Z5691,Z1644,Z1644⟩,⟨Z2586,(R Z6562 u28 28),Z2586,Z2586⟩,⟨Z3647,Z7408,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z736 71),(R Z5278 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1835,(R Z5868 u127 127),Z1835,Z1835⟩,⟨Z2771,(R Z6751 u68 68),Z2771,Z2771⟩,⟨Z3873,Z7630,Z3873,Z3873⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5414 u90 90) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2147,Z6102,Z2147,Z2147⟩,⟨(R u57 Z3033 57),(R (R Z6869 u68 68) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4386 u29 29) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4434 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u93 93),Z5467,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2207,Z6176,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6931,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4803 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1378,(R (R Z5575 u29 29) u93 93),Z1378,Z1378⟩,⟨Z2425,(R Z6384 u104 104),Z2425,Z2425⟩,⟨Z3472,(R Z7210 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z551,(R Z5196 u90 90),Z551,Z551⟩,⟨(R Z1734 u38 38),Z5768,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2648,(R (R Z6634 u99 99) u104 104),Z2648,Z2648⟩,⟨Z3722,Z7483,Z3722,Z3722⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z5326 u90 90) u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u102 Z1905 102),(R (R Z5990 u28 28) u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6790 u68 68),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7763 u28 28),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4590 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u118 118),(R Z5502 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2254,Z6220,Z2254,Z2254⟩,⟨Z3318,Z7039,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1541 126),Z5613,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2475 u64 64),Z6440,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3530,Z7270,Z3530,Z3530⟩⟩,⟨⟨(R Z651 u93 93),(R Z5221 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u102 Z1757 102),(R Z5796 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2680,(R Z6684 u104 104),Z2680,Z2680⟩,⟨Z3778,(R (R Z7547 u99 99) u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5354 u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),(R Z6022 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R (R Z6822 u68 68) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4199 u29 29) u93 93),(R Z7801 u99 99),(R (R Z4199 u29 29) u93 93),(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4666,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5527 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6280,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3355,(R Z7090 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4848 u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1604 u127 127),Z5667,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2544 121),(R Z6536 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,(R (R Z7357 u28 28) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z705,Z5245,Z705,Z705⟩,⟨Z1822,(R Z5831 u127 127),Z1822,Z1822⟩,⟨Z2723,(R Z6735 u68 68),Z2723,Z2723⟩,⟨Z3833,(R Z7596 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5388 u90 90) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2093 57),Z6068,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6854 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4319,(R Z7844 u104 104),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4775 u76 76) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5555 u29 29) u93 93) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2342 u110 110),(R Z6332 u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3415,(R Z7155 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z497,(R Z4881 u76 76),Z497,Z497⟩,⟨Z1659,(R Z5697 u127 127),Z1659,Z1659⟩,⟨(R Z2608 u118 118),(R Z6576 u99 99),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3663,(R Z7418 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5284 u107 107) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1844,(R Z5954 u68 68),Z1844,Z1844⟩,⟨Z2825,(R (R Z6759 u68 68) u104 104),Z2825,Z2825⟩,⟨Z3877,(R (R Z7736 u28 28) u104 104),Z3877,Z3877⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z5421 u29 29) u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2157,Z6110,Z2157,Z2157⟩,⟨(R u121 Z3059 121),(R (R Z6875 u68 68) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4394 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4474,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5474 u107 107),Z1095,Z1095⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨(R u62 Z3181 62),Z6968,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4807 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1389,Z1389⟩,⟨(R Z2449 u107 107),Z6395,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,Z7223,Z3501,Z3501⟩⟩,⟨⟨Z559,(R Z5201 u90 90),Z559,Z559⟩,⟨Z1741,Z5775,Z1741,Z1741⟩,⟨Z2661,(R Z6646 u99 99),Z2661,Z2661⟩,⟨Z3737,Z7497,Z3737,Z3737⟩⟩,⟨⟨Z811,(R (R (R (R Z5331 u29 29) u90 90) u93 93) u107 107),Z811,Z811⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5998 u68 68),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u57 Z2941 57),(R (R Z6799 u68 68) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R (R Z3996 u29 29) u76 76) u93 93),(R Z7769 u99 99),(R (R (R Z3996 u29 29) u76 76) u93 93),(R (R (R Z3996 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4598 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),(R (R Z5513 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2258,Z6232,Z2258,Z2258⟩,⟨Z3322,(R Z7048 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4830 u76 76),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1558,(R Z5619 u107 107),Z1558,Z1558⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6456 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3564,(R Z7276 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1770,(R (R Z5801 u107 107) u127 127),Z1770,Z1770⟩,⟨(R u120 Z2693 120),Z6708,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3784,(R Z7558 u104 104),Z3784,Z3784⟩⟩,⟨⟨Z864,(R Z5361 u90 90),Z864,Z864⟩,⟨(R u71 Z2019 71),(R Z6028 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4254 u90 90),Z7812,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4686,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2295,Z6294,Z2295,Z2295⟩,⟨Z3375,(R Z7100 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R Z4862 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5673 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6546 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,(R Z7379 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z714 7),(R Z5257 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1826,Z5839,Z1826,Z1826⟩,⟨Z2744,(R (R Z6741 u68 68) u99 99),Z2744,Z2744⟩,⟨Z3859,(R Z7614 u99 99),Z3859,Z3859⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5396 u90 90) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u121 Z2117 121),Z6080,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R Z6860 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4340⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4779 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1352,(R (R Z5560 u29 29) u93 93),Z1352,Z1352⟩,⟨(R u62 Z2351 62),Z6342,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,(R Z7165 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z515,(R Z4885 u76 76),Z515,Z515⟩,⟨(R u1 Z1674 1),(R Z5704 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,Z6596,Z2619,Z2619⟩,⟨Z3691,(R (R Z7446 u28 28) u99 99),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z751 71),(R Z5291 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u104 104),(R Z5959 u68 68),(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R (R Z1869 u68 68) u99 99) u104 104)⟩,⟨Z2840,(R (R Z6769 u28 28) u68 68),Z2840,Z2840⟩,⟨Z3881,(R (R Z7741 u28 28) u99 99),Z3881,Z3881⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R Z5425 u29 29) u93 93),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2162,Z6120,Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6880 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4402 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4414 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,Z5435,Z1046,Z1046⟩,⟨(R Z2185 u110 110),(R Z6144 u99 99),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3117,Z6908,Z3117,Z3117⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4789 u76 76) u90 90),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1364 u28 28),(R (R Z5566 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,(R Z6364 u28 28),Z2402,Z2402⟩,⟨Z3443,(R Z7192 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4897 u76 76) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R Z5756 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z6612 u104 104),Z2632,Z2632⟩,⟨Z3710,Z7457,Z3710,Z3710⟩⟩,⟨⟨(R Z779 u14 14),(R Z5297 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1894 u38 38),(R Z5971 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2852 120),(R Z6779 u68 68),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3886,(R (R Z7751 u28 28) u99 99),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4494,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1104 88),Z5482,(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2247,Z6204,Z2247,Z2247⟩,⟨(R u126 Z3206 126),Z7006,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,(R Z5589 u107 107),Z1427,Z1427⟩,⟨Z2454,(R Z6412 u28 28),Z2454,Z2454⟩,⟨Z3512,(R (R Z7252 u28 28) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5208 u29 29) u93 93),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u102 Z1750 102),(R Z5788 u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2666,Z6664,Z2666,Z2666⟩,⟨Z3758,(R (R Z7526 u28 28) u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5336 u29 29) u90 90) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),(R (R Z6010 u68 68) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4022 u76 76),(R Z7787 u104 104),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4624,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5519 u29 29) u93 93),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2264,(R Z6254 u28 28),Z2264,Z2264⟩,⟨Z3328,(R Z7072 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4840 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1578,Z5633,Z1578,Z1578⟩,⟨(R u57 Z2509 57),Z6472,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7290,Z3572,Z3572⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5231 u29 29) u93 93),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1788,Z5817,Z1788,Z1788⟩,⟨Z2700,(R (R Z6721 u28 28) u68 68),Z2700,Z2700⟩,⟨Z3803,(R Z7589 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z882,(R Z5376 u90 90),Z882,Z882⟩,⟨(R (R Z2053 u38 38) u56 56),Z6044,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2962 121),(R (R Z6845 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4278 u90 90) u107 107),(R (R Z7825 u99 99) u104 104),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4719 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5547 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2316,(R Z6312 u28 28),Z2316,Z2316⟩,⟨Z3384,(R (R Z7132 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z460,(R (R Z4869 u76 76) u107 107),Z460,Z460⟩,⟨Z1638,(R Z5686 u127 127),Z1638,Z1638⟩,⟨Z2582,(R Z6556 u28 28),Z2582,Z2582⟩,⟨Z3642,(R Z7404 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z723 7),Z5273,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z5855,Z1831,Z1831⟩,⟨(R Z2767 u118 118),(R Z6746 u68 68),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3864,(R Z7625 u104 104),Z3864,Z3864⟩⟩,⟨⟨Z961,(R Z5406 u90 90),Z961,Z961⟩,⟨Z2136,Z6094,Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R (R Z6866 u68 68) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4375 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4419 u29 29) u93 93) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u93 93),(R Z5464 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2196,Z6160,Z2196,Z2196⟩,⟨(R Z3123 u128 128),Z6923,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4797 u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1373,Z1373⟩,⟨Z2412,Z6380,Z2412,Z2412⟩,⟨Z3469,Z7199,Z3469,Z3469⟩⟩,⟨⟨Z547,(R Z5193 u90 90),Z547,Z547⟩,⟨Z1720,Z5761,Z1720,Z1720⟩,⟨Z2637,Z6626,Z2637,Z2637⟩,⟨Z3716,(R Z7470 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u78 Z787 78),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u102 Z1900 102),(R Z5980 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u120 Z2858 120),(R (R Z6786 u68 68) u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z3982 u76 76),(R (R Z7759 u28 28) u104 104),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4562,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1114 88),(R Z5493 u127 127),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2251,(R Z6214 u104 104),Z2251,Z2251⟩,⟨(R Z3233 u64 64),(R Z7021 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5593,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2463,(R Z6424 u99 99),Z2463,Z2463⟩,⟨Z3521,Z7263,Z3521,Z3521⟩⟩,⟨⟨(R u78 Z626 78),Z5216,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1754,(R Z5792 u107 107),Z1754,Z1754⟩,⟨Z2674,(R Z6676 u104 104),Z2674,Z2674⟩,⟨Z3763,(R Z7530 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),(R Z5346 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R Z6018 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),(R Z6815 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4046 u76 76) u127 127),(R (R Z7798 u99 99) u104 104),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨Z88,(R Z4648 u127 127),Z88,Z88⟩,⟨(R u71 Z1169 71),(R (R Z5524 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2285,(R Z6268 u99 99),Z2285,Z2285⟩,⟨Z3351,Z7080,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R Z4844 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5663 u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2538 121),Z6488,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3609,(R Z7338 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5241,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1819,Z5823,Z1819,Z1819⟩,⟨(R u120 Z2709 120),(R Z6731 u68 68),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3823,(R Z7593 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5382 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6851 u68 68) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4306 u90 90),(R Z7829 u99 99),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4771 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5552 u29 29) u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z6324 u99 99),Z2332,Z2332⟩,⟨Z3390,(R Z7152 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4874 u76 76) u107 107),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u88 Z1646 88),(R Z5692 u127 127),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2589,(R Z6566 u28 28),Z2589,Z2589⟩,⟨Z3651,Z7409,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z739 71),(R Z5279 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1836,(R Z5871 u127 127),Z1836,Z1836⟩,⟨(R u62 Z2777 62),(R (R Z6754 u28 28) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3874,(R (R Z7668 u99 99) u104 104),Z3874,Z3874⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5417 u90 90) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2149,Z6103,Z2149,Z2149⟩,⟨(R u57 Z3034 57),(R Z6870 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4387 u29 29) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u93 93),Z5468,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2209,Z6178,Z2209,Z2209⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6939 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4804 u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1381,Z1381⟩,⟨Z2429,Z6386,Z2429,Z2429⟩,⟨Z3473,Z7211,Z3473,Z3473⟩⟩,⟨⟨Z553,(R Z5198 u90 90),Z553,Z553⟩,⟨Z1736,Z5769,Z1736,Z1736⟩,⟨Z2652,(R (R Z6636 u99 99) u104 104),Z2652,Z2652⟩,⟨Z3729,Z7486,Z3729,Z3729⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1923,(R (R Z5992 u28 28) u68 68),Z1923,Z1923⟩,⟨(R u57 Z2938 57),(R Z6791 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3990 u76 76),(R Z7764 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4591 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z5509 u29 29) u93 93),Z1129,Z1129⟩,⟨Z2255,Z6224,Z2255,Z2255⟩,⟨Z3319,Z7040,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4825 u29 29) u76 76) u93 93) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5615,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2477 u64 64),Z6442,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3531,(R (R Z7273 u99 99) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5222 u29 29) u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1758,(R Z5797 u107 107),Z1758,Z1758⟩,⟨(R u20 Z2681 20),(R Z6688 u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3780,(R Z7548 u99 99),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R Z5355 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R Z6023 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),(R Z6825 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4200 u29 29) u93 93),(R Z7808 u104 104),(R (R Z4200 u29 29) u93 93),(R (R Z4200 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4670 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5528 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6284,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3359,Z7091,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4859 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5670,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6538 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R Z7358 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z707 7),Z5248,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,(R Z5834 u127 127),Z1823,Z1823⟩,⟨Z2732,(R (R Z6738 u28 28) u68 68),Z2732,Z2732⟩,⟨Z3835,Z7601,Z3835,Z3835⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z6070,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6856 u68 68) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4322,(R Z7845 u104 104),Z4322,Z4322⟩⟩⟩,⟨⟨⟨Z247,(R Z4776 u76 76),Z247,Z247⟩,⟨(R Z1312 u28 28),(R (R (R Z5557 u29 29) u93 93) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2344 u110 110),Z6334,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3417,(R Z7156 u99 99),Z3417,Z3417⟩⟩,⟨⟨Z500,(R (R Z4882 u76 76) u127 127),Z500,Z500⟩,⟨(R u1 Z1663 1),Z5698,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),Z6580,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3666,Z7419,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z746 71),Z5285,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1858,(R Z5956 u68 68),Z1858,Z1858⟩,⟨Z2836,(R Z6760 u68 68),Z2836,Z2836⟩,⟨Z3878,(R Z7737 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u20 Z980 20),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2159,Z6112,Z2159,Z2159⟩,⟨Z3071,(R (R Z6876 u68 68) u104 104),Z3071,Z3071⟩,(R (R Z4396 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4478 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5477 u107 107),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2243,(R Z6194 u28 28),Z2243,Z2243⟩,⟨(R u62 Z3182 62),Z6979,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4809 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,(R (R Z5582 u29 29) u93 93),Z1390,Z1390⟩,⟨(R (R Z2450 u107 107) u127 127),Z6396,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3503,Z7224,Z3503,Z3503⟩⟩,⟨⟨Z561,(R Z5202 u90 90),Z561,Z561⟩,⟨(R u102 Z1743 102),Z5777,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2662 u99 99),(R Z6648 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3739,Z7498,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z6000 u68 68),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2942 57),(R (R Z6801 u68 68) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4002 u76 76),Z7772,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4602 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),(R (R Z5514 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z6236,Z2259,Z2259⟩,⟨Z3323,Z7049,Z3323,Z3323⟩⟩,⟨⟨Z387,(R Z4832 u76 76),Z387,Z387⟩,⟨Z1560,(R Z5623 u107 107),Z1560,Z1560⟩,⟨(R (R Z2503 u110 110) u128 128),Z6460,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3566,(R Z7283 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5227 u29 29) u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1773,(R (R Z5806 u107 107) u127 127),Z1773,Z1773⟩,⟨Z2694,(R Z6713 u68 68),Z2694,Z2694⟩,⟨Z3786,(R Z7559 u104 104),Z3786,Z3786⟩⟩,⟨⟨Z873,(R (R Z5362 u90 90) u127 127),Z873,Z873⟩,⟨(R u71 Z2023 71),Z6032,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4258 u29 29) u90 90) u93 93),Z7814,(R (R (R Z4258 u29 29) u90 90) u93 93),(R (R (R Z4258 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4691 u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5543 u29 29) u93 93),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2297,Z6296,Z2297,Z2297⟩,⟨Z3376,(R Z7102 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z436,(R Z4864 u76 76),Z436,Z436⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5674 u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6548 u28 28),Z2560,Z2560⟩,⟨Z3620,(R Z7381 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),(R Z5268 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,Z5841,Z1827,Z1827⟩,⟨Z2745,(R Z6742 u68 68),Z2745,Z2745⟩,⟨Z3860,(R Z7615 u99 99),Z3860,Z3860⟩⟩,⟨⟨(R u20 Z924 20),(R Z5397 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u121 Z2119 121),(R Z6082 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R Z6861 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4350⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z4780 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1355,(R (R Z5561 u29 29) u93 93),Z1355,Z1355⟩,⟨(R u62 Z2354 62),Z6344,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,(R Z7166 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z518,(R Z4887 u76 76),Z518,Z518⟩,⟨(R u1 Z1675 1),(R Z5707 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2623,Z6600,Z2623,Z2623⟩,⟨Z3692,(R (R Z7448 u28 28) u104 104),Z3692,Z3692⟩⟩,⟨⟨Z754,Z5292,Z754,Z754⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5960 u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2842,(R (R Z6772 u68 68) u99 99),Z2842,Z2842⟩,⟨Z3882,(R (R Z7743 u28 28) u104 104),Z3882,Z3882⟩⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R (R Z5426 u29 29) u93 93),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z2164,Z6124,Z2164,Z2164⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6881 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4403 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34226 ok34226)
