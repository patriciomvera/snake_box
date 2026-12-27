import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29280 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8265060162915189489688) (lf 286725) (lf 286725)) (node (lf 1450149) (lf 136352327270458) (lf 1450149) (lf 1450149)) (node (lf 44535388921869) (lf 1103490770289606676) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 8191237151226128269324) (lf 2007253) (lf 2007253))) (node (node (lf 112710479126669) (lf 8855392004271011168284) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174817457) (lf 1026926276613275712) (lf 16174817457) (lf 16174817457)) (node (lf 1728659) (lf 1130496975964553252) (lf 1728659) (lf 1728659)) (node (lf 3326247) (lf 7305658333195195957270) (lf 3326247) (lf 3326247))) (node (node (lf 117110136283269) (lf 1117009267363840044) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622809) (lf 1080976069211586636) (lf 16711622809) (lf 16711622809)) (node (lf 15101321425) (lf 1103503967650562116) (lf 15101321425) (lf 15101321425)) (node (lf 94567328989228) (lf 891809487940616224) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 6510092321) (lf 1117015864970575924) (lf 6510092321) (lf 6510092321)) (node (lf 125907840311491) (lf 1080990361923174502) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320782378) (lf 891813890416492552) (lf 60480320782378) (lf 60480320782378)) (node (lf 6715317487938654404632) (lf 936849889374634032) (lf 6715317487938654404632) (lf 6715317487938654404632)))) (node (node (node (lf 1335443) (lf 8855419023669752184856) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 136353669611578) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886822541) (lf 1103489670912180246) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 747678904554356756) (lf 2056429) (lf 2056429))) (node (node (lf 1695883) (lf 8855473069064303984668) (lf 1695883) (lf 1695883)) (node (lf 819754100241744018) (lf 8043735289215570313288) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2023647) (lf 138001058676774) (lf 2023647) (lf 2023647)) (node (lf 3342663) (lf 7674701301061115166742) (lf 3342663) (lf 3342663))) (node (node (lf 13745439023113) (lf 1035922480751755308) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341883) (lf 1026937271729553492) (lf 8523341883) (lf 8523341883)) (node (lf 6778798148) (lf 666607513789169672) (lf 6778798148) (lf 6778798148)) (node (lf 100064887291958) (lf 999906875724562464) (lf 100064887291958) (lf 100064887291958))) (node (node (lf 15235080355) (lf 900819985864540214) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 1103472077786349576) (lf 1630279) (lf 1630279)) (node (lf 131957436235950) (lf 666609712812425228) (lf 131957436235950) (lf 131957436235950)) (node (lf 8043555118842196099096) (lf 936857586492899398) (lf 8043555118842196099096) (lf 8043555118842196099096)))) (node (node (node (lf 11074084997) (lf 7822194192156302082076) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 131948912394298) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 138001058578458) (lf 16040845519) (lf 16040845519)) (node (lf 1157561459784024256) (lf 882806691967041556) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12013707411) (lf 7379517379178834346028) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 8486529204579442917448) (lf 105015777091763) (lf 105015777091763)) (node (lf 2039961) (lf 1130507971483648042) (lf 2039961) (lf 2039961)) (node (lf 702645114081869848) (lf 909811792090497050) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 85772310036618) (lf 864790091615698996) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115624272048) (lf 8855464095949909688410) (lf 106115624272048) (lf 106115624272048)) (node (lf 65428391780391) (lf 8781325793804024987656) (lf 65428391780391) (lf 65428391780391)) (node (lf 981894679258415176) (lf 882806693040783396) (lf 981894679258415176) (lf 981894679258415176))) (node (node (lf 125905692565667) (lf 900819988146356278) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 1103503963624030216) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177937) (lf 828747003226963980) (lf 16175177937) (lf 16175177937)) (node (lf 819738698957897752) (lf 8781650082664010203198) (lf 819738698957897752) (lf 819738698957897752)))) (node (node (node (lf 1188989885655097348) (lf 819740902544556060) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8781505959783715651750) (lf 8486457142587358347328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 16845832224) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 828747003898052630) (lf 3195149) (lf 3195149))) (node (node (lf 83418980840616371454885892) (lf 7527172396562072010796) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115288719541) (lf 8265096220299510841420) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967331803290) (lf 134702926594110) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 819740903416971292) (lf 855774093314916384) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 86321998758028) (lf 8412670159695316156468) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161633475) (lf 1026943868799320160) (lf 14161633475) (lf 14161633475)) (node (lf 16175128777) (lf 828752500516749320) (lf 16175128777) (lf 16175128777)) (node (lf 1080980467862077524) (lf 8781505954281794551846) (lf 1080980467862077524) (lf 1080980467862077524))) (node (node (lf 161635054829607) (lf 1026920777712959542) (lf 161635054829607) (lf 161635054829607)) (node (lf 1663051) (lf 1103489670241091596) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 7010501415318493364236) (lf 2007267) (lf 2007267)) (lf 8265006119719660945432)))) (node (node (node (node (lf 1106053) (lf 8043735262827291246616) (lf 1106053) (lf 1106053)) (node (lf 12416589961) (lf 1026930672914726970) (lf 12416589961) (lf 12416589961)) (node (lf 43985633099788) (lf 1130488178931875862) (lf 43985633099788) (lf 43985633099788)) (node (lf 7986798647) (lf 7305586274501646270484) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835717) (lf 8412697168098940895260) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 1035933475868033088) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1130507971080994852) (lf 46734814781461) (lf 46734814781461)) (node (lf 3309867) (lf 7305703369191469744150) (lf 3309867) (lf 3309867))) (node (node (lf 7822230218758660702340) (lf 981879283881033772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34088820293674) (lf 981901274113589332) (lf 34088820293674) (lf 34088820293674)) (node (lf 1859683) (lf 1130517868967493702) (lf 1859683) (lf 1859683)) (node (lf 900818890580885556) (lf 108863999754272) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 53330676293657) (lf 1117018063993864244) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377215173) (lf 136355548889194) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177901) (lf 1071957875511640072) (lf 16175177901) (lf 16175177901)) (node (lf 7822122132363240767512) (lf 7674728336952530599984) (lf 7822122132363240767512) (lf 7822122132363240767512)))) (node (node (node (lf 1089541) (lf 8486511163792654336024) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1080983764853276730) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 1130514567211335702) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140754267570412) (lf 855765297221861396) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 927837190414745734) (lf 1117024659453116444) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 29140413874196) (lf 8855392028460266979400) (lf 29140413874196) (lf 29140413874196)) (node (lf 2023575) (lf 1130511269750145062) (lf 2023575) (lf 2023575)) (node (lf 3293515) (lf 8781532967083465801750) (lf 3293515) (lf 3293515))) (node (node (lf 101715094462613) (lf 1117024660526858284) (lf 101715094462613) (lf 101715094462613)) (node (lf 12886466734) (lf 1035944470984310868) (lf 12886466734) (lf 12886466734)) (node (lf 15906676963) (lf 7305577260705321746440) (lf 15906676963) (lf 15906676963)) (node (lf 123154631229498) (lf 999907975236206624) (lf 123154631229498) (lf 123154631229498))) (node (node (lf 55528894275619) (lf 100062672142390) (lf 55528894275619) (lf 55528894275619)) (node (lf 179227241021511) (lf 1103478674856214536) (lf 179227241021511) (lf 179227241021511)) (node (lf 131407076245678) (lf 7305577262904345001996) (lf 131407076245678) (lf 131407076245678)) (node (lf 8855211858086892765208) (lf 999910180299456586) (lf 8855211858086892765208) (lf 8855211858086892765208)))) (node (node (node (lf 13221601413) (lf 1116987276057215004) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 131949851967546) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 1130514567479771162) (lf 62127843418185) (lf 62127843418185)) (node (lf 3219847) (lf 999900282278887444) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 864785690750566444) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 1026930674659786824) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711852233) (lf 1103496269324222506) (lf 16711852233) (lf 16711852233)) (node (lf 83572212318232) (lf 7453232287984164061210) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 1286173) (lf 8412616116499787612212) (lf 1286173) (lf 1286173)) (node (lf 140750441873584) (lf 8855473103149164445786) (lf 140750441873584) (lf 140750441873584)) (node (lf 15504007367) (lf 8191047997842755108872) (lf 15504007367) (lf 15504007367)) (node (lf 1035937874518523976) (lf 7231979450987862016036) (lf 1035937874518523976) (lf 1035937874518523976))) (node (node (lf 15369347237) (lf 1117004869988352054) (lf 15369347237) (lf 15369347237)) (node (lf 14027399367) (lf 134699569905676) (lf 14027399367) (lf 14027399367)) (node (lf 16174948529) (lf 7674539165976971395084) (lf 16174948529) (lf 16174948529)) (lf 8412535036313332006936))) (node (node (node (lf 13490135177) (lf 85770363158556) (lf 13490135177) (lf 13490135177)) (node (lf 167133284016172) (lf 8265123235300205346880) (lf 167133284016172) (lf 167133284016172)) (node (lf 8855378520966094717072) (lf 138001997414432) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3277077) (lf 747680004065984534) (lf 3277077) (lf 3277077))) (node (node (lf 99516339626131) (lf 8486403088396713525292) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 1117009269511323724) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701915) (lf 134704134553680) (lf 69825498701915) (lf 69825498701915)) (node (lf 1008892087766876188) (lf 936838887815544864) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 516129) (lf 1117009267900710964) (lf 516129) (lf 516129)) (node (lf 46734143692867) (lf 1117024664016519264) (lf 46734143692867) (lf 46734143692867)) (node (lf 16712081637) (lf 7231871349203642138632) (lf 16712081637) (lf 16712081637)) (node (lf 119856096428122) (lf 828759099868315690) (lf 119856096428122) (lf 119856096428122))) (node (node (lf 15503646887) (lf 1117019163639726134) (lf 15503646887) (lf 15503646887)) (node (lf 1486246157188948034) (lf 1103492968776024076) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2023651) (lf 7010555458514021908492) (lf 2023651) (lf 2023651)) (lf 1116998270905221144)))) (node (node (node (node (lf 1597573) (lf 954846691000483864) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 136352864206906) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323595) (lf 1130493676490096662) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781943) (lf 6125012668180596998164) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046280383705464964) (lf 1117012564825030684) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 136352327778368) (lf 3959873587) (lf 3959873587)) (node (lf 5704810516) (lf 1130512369127571492) (lf 5704810516) (lf 5704810516)) (node (lf 3309873) (lf 891813891356016662) (lf 3309873) (lf 3309873))) (node (node (lf 3691192343) (lf 8412724198492798189612) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1103503968053215306) (lf 7181492323) (lf 7181492323)) (node (lf 864791193341919286) (lf 130854232637472) (lf 864791193341919286) (lf 864791193341919286))) (node (node (lf 2885984291) (lf 1117019163505508404) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 1103458883646619656) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080994217999302828) (lf 8191210127429340741640) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 8486204919017992585240) (lf 936853188446388286) (lf 8486204919017992585240) (lf 8486204919017992585240)))) (node (node (node (lf 4630585349) (lf 1026904285038542872) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 136354475016250) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1130525562327777302) (lf 14027448519) (lf 14027448519)) (node (lf 69826907979838) (lf 936830091722489876) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 11879456905) (lf 8264952087519248678956) (lf 11879456905) (lf 11879456905)) (node (lf 101716973625493) (lf 8855419050058031251528) (lf 101716973625493) (lf 101716973625493)) (node (lf 1745097) (lf 1103496269055787046) (lf 1745097) (lf 1745097)) (node (lf 3342673) (lf 8191291199919214952470) (lf 3342673) (lf 3342673))) (node (node (lf 10268876937) (lf 1116992775226048564) (lf 10268876937) (lf 10268876937)) (node (lf 35738356162593) (lf 1117024663211212884) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676933) (lf 675614713043927048) (lf 15906676933) (lf 15906676933)) (node (lf 9329164346) (lf 999913472794427424) (lf 9329164346) (lf 9329164346))) (node (node (lf 10773348927599370608674) (lf 7822284278442500816950) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127007486173379) (lf 1103489669972656136) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584202800) (lf 6124994649384040972300) (lf 7584202800) (lf 7584202800)) (node (lf 7822230218754297856024) (lf 7305793463174249873470) (lf 7822230218754297856024) (lf 7822230218754297856024)))) (node (node (node (lf 7231862348606289805445) (lf 8486313007608072929308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819243183) (lf 900825485704495168) (lf 12819243183) (lf 12819243183)) (node (lf 1513271053890756684) (lf 134701180551200) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 3326211) (lf 7305793440084505690132) (lf 3326211) (lf 3326211))) (node (node (lf 29139004465171) (lf 136350985044012) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 1035937873914544200) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1103512761998884906) (lf 52232909840411) (lf 52232909840411)) (node (lf 1008889888475185176) (lf 882806692369694746) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 18143888187405) (lf 1117002670830846004) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 136354072445018) (lf 5033746499) (lf 5033746499)) (node (lf 16040911015) (lf 101164196823048) (lf 16040911015) (lf 16040911015)) (node (lf 109960223506504) (lf 7674737337554715590692) (lf 109960223506504) (lf 109960223506504))) (node (node (lf 99517413499013) (lf 1117009268034928694) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 1103473177566429196) (lf 114912455598217) (lf 114912455598217)) (node (lf 974931) (lf 101164465258508) (lf 974931) (lf 974931)) (lf 900803493190123544))) (node (node (node (lf 1400971) (lf 8855301932278463594524) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 8412724209487914467392) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 138002668584992) (lf 1728595) (lf 1728595)) (node (lf 3195173) (lf 891795194289324054) (lf 3195173) (lf 3195173))) (node (node (lf 99516339658901) (lf 900814491930394668) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622839) (lf 1117015866581188684) (lf 16711622839) (lf 16711622839)) (node (lf 14967070927) (lf 1103489673596534846) (lf 14967070927) (lf 14967070927)) (node (lf 136349911965724) (lf 882796790993436704) (lf 136349911965724) (lf 136349911965724))) (node (node (lf 778267) (lf 981883681927544884) (lf 778267) (lf 778267)) (node (lf 55530505183301) (lf 1117019166726733924) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712081609) (lf 828755799051681800) (lf 16712081609) (lf 16712081609)) (node (lf 1080989263955099748) (lf 936849888971980842) (lf 1080989263955099748) (lf 1080989263955099748))) (node (node (lf 11208532105) (lf 1117024661197946934) (lf 11208532105) (lf 11208532105)) (node (lf 120410416439491) (lf 1103464382010146836) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056403) (lf 909828289194442764) (lf 2056403) (lf 2056403)) (lf 8265042148516679974936)))) (node (node (node (node (lf 1597575) (lf 8265123213309972791320) (lf 1597575) (lf 1597575)) (node (lf 1342130966025822242) (lf 136353132675130) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 130305886871693) (lf 1103478675795738646) (lf 130305886871693) (lf 130305886871693)) (node (lf 17249018041) (lf 7231817312605183361044) (lf 17249018041) (lf 17249018041))) (node (node (lf 1187975) (lf 1117015863359963164) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 918844282260521032) (lf 12148170915) (lf 12148170915)) (node (lf 1827027) (lf 1103503965503078436) (lf 1827027) (lf 1827027)) (node (lf 3162439) (lf 1071957876451164182) (lf 3162439) (lf 3162439))) (node (node (lf 12282159251) (lf 1117018063456993324) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 1008922873220038740) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363)) (node (lf 1008906381418037302) (lf 936853181466918944) (lf 1008906381418037302) (lf 1008906381418037302))) (node (node (lf 12013838499) (lf 98964503085108) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1130485978969063432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826572574823) (lf 8781532959386884407304) (lf 69826572574823) (lf 69826572574823)) (node (lf 702645113209454616) (lf 936856486981271620) (lf 702645113209454616) (lf 702645113209454616)))) (node (node (node (lf 2483200005) (lf 136349643259928) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 126450951569466) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1130493676758532122) (lf 14966972619) (lf 14966972619)) (node (lf 17249018049) (lf 7453250299084138692628) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 1116991675177533484) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 1008916274808094792) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2040033) (lf 1103512761730449446) (lf 2040033) (lf 2040033)) (node (lf 3285391) (lf 101165404782618) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 7379562419573154644020) (lf 3959660571) (lf 3959660571)) (node (lf 106115691389105) (lf 8855446081551400173658) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365639) (lf 7305586267904576503816) (lf 61029808365639) (lf 61029808365639)) (node (lf 918844284475113544) (lf 7305676355290286866468) (lf 918844284475113544) (lf 918844284475113544))) (node (node (lf 11611185315) (lf 1116998272918487094) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 1103492968507588616) (lf 1646665) (lf 1646665)) (node (lf 17248952559) (lf 7674521151578461880332) (lf 17248952559) (lf 17248952559)) (node (lf 810731502924365848) (lf 7674737351848366751806) (lf 810731502924365848) (lf 810731502924365848)))) (node (node (node (lf 1630343) (lf 810733703289798684) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 7822338327135587500096) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 138000118136864) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260681) (lf 8191246162823429537812) (lf 3260681) (lf 3260681))) (node (node (lf 46732801155093) (lf 864785693569187884) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 1117024662405906504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033282596890) (lf 1103489672657010736) (lf 50033282596890) (lf 50033282596890)) (node (lf 136349643497496) (lf 7231979445490303877146) (lf 136349643497496) (lf 136349643497496))) (node (node (lf 86322065875085) (lf 8855355988668131672116) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 136354072608858) (lf 15235326147) (lf 15235326147)) (node (lf 16175128805) (lf 909801896485847048) (lf 16175128805) (lf 16175128805)) (node (lf 136353133158476) (lf 891813892429758502) (lf 136353133158476) (lf 136353133158476))) (node (node (lf 8412526040113556504708) (lf 8855419040162426601526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712329) (lf 1103478675124649996) (lf 1712329) (lf 1712329)) (node (lf 679987) (lf 909804095509102604) (lf 679987) (lf 679987)) (lf 136349642866712))) (node (node (node (lf 1206988891270258692) (lf 1117004868243521564) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16174686381) (lf 8486529200181396406336) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 138004682096672) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 828752501456273430) (lf 3162407) (lf 3162407))) (node (node (lf 117110136316053) (lf 8265096202707324796972) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 1035940071595622476) (lf 12416622745) (lf 12416622745)) (node (lf 6510329936) (lf 1103512763341062206) (lf 6510329936) (lf 6510329936)) (node (lf 981879286095626284) (lf 891806189405683744) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 2214830105) (lf 8412724202890844700724) (lf 2214830105) (lf 2214830105)) (node (lf 97926090784102505085681668) (lf 125352782151780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117024664420122824) (lf 7305703361494888349704) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 16644137066) (lf 7674701312056231444522) (lf 16644137066) (lf 16644137066))) (node (node (lf 1515687) (lf 981890277923356730) (lf 1515687) (lf 1515687)) (node (lf 981896882577490058) (lf 1103478675661520916) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1728691) (lf 7231979437793722482700) (lf 1728691) (lf 1728691)) (lf 8855337958876459368472))))) (node (node (node (node (node (lf 548869) (lf 8412634115505134338072) (lf 548869) (lf 548869)) (node (lf 12416491657) (lf 918844280247222330) (lf 12416491657) (lf 12416491657)) (node (lf 42336231399437) (lf 1103496267847827476) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 5682272796012252938260) (lf 2007221) (lf 2007221))) (node (node (lf 112711552868493) (lf 1117009266290098204) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 1035933474525855808) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569923) (lf 1103478676735262756) (lf 14698569923) (lf 14698569923)) (node (lf 3162411) (lf 7674593214670058078230) (lf 3162411) (lf 3162411))) (node (node (lf 6641530511650192507012) (lf 954857687458938924) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9150449853405433594008) (lf 136353133084748) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17248821471) (lf 1130525565414785092) (lf 17248821471) (lf 17248821471)) (node (lf 136350985674796) (lf 909823886718533664) (lf 136350985674796) (lf 136350985674796))) (node (node (lf 35736342732825) (lf 1008905281033994292) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182403) (lf 136354877751398) (lf 125908377182403) (lf 125908377182403)) (node (lf 58830449360938) (lf 909828288926007304) (lf 58830449360938) (lf 58830449360938)) (node (lf 702645108646051864) (lf 1071957878195994672) (lf 702645108646051864) (lf 702645108646051864)))) (node (node (node (lf 1597587) (lf 1117012564556595224) (lf 1597587) (lf 1597587)) (node (lf 95669055742090) (lf 116556688949306) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062963875027697860) (lf 1130511268676403222) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2105589) (lf 765693303332274196) (lf 2105589) (lf 2105589))) (node (node (lf 1433735) (lf 1117019161894895644) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 8412670170690432434248) (lf 1482805) (lf 1482805)) (node (lf 1826967) (lf 1103486373450989606) (lf 1826967) (lf 1826967)) (node (lf 3162443) (lf 7305793441184017317910) (lf 3162443) (lf 3162443))) (node (node (lf 18143619768329) (lf 1080958476085968940) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372719) (lf 1035944469642133588) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778798116) (lf 828743704423596040) (lf 6778798116) (lf 6778798116)) (node (lf 109960223064122) (lf 1071964470836232224) (lf 109960223064122) (lf 109960223064122))) (node (node (lf 12013887651) (lf 954863182198292534) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 1130493675550572552) (lf 56629748359235) (lf 56629748359235)) (node (lf 1080995317645164718) (lf 6272559594774731063308) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 8264916047727113371672) (lf 999907981276201030) (lf 8264916047727113371672) (lf 8264916047727113371672)))) (node (node (node (lf 13221568645) (lf 8412490002516081475612) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 16643866682) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125297862) (lf 1130507970409906202) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3162371) (lf 891813891221798932) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 819749697295401004) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1026930673317609544) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239497) (lf 1130511270018580522) (lf 15101239497) (lf 15101239497)) (node (lf 774702707851493400) (lf 936833390257373210) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 119857237680266) (lf 8855301945472603127860) (lf 119857237680266) (lf 119857237680266)) (node (lf 1153027620231119024) (lf 1117018066544001114) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 693629111553441800) (lf 61029808136231) (lf 61029808136231)) (node (lf 1008916276754251848) (lf 891813892295540772) (lf 1008916276754251848) (lf 1008916276754251848))) (node (node (lf 125906229436579) (lf 1117002670965063734) (lf 125906229436579) (lf 125906229436579)) (node (lf 43985364631620) (lf 1103512759717183496) (lf 43985364631620) (lf 43985364631620)) (node (lf 16175177905) (lf 7010456379322219577356) (lf 16175177905) (lf 16175177905)) (node (lf 7084369463003828371480) (lf 7674737355146901635140) (lf 7084369463003828371480) (lf 7084369463003828371480)))) (node (node (node (lf 145140366901257) (lf 864776894657544220) (lf 145140366901257) (lf 145140366901257)) (node (lf 1450033) (lf 8855392024062220468288) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 138001460477984) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244301) (lf 7010456384819777716246) (lf 3244301) (lf 3244301))) (node (node (lf 86321931657363) (lf 7822320301741961707564) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 8486457149184428113996) (lf 12416639157) (lf 12416639157)) (node (lf 1126020317460381850) (lf 138001461477438) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 900805696709787676) (lf 882795691481792544) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 10537304204) (lf 8486457135990288580660) (lf 10537304204) (lf 10537304204)) (node (lf 15235375299) (lf 1117019166458298464) (lf 15235375299) (lf 15235375299)) (node (lf 1974503) (lf 7231862342004387381256) (lf 1974503) (lf 1974503)) (node (lf 136353670029396) (lf 7305793449980110340134) (lf 136353670029396) (lf 136353670029396))) (node (node (lf 12282290339) (lf 8855464076158700388406) (lf 12282290339) (lf 12282290339)) (node (lf 58829979623499) (lf 1130511268005314572) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 7305658327697637818380) (lf 2007251) (lf 2007251)) (lf 8412580072309605793816)))) (node (node (node (node (lf 1138821) (lf 8265096191712208519192) (lf 1138821) (lf 1138821)) (node (lf 1515697) (lf 1035937872303685690) (lf 1515697) (lf 1515697)) (node (lf 42336164282380) (lf 134700240994326) (lf 42336164282380) (lf 42336164282380)) (node (lf 2040055) (lf 7674521155976508391444) (lf 2040055) (lf 2040055))) (node (node (lf 112711552966797) (lf 8486484144393913319452) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 136352327614528) (lf 3959857203) (lf 3959857203)) (node (lf 5704925252) (lf 1103489671851704356) (lf 5704925252) (lf 5704925252)) (node (lf 3178801) (lf 7674638250666331865110) (lf 3178801) (lf 3178801))) (node (node (lf 7822230220957683957892) (lf 8855419034664868462636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34088820293658) (lf 8855419056655101018196) (lf 34088820293658) (lf 34088820293658)) (node (lf 6913040483) (lf 1103503967784779846) (lf 6913040483) (lf 6913040483)) (node (lf 1080962875944468532) (lf 111063023042592) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 10625756967207516209176) (lf 1026919679543509044) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 117111478853765) (lf 131949851967594) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676941) (lf 7231979435594699227144) (lf 15906676941) (lf 15906676941)) (node (lf 8043483061248158040088) (lf 7674737344151785357360) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 872488965) (lf 8855446045267516456984) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 136354072313914) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 1103496267982045206) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438225983) (lf 882786895388737556) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 9731940489) (lf 136349911859228) (lf 9731940489) (lf 9731940489)) (node (lf 3557064724) (lf 1117009269242888264) (lf 3557064724) (lf 3557064724)) (node (lf 14966907031) (lf 1103490771497566246) (lf 14966907031) (lf 14966907031)) (node (lf 3178833) (lf 7674737329858134196246) (lf 3178833) (lf 3178833))) (node (node (lf 10268893333) (lf 136350985601068) (lf 10268893333) (lf 10268893333)) (node (lf 105565935550638) (lf 1080980466318524500) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789637) (lf 7674512142180183867400) (lf 15369789637) (lf 15369789637)) (node (lf 9329000506) (lf 936859778536783904) (lf 9329000506) (lf 9329000506))) (node (node (lf 55528894341157) (lf 1080963973643714614) (lf 55528894341157) (lf 55528894341157)) (node (lf 179227241013314) (lf 134702523547656) (lf 179227241013314) (lf 179227241013314)) (node (lf 1974385) (lf 8191020978444014092300) (lf 1974385) (lf 1974385)) (node (lf 1116987275788779544) (lf 999913478834339920) (lf 1116987275788779544) (lf 1116987275788779544)))) (node (node (node (lf 11074183301) (lf 774704906270769180) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693858444) (lf 16644030522) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 1130517866014703642) (lf 62128917192781) (lf 62128917192781)) (node (lf 3252619) (lf 1071957876316946452) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 900814488306401324) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1035937872572366920) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101141145) (lf 1130517867088445482) (lf 15101141145) (lf 15101141145)) (node (lf 900803497418096664) (lf 7453250302382673575962) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 18143888236565) (lf 8486403092794760036404) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1117019166055645274) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 738665108095631368) (lf 15504007335) (lf 15504007335)) (node (lf 109960223342664) (lf 7674701308757696561188) (lf 109960223342664) (lf 109960223342664))) (node (node (lf 12148056197) (lf 8043735279319965663286) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614601) (lf 137998104789004) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419117745) (lf 738667307118886924) (lf 141303419117745) (lf 141303419117745)) (lf 1116992773347000344))) (node (node (node (lf 7379382255801213173892) (lf 8043645193033766928412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 167133284139057) (lf 8486484164185122619456) (lf 167133284139057) (lf 167133284139057)) (node (lf 8855446076609906966672) (lf 134703730999328) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162391) (lf 101165136347158) (lf 3162391) (lf 3162391))) (node (node (lf 117108525670547) (lf 900814490588217388) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719513) (lf 8265123241897275113548) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321435) (lf 138002669437008) (lf 15101321435) (lf 15101321435)) (node (lf 85771235967004) (lf 792724797103849504) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 778273) (lf 954862085505450036) (lf 778273) (lf 778273)) (node (lf 55530505150531) (lf 136354475262048) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974501) (lf 7305658325498614562824) (lf 1974501) (lf 1974501)) (node (lf 136354072715354) (lf 8191147095726255112234) (lf 136354072715354) (lf 136354072715354))) (node (node (lf 8486322024707295297670) (lf 1035927978309894198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 1103496267310956556) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 855785093665898508) (lf 2023635) (lf 2023635)) (lf 864774699795087384)))) (node (node (node (node (lf 1138823) (lf 8855392002071987912728) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 109959619084346) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1103473178237517846) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023607) (lf 6272586620770541846548) (lf 2023607) (lf 2023607))) (node (node (lf 7527046286980976582794) (lf 8412724189696705167388) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959840803) (lf 8265060189303468556360) (lf 3959840803) (lf 3959840803)) (node (lf 14295916693) (lf 1130514568150859812) (lf 14295916693) (lf 14295916693)) (node (lf 3326257) (lf 909828289865531414) (lf 3326257) (lf 3326257))) (node (node (lf 1252030384833749010) (lf 8486511174787770613804) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 35738356244535) (lf 8486511196778003169364) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 1130525565817438282) (lf 15504023779) (lf 15504023779)) (node (lf 900819990092513334) (lf 882809985133166624) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 3422855203) (lf 1035926878798266420) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182341) (lf 1130480481410842632) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 8781505937789120135176) (lf 1957999) (lf 1957999)) (node (lf 702645111867277336) (lf 1071961177267748926) (lf 702645111867277336) (lf 702645111867277336)))) (node (node (node (lf 1409392645) (lf 1117018062114816024) (lf 1409392645) (lf 1409392645)) (node (lf 26391299309604) (lf 1080989262411497530) (lf 26391299309604) (lf 26391299309604)) (node (lf 14966989007) (lf 1103512760656707606) (lf 14966989007) (lf 14966989007)) (node (lf 69826371108926) (lf 828752501322055700) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 14026940553) (lf 8486313016404165951532) (lf 14026940553) (lf 14026940553)) (node (lf 1098979476296319140) (lf 1117012567777820744) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2040021) (lf 1130517866820010022) (lf 2040021) (lf 2040021)) (node (lf 3318163) (lf 738675003700281370) (lf 3318163) (lf 3318163))) (node (node (lf 12416393365) (lf 900818886352912436) (lf 12416393365) (lf 12416393365)) (node (lf 4362584112) (lf 1080980467258097748) (lf 4362584112) (lf 4362584112)) (node (lf 15369543845) (lf 6124994647185017716744) (lf 15369543845) (lf 15369543845)) (node (lf 900825487650652224) (lf 1071971067906097184) (lf 900825487650652224) (lf 900825487650652224))) (node (node (lf 10773348923200854310916) (lf 8412580088802280210486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777987) (lf 1130511267736879112) (lf 15503777987) (lf 15503777987)) (node (lf 62129789599792) (lf 828744804203675660) (lf 62129789599792) (lf 62129789599792)) (node (lf 8043591147639215128600) (lf 7453367415764194721854) (lf 8043591147639215128600) (lf 8043591147639215128600)))) (node (node (node (lf 1122439) (lf 810733701947621404) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 8855337980866691924032) (lf 16040468655) (lf 16040468655)) (node (lf 1513271053890756680) (lf 137999715434528) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 3178761) (lf 7674728321559367811092) (lf 3178761) (lf 3178761))) (node (node (lf 29139004497941) (lf 94566456180780) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322647) (lf 1080973869248757832) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 134702523875376) (lf 50033349713947) (lf 50033349713947)) (node (lf 1008889888743620632) (lf 891813891624452122) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 17594132414484) (lf 900818889976905780) (lf 17594132414484) (lf 17594132414484)) (node (lf 13356277955) (lf 119855224012890) (lf 13356277955) (lf 13356277955)) (node (lf 16577781959) (lf 855758700152094728) (lf 16577781959) (lf 16577781959)) (node (lf 954875280517398604) (lf 7453250308979743342630) (lf 954875280517398604) (lf 954875280517398604))) (node (node (lf 125906229502117) (lf 954863185017077814) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 1130494775330652172) (lf 1646789) (lf 1646789)) (node (lf 974899) (lf 855760899175350284) (lf 974899) (lf 974899)) (lf 954846689523875864))) (node (node (node (lf 1663115) (lf 1116998271173656604) (lf 1663115) (lf 1663115)) (node (lf 132504104607919) (lf 8486511185782886891584) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 134705073340448) (lf 6107603027) (lf 6107603027)) (node (lf 3227941) (lf 909809593067241494) (lf 3227941) (lf 3227941))) (node (node (lf 117108525703317) (lf 7822338316140471222316) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 8486529206778466173004) (lf 12953526453) (lf 12953526453)) (node (lf 123160269373646) (lf 1130511271360757822) (lf 123160269373646) (lf 123160269373646)) (node (lf 85771236130844) (lf 891803990382395424) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 516119) (lf 8855419039062914973748) (lf 516119) (lf 516119)) (node (lf 55531042054213) (lf 1035953267077333092) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040049) (lf 7231889363602151653384) (lf 2040049) (lf 2040049)) (node (lf 136354743771236) (lf 1071957877793341482) (lf 136354743771236) (lf 136354743771236))) (node (node (lf 1368229) (lf 136351656689718) (lf 1368229) (lf 1368229)) (node (lf 8043708269824413548682) (lf 134700106776596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056371) (lf 936849886958714892) (lf 2056371) (lf 2056371)) (lf 8412616101106624823320)))) (node (node (node (node (lf 1204363) (lf 8412697165899917639704) (lf 1204363) (lf 1204363)) (node (lf 1342130966965354539) (lf 1008922871206674490) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 130306155323589) (lf 1130500273559961622) (lf 130306155323589) (lf 130306155323589)) (node (lf 2039993) (lf 7305604288900155785236) (lf 2039993) (lf 2039993))) (node (node (lf 1433745) (lf 8486529180390187106332) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 8855355999663247949896) (lf 12148170899) (lf 12148170899)) (node (lf 1728711) (lf 1130525563267301412) (lf 1728711) (lf 1728711)) (node (lf 3211591) (lf 7231979443291280621590) (lf 3211591) (lf 3211591))) (node (node (lf 819738705199775878) (lf 1035922479409578028) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523358271) (lf 8486529211176512684116) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331)) (node (lf 1035927978913873974) (lf 1071961172301299744) (lf 1035927978913873974) (lf 1035927978913873974))) (node (node (lf 15235063971) (lf 1117024661063729204) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 1103466580228128776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324327) (lf 8191246156226359771144) (lf 69826438324327) (lf 69826438324327)) (node (lf 6715389545532692463640) (lf 999906881764573252) (lf 6715389545532692463640) (lf 6715389545532692463640)))) (node (node (node (lf 4630814725) (lf 1117024659184680984) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 1080990361923141690) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1130494776270176282) (lf 16040714443) (lf 16040714443)) (node (lf 17248952545) (lf 828759098391920660) (lf 17248952545) (lf 17248952545))) (node (node (lf 1543675923) (lf 810742499382820908) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8855446071655795523656) (lf 1499191) (lf 1499191)) (node (lf 1843353) (lf 1103478677137915946) (lf 1843353) (lf 1843353)) (node (lf 3252619) (lf 855768595756744730) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 8043645206227906461748) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744825) (lf 1117015867520712794) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808365607) (lf 7453160220494521352200) (lf 61029808365607) (lf 61029808365607)) (node (lf 954873081225707592) (lf 828759099465662500) (lf 954873081225707592) (lf 954873081225707592))) (node (node (lf 12148056227) (lf 7822320307239519846454) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 1130514566271811592) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194321) (lf 8781325796003048243212) (lf 16175194321) (lf 16175194321)) (node (lf 8855247886883911794712) (lf 8781541996272953114686) (lf 8855247886883911794712) (lf 8855247886883911794712)))) (node (node (node (lf 1122313) (lf 819740897981153308) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 8855355995265201438784) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579145) (lf 134701985955872) (lf 132505178579145) (lf 132505178579145)) (node (lf 3293449) (lf 8191291198819703324692) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 8855301941074556616748) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1080973870188331080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1103490772168654896) (lf 122610245001371) (lf 122610245001371)) (node (lf 136349643530264) (lf 7453340374375221149722) (lf 136349643530264) (lf 136349643530264))) (node (node (lf 86321998758028) (lf 1117004869854134324) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624729795) (lf 8486529217773582450784) (lf 13624729795) (lf 13624729795)) (node (lf 16711999717) (lf 936823494652723208) (lf 16711999717) (lf 16711999717)) (node (lf 136353133191244) (lf 909828290939273254) (lf 136353133191244) (lf 136353133191244))) (node (node (lf 56628540137507) (lf 1117012566569861174) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399305) (lf 134702523580428) (lf 14027399305) (lf 14027399305)) (node (lf 64877763379250) (lf 936825693675978764) (lf 64877763379250) (lf 64877763379250)) (lf 83571339903000))) (node (node (node (lf 1207006483456303108) (lf 8043735265026314502172) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 132504104607917) (lf 1026926275271098432) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 1103473179177041956) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 7305649325995941199894) (lf 3211559) (lf 3211559))) (node (node (lf 99516339626117) (lf 8412670155297269645356) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622837) (lf 1117019165116121164) (lf 16711622837) (lf 16711622837)) (node (lf 6510329888) (lf 1103490773510832196) (lf 6510329888) (lf 6510329888)) (node (lf 1008900883591462956) (lf 909820588183601184) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 6509830173) (lf 8486511179185817124916) (lf 6509830173) (lf 6509830173)) (node (lf 112713432342723) (lf 1117024664284954724) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076604459) (lf 7674638242969750470664) (lf 61030076604459) (lf 61030076604459)) (node (lf 136355549077616) (lf 8781505956480817807402) (lf 136355549077616) (lf 136355549077616))) (node (node (lf 1368201) (lf 1026926274868150330) (lf 1368201) (lf 1368201)) (node (lf 981897982089117834) (lf 1103486372243030036) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056518695862450) (lf 7453340366678639755276) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1117002668951797784))))) (node (node (node (node (node (lf 548899) (lf 8855355973274968883224) (lf 548899) (lf 548899)) (node (lf 1515685) (lf 981894675969933370) (lf 1515685) (lf 1515685)) (node (lf 44535388872717) (lf 1103503964429336596) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 675621310113693716) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293049477) (lf 954848891365916700) (lf 95118293049477) (lf 95118293049477)) (node (lf 8855301943827497320592) (lf 8855473088855513284672) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569875) (lf 134702523777060) (lf 14698569875) (lf 14698569875)) (node (lf 3195179) (lf 7453250300183650320406) (lf 3195179) (lf 3195179))) (node (node (lf 7822122132367603810436) (lf 8265123224305089069100) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638576050203) (lf 8412697198885266473044) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821457) (lf 1130514570432561222) (lf 17248821457) (lf 17248821457)) (node (lf 136350985707564) (lf 104465953177632) (lf 136350985707564) (lf 136350985707564))) (node (node (lf 53328528777241) (lf 1026919678201331764) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840344261) (lf 1117024664419172454) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177957) (lf 936849886690279432) (lf 16175177957) (lf 16175177957)) (node (lf 7084252369413516525592) (lf 7231979457584931782704) (lf 7084252369413516525592) (lf 7084252369413516525592)))) (node (node (node (lf 1597603) (lf 981868290106933272) (lf 1597603) (lf 1597603)) (node (lf 94569476931722) (lf 1026940568519524410) (lf 94569476931722) (lf 94569476931722)) (node (lf 936861435992506508) (lf 1103490770423824406) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105581) (lf 792714901499150356) (lf 2105581) (lf 2105581))) (node (node (lf 1695879) (lf 1035913684658733084) (lf 1695879) (lf 1695879)) (node (lf 3557179428) (lf 8486457146985404858440) (lf 3557179428) (lf 3557179428)) (node (lf 2023623) (lf 1130507971215212582) (lf 2023623) (lf 2023623)) (node (lf 3195211) (lf 7674728322658879438870) (lf 3195211) (lf 3195211))) (node (node (lf 18143619751945) (lf 136350985437228) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935550638) (lf 8855473099850629562452) (lf 105565935550638) (lf 105565935550638)) (node (lf 55531914428452) (lf 7010429355525432049672) (lf 55531914428452) (lf 55531914428452)) (node (lf 109960491499578) (lf 909835981346619424) (lf 109960491499578) (lf 109960491499578))) (node (node (lf 15235113123) (lf 1026920777309962294) (lf 15235113123) (lf 15235113123)) (node (lf 179225227747394) (lf 1103473177297993736) (lf 179225227747394) (lf 179225227747394)) (node (lf 131957436039342) (lf 828743704692031500) (lf 131957436039342) (lf 131957436039342)) (node (lf 8412490000317058220056) (lf 1071965575314260038) (lf 8412490000317058220056) (lf 8412490000317058220056)))) (node (node (node (lf 10000375941) (lf 8486276978811053899804) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907620) (lf 8456585274) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 1130511268944838682) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 909828289731313684) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 1116992774689177644) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 8855464086054305038408) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950549) (lf 1130512369530224682) (lf 16711950549) (lf 16711950549)) (node (lf 774702708119928856) (lf 999883785980084250) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 981870491076804746) (lf 1116998272784269364) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140750441922744) (lf 1026940570264436826) (lf 140750441922744) (lf 140750441922744)) (node (lf 531485236082262086) (lf 828747002958528520) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 1008916277022687304) (lf 936849888569327652) (lf 1008916277022687304) (lf 1008916277022687304))) (node (node (lf 12148121765) (lf 900819989488533558) (lf 12148121765) (lf 12148121765)) (node (lf 43985364615176) (lf 1103464381473275916) (lf 43985364615176) (lf 43985364615176)) (node (lf 132507057660081) (lf 7231817308207136849932) (lf 132507057660081) (lf 132507057660081)) (node (lf 7379517368183718068248) (lf 8781587035567761784900) (lf 7379517368183718068248) (lf 7379517368183718068248)))) (node (node (node (lf 9731907717) (lf 981870486714007580) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446957) (lf 1117009268706017344) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966728) (lf 134703328296992) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3195157) (lf 7305604289999667413014) (lf 3195157) (lf 3195157))) (node (node (lf 99516071190675) (lf 8265042159511796252716) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 954875278302806092) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956382669815962) (lf 134703329247300) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 918820095219302428) (lf 891802890870751264) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 270363) (lf 954862084163272756) (lf 270363) (lf 270363)) (node (lf 8338874188302428700867) (lf 1035951068054077536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 7674584199774221926408) (lf 2040039) (lf 2040039)) (node (lf 136353670062164) (lf 7674728331454972461094) (lf 136353670062164) (lf 136353670062164))) (node (node (lf 12282355879) (lf 1117018064128081974) (lf 12282355879) (lf 12282355879)) (node (lf 1486237360156401730) (lf 1103490769752735756) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2007219) (lf 828755799320117260) (lf 2007219) (lf 2007219)) (lf 8486367048604578218008)))) (node (node (node (node (lf 1204357) (lf 8412670144302153367576) (lf 1204357) (lf 1204357)) (node (lf 1450121) (lf 109958276907066) (lf 1450121) (lf 1450121)) (node (lf 43985633050636) (lf 137998775877654) (lf 43985633050636) (lf 43985633050636)) (node (lf 16712130743) (lf 8191029990041315360788) (lf 16712130743) (lf 16712130743))) (node (node (lf 6346382602072256233604) (lf 981870487788011548) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557187619) (lf 105561572851776) (lf 3557187619) (lf 3557187619)) (node (lf 5704925204) (lf 1130511269615927332) (lf 5704925204) (lf 5704925204)) (node (lf 3211569) (lf 855785094336987158) (lf 3211569) (lf 3211569))) (node (node (lf 7822230220957885309060) (lf 1117012565898772524) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34088820228122) (lf 1117012568583127124) (lf 34088820228122) (lf 34088820228122)) (node (lf 7181475939) (lf 1103496271471706186) (lf 7181475939) (lf 7181475939)) (node (lf 136351522545716) (lf 114361557975072) (lf 136351522545716) (lf 136351522545716))) (node (node (lf 1335331) (lf 1035926877456089140) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 16644030570) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 7305766411889671651336) (lf 15906676909) (lf 15906676909)) (node (lf 8264843990133075312664) (lf 882809992917844030) (lf 8264843990133075312664) (lf 8264843990133075312664)))) (node (node (node (lf 1409359877) (lf 1117015863091527704) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 1026943867054456890) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027648652) (lf 1130517865746268182) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826908110942) (lf 891794094777696276) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 11879456909) (lf 7379508371979579588652) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 954873080621727816) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568218308758) (lf 1130512369261789222) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244369) (lf 8191246163922941165590) (lf 3244369) (lf 3244369))) (node (node (lf 10268893321) (lf 8043600170231632674868) (lf 10268893321) (lf 10268893321)) (node (lf 12819284142) (lf 136353669791828) (lf 12819284142) (lf 12819284142)) (node (lf 15369789605) (lf 8191020976244990836744) (lf 15369789605) (lf 15369789605)) (node (lf 131950724382778) (lf 999910174259494944) (lf 131950724382778) (lf 131950724382778))) (node (node (lf 55528894275589) (lf 136351656132662) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490512067) (lf 1103486371437723656) (lf 13490512067) (lf 13490512067)) (node (lf 62129856716849) (lf 5682272791614206427148) (lf 62129856716849) (lf 62129856716849)) (node (lf 774702707247513624) (lf 1071971072872398928) (lf 774702707247513624) (lf 774702707247513624)))) (node (node (node (lf 13221666949) (lf 8043591149838238384156) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 7822320312737077985344) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 1130525562596212762) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293443) (lf 7231979442191768993812) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 1035922479140782124) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 8855473093253559795784) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867118911640) (lf 1103503965905731626) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 954846692946640920) (lf 7453277323980437848090) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 18143888236557) (lf 900818888634728500) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1035947769519194202) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 747672307484590088) (lf 16577847527) (lf 16577847527)) (node (lf 1080973870792310856) (lf 8781505953182282924068) (lf 1080973870792310856) (lf 1080973870792310856))) (node (node (lf 15369412773) (lf 8265096208204882935862) (lf 15369412773) (lf 15369412773)) (node (lf 1646791) (lf 1103472078054785036) (lf 1646791) (lf 1646791)) (node (lf 9445818464107209818288) (lf 747674506507845644) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 819738703521300504))) (node (node (node (lf 1155211) (lf 8412580074508629049372) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 8855419045659984740416) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906933904) (lf 138002265882656) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3277089) (lf 855766396733489174) (lf 3277089) (lf 3277089))) (node (node (lf 117110136283283) (lf 8855337969871575646252) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184567) (lf 8412697194487219961932) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195727) (lf 134705074077790) (lf 123710025195727) (lf 123710025195727)) (node (lf 1080949681804935196) (lf 101166210138144) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 221207) (lf 8412697181293080428596) (lf 221207) (lf 221207)) (node (lf 55531042021443) (lf 1035953265735155812) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040037) (lf 7453232278088559411208) (lf 2040037) (lf 2040037)) (node (lf 1026943869403299936) (lf 855785095679164458) (lf 1026943869403299936) (lf 1026943869403299936))) (node (node (lf 11879637157) (lf 136351656525878) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 1103503963892465676) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 882806691430170636) (lf 2023603) (lf 2023603)) (lf 7527172385566955733016)))) (node (node (node (node (lf 1204359) (lf 1117009266021662744) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 954875276826345530) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 1130494776001740822) (lf 130305886871749) (lf 130305886871749)) (node (lf 2040055) (lf 828747003763834900) (lf 2040055) (lf 2040055))) (node (node (lf 7527046286980775231620) (lf 8486511165991677591580) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959840787) (lf 8412634141893413404744) (lf 3959840787) (lf 3959840787)) (node (lf 14295802005) (lf 1103496268921569316) (lf 14295802005) (lf 14295802005)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 10268893331) (lf 1117015864433705004) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 8855446078252865290324) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 1130525566220091472) (lf 15369789635) (lf 15369789635)) (node (lf 954863185889493046) (lf 891817184522125344) (lf 954863185889493046) (lf 954863185889493046))) (node (node (lf 2886000675) (lf 1080962874132480052) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 1103463281693196296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856929895) (lf 7305793433487435923464) (lf 62129856929895) (lf 62129856929895)) (node (lf 8855139800492854706200) (lf 891820490707484740) (lf 8855139800492854706200) (lf 8855139800492854706200)))) (node (node (node (lf 2483134469) (lf 1026904286380720152) (lf 2483134469) (lf 2483134469)) (node (lf 26391299309580) (lf 136354743484474) (lf 26391299309580) (lf 26391299309580)) (node (lf 16040730831) (lf 1130534358420930582) (lf 16040730831) (lf 16040730831)) (node (lf 17249018097) (lf 7453223277486374420500) (lf 17249018097) (lf 17249018097))) (node (node (lf 14027202705) (lf 810742498040643628) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296319124) (lf 981894678385999944) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1745049) (lf 1103503965637296166) (lf 1745049) (lf 1745049)) (node (lf 3211631) (lf 747682203089240090) (lf 3211631) (lf 3211631))) (node (node (lf 828746454143238280) (lf 981883680853540916) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362584096) (lf 136353669955668) (lf 4362584096) (lf 4362584096)) (node (lf 9003074083391570215076) (lf 828744803935240200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 136352327852096) (lf 7305658340891777351716) (lf 136352327852096) (lf 136352327852096))) (node (node (lf 10773348927598900822020) (lf 8486367065097252634678) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503843527) (lf 1103490769484300296) (lf 15503843527) (lf 15503843527)) (node (lf 7583957040) (lf 7010438364923710062604) (lf 7583957040) (lf 7583957040)) (node (lf 8412526029114077249560) (lf 7674728344649111994430) (lf 8412526029114077249560) (lf 8412526029114077249560)))) (node (node (node (lf 1237127) (lf 8855247889082935050268) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 1117002671636152384) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 134701314785312) (lf 114912858317001) (lf 114912858317001)) (node (lf 3211529) (lf 8191237155624174780436) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 7379562415175108132908) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 136352864485448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51683154083914) (lf 1103486374122078256) (lf 51683154083914) (lf 51683154083914)) (node (lf 1026904286984699928) (lf 909828290133966874) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 15944663597068) (lf 8265060178308352278580) (lf 15944663597068) (lf 15944663597068)) (node (lf 13624713411) (lf 1117024663613866074) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 882780298318970888) (lf 15503777959) (lf 15503777959)) (node (lf 981896878281670732) (lf 7305703377987562766374) (lf 981896878281670732) (lf 981896878281670732))) (node (node (lf 125905692565637) (lf 8412697182392592056374) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 1103475376589717516) (lf 13490495625) (lf 13490495625)) (node (lf 811091) (lf 882782497342226444) (lf 811091) (lf 811091)) (lf 1026904284635545624))) (node (node (node (lf 1155085) (lf 864776898818342940) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 8855446067257749012544) (lf 12953460909) (lf 12953460909)) (node (lf 1745107) (lf 138003608223776) (lf 1745107) (lf 1745107)) (node (lf 3260709) (lf 936831191234117654) (lf 3260709) (lf 3260709))) (node (node (lf 99516071190661) (lf 1117004869317263404) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 1117018065604477004) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 1103490773108179006) (lf 1843297) (lf 1843297)) (node (lf 94567328596012) (lf 909818389160312864) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 778263) (lf 1117012566435643444) (lf 778263) (lf 778263)) (node (lf 55531042086981) (lf 1080989262411546724) (lf 55531042086981) (lf 55531042086981)) (node (lf 1974473) (lf 828759097586614280) (lf 1974473) (lf 1974473)) (node (lf 136354743804004) (lf 7231979454286396899370) (lf 136354743804004) (lf 136354743804004))) (node (node (lf 12416589991) (lf 900825483422728250) (lf 12416589991) (lf 12416589991)) (node (lf 927853687049044106) (lf 1103472078591655956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 999900281742016524) (lf 1859795) (lf 1859795)) (lf 8486403077401597247512)))) (node (node (node (node (lf 1335435) (lf 8486484142194890063896) (lf 1335435) (lf 1335435)) (node (lf 1342130966965346338) (lf 1026937269984591930) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 114912724033677) (lf 134702523662358) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056411) (lf 7453178241490100633620) (lf 2056411) (lf 2056411))) (node (node (lf 1695889) (lf 1117018062383251484) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 1117004871196311624) (lf 12282388643) (lf 12282388643)) (node (lf 1728663) (lf 1103512761596231716) (lf 1728663) (lf 1728663)) (node (lf 3227975) (lf 7305766419586253045782) (lf 3227975) (lf 3227975))) (node (node (lf 1253401) (lf 8855473077860397006892) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 8855464092651374805076) (lf 4228341815) (lf 4228341815)) (node (lf 1035953273856082082) (lf 630578716770140168) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 136351656763446) (lf 891820483057057824) (lf 136351656763446) (lf 136351656763446))) (node (node (lf 11476983971) (lf 1080962875072053300) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 1130488177992351752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1648379043718709350) (lf 8781650052977196253192) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 774702702684110872) (lf 1071964475802632260) (lf 774702702684110872) (lf 774702702684110872)))) (node (node (node (lf 9463472261) (lf 1080947481909264408) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 136354877718586) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1130496975293464602) (lf 14966972615) (lf 14966972615)) (node (lf 17248952513) (lf 7453277320681902964756) (lf 17248952513) (lf 17248952513))) (node (node (lf 10134659219) (lf 819749694074175532) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1117015866312753224) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040009) (lf 138001058709546) (lf 2040009) (lf 2040009)) (node (lf 3187075) (lf 882790193923620890) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 8265006135112823734324) (lf 6107389979) (lf 6107389979)) (node (lf 141300197744817) (lf 8486529214475047567450) (lf 141300197744817) (lf 141300197744817)) (node (lf 56631493189671) (lf 7674521149379438624776) (lf 56631493189671) (lf 56631493189671)) (node (lf 954873081494143048) (lf 7010555471708161441828) (lf 954873081494143048) (lf 954873081494143048))) (node (node (lf 15369281699) (lf 8412616117599299239990) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 1103496267042521096) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194289) (lf 6125012663782550487052) (lf 16175194289) (lf 16175194289)) (node (lf 1116991673835356184) (lf 8781560010671462629438) (lf 1116991673835356184) (lf 1116991673835356184)))) (node (node (node (lf 145137145552900) (lf 7084369465202851627036) (lf 145137145552900) (lf 145137145552900)) (node (lf 16040452263) (lf 1117004870659440704) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 138000520839200) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326217) (lf 693636808134836246) (lf 3326217) (lf 3326217))) (node (node (lf 83417800140907063963435012) (lf 1116998272247398444) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 136352864649288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 1103496269726875696) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 83572212875288) (lf 747687700647411744) (lf 83572212875288) (lf 83572212875288))) (node (node (lf 10537353364) (lf 8043735278220454035508) (lf 10537353364) (lf 10537353364)) (node (lf 14161600707) (lf 1026943867457142880) (lf 14161600707) (lf 14161600707)) (node (lf 1892581) (lf 999873890375434248) (lf 1892581) (lf 1892581)) (node (lf 1008922873824018516) (lf 999900283486847014) (lf 1008922873824018516) (lf 1008922873824018516))) (node (node (lf 161631833481250) (lf 8412724203990356328502) (lf 161631833481250) (lf 161631833481250)) (node (lf 14027399305) (lf 1103486371706159116) (lf 14027399305) (lf 14027399305)) (node (lf 2023669) (lf 1071933684510359564) (lf 2023669) (lf 2023669)) (lf 7379562404179991855128))) (node (node (node (lf 1207006484530044932) (lf 8412670146501176623132) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 132503030833297) (lf 8855464081656258527296) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794259) (lf 1130494776941264932) (lf 1794259) (lf 1794259)) (node (lf 3227943) (lf 7674584207470803320854) (lf 3227943) (lf 3227943))) (node (node (lf 117108525670533) (lf 8486457131592242069548) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526425) (lf 136353132920908) (lf 12953526425) (lf 12953526425)) (node (lf 53332622835744) (lf 1130514570298343492) (lf 53332622835744) (lf 53332622835744)) (node (lf 1008900883859898412) (lf 936842186350477344) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 4362346521) (lf 1008905279691817012) (lf 4362346521) (lf 4362346521)) (node (lf 117111478853827) (lf 1080989263351119972) (lf 117111478853827) (lf 117111478853827)) (node (lf 60480320979018) (lf 855785093397463048) (lf 60480320979018) (lf 60480320979018)) (node (lf 136355549110384) (lf 855785096081817648) (lf 136355549110384) (lf 136355549110384))) (node (node (lf 12416589989) (lf 1035933474257109050) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 1130507970007253012) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 7674701295563557027852) (lf 2040053) (lf 2040053)) (lf 900803496814116888))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1117004867975086104) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1351817) (lf 1008916274136809530) (lf 1351817) (lf 1351817)) (node (lf 43985633099844) (lf 1103512760522489876) (lf 43985633099844) (lf 43985633099844)) (node (lf 8523800631) (lf 828744804740546580) (lf 8523800631) (lf 8523800631))) (node (node (lf 112710479093893) (lf 8265123215508996046876) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1117019164310814784) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1103486373316771876) (lf 1744981) (lf 1744981)) (node (lf 3244331) (lf 7674611229068567592982) (lf 3244331) (lf 3244331))) (node (node (lf 7822230220957885309074) (lf 8486484153190006341676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 32439015923739) (lf 8486484175180238897236) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589668560) (lf 1103496271203270726) (lf 140752589668560) (lf 140752589668560)) (node (lf 94567329153068) (lf 107764488110112) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 53330676293661) (lf 8855464075059188760628) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342661) (lf 136354877915238) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175177933) (lf 999900281473581064) (lf 16175177933) (lf 16175177933)) (node (lf 7379400274593406222360) (lf 7305793455477668479024) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 7158066364012550996100) (lf 8412724187497681911832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 1035947767908483130) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707800064226900869260) (lf 1130512368188047382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007277) (lf 101165002129428) (lf 2007277) (lf 2007277))) (node (node (lf 1695919) (lf 136349911695388) (lf 1695919) (lf 1695919)) (node (lf 3557179412) (lf 954873079279550536) (lf 3557179412) (lf 3557179412)) (node (lf 1630359) (lf 1103489671985922086) (lf 1630359) (lf 1630359)) (node (lf 3244363) (lf 8191237156723686408214) (lf 3244363) (lf 3244363))) (node (node (lf 84122774184073) (lf 94566456573996) (lf 84122774184073) (lf 84122774184073)) (node (lf 12886466742) (lf 1117019165652992084) (lf 12886466742) (lf 12886466742)) (node (lf 6778552356) (lf 7231790284410349322248) (lf 6778552356) (lf 6778552356)) (node (lf 119856096297018) (lf 936857579513495584) (lf 119856096297018) (lf 119856096297018))) (node (node (lf 1351717) (lf 1035927976698921014) (lf 1351717) (lf 1351717)) (node (lf 1468229558448218178) (lf 1130496974085505032) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1080995317645164718) (lf 7010429357724455305228) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 8486276976612030644248) (lf 936859785516154954) (lf 8486276976612030644248) (lf 8486276976612030644248)))) (node (node (node (lf 11074117765) (lf 8855211860285916020764) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907596) (lf 136355548889146) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 1130512368456482842) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 819749698637578284) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 1117018065336041544) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239449) (lf 1130514568553513002) (lf 15101239449) (lf 15101239449)) (node (lf 819738704393715736) (lf 7453223280784909303834) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 119857170497674) (lf 7527172400960118521908) (lf 119857170497674) (lf 119857170497674)) (node (lf 140750441922736) (lf 1035947768177016922) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040911075) (lf 7453178234893030866952) (lf 16040911075) (lf 16040911075)) (node (lf 1026930675263766600) (lf 1071957877390688292) (lf 1026930675263766600) (lf 1026930675263766600))) (node (node (lf 11611185285) (lf 7822338321638029361206) (lf 11611185285) (lf 11611185285)) (node (lf 13490512069) (lf 1130488178260787212) (lf 13490512069) (lf 13490512069)) (node (lf 17248952529) (lf 7305604284502109274124) (lf 17248952529) (lf 17248952529)) (node (lf 7822239225953552613400) (lf 8781650085962545086532) (lf 7822239225953552613400) (lf 7822239225953552613400)))) (node (node (node (lf 13490004101) (lf 136349911302172) (lf 13490004101) (lf 13490004101)) (node (lf 167130062790700) (lf 954868682575216704) (lf 167130062790700) (lf 167130062790700)) (node (lf 8265082710607389065360) (lf 134703462531104) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227925) (lf 7453178242589612261398) (lf 3227925) (lf 3227925))) (node (node (lf 117108257235091) (lf 8412616112101741101100) (lf 117108257235091) (lf 117108257235091)) (node (lf 136901614297269) (lf 8855392030659290234956) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 134703463465030) (lf 1826911) (lf 1826911)) (node (lf 981870490002604060) (lf 909817289648668704) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 270359) (lf 8855392017465150701620) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 136354475098208) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 828753600028393480) (lf 1892553) (lf 1892553)) (node (lf 1008926172627337306) (lf 7674737338654227218470) (lf 1008926172627337306) (lf 1008926172627337306))) (node (node (lf 15503581351) (lf 1026920779055136822) (lf 15503581351) (lf 15503581351)) (node (lf 1486246156249423938) (lf 1130512367516958732) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2056439) (lf 828759097855049740) (lf 2056439) (lf 2056439)) (lf 8855301930079440338968)))) (node (node (node (node (lf 1335429) (lf 8486457120597125791768) (lf 1335429) (lf 1335429)) (node (lf 1515657) (lf 1080973869248479290) (lf 1515657) (lf 1515657)) (node (lf 114912724082885) (lf 1103472078725873686) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023655) (lf 693635708623208468) (lf 2023655) (lf 2023655))) (node (node (lf 7526974222789667537028) (lf 8855419025868775440412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187603) (lf 1117024661869035584) (lf 3557187603) (lf 3557187603)) (node (lf 46734747664404) (lf 1103490771363348516) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244337) (lf 882806692101259286) (lf 3244337) (lf 3244337))) (node (node (lf 1237015) (lf 981879285223211052) (lf 1237015) (lf 1237015)) (node (lf 32438948806682) (lf 981901275455766612) (lf 32438948806682) (lf 32438948806682)) (node (lf 6778806339) (lf 1130517869235929162) (lf 6778806339) (lf 6778806339)) (node (lf 136351522578484) (lf 122058139484192) (lf 136351522578484) (lf 136351522578484))) (node (node (lf 2617548835) (lf 8855473082258443518004) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 136355549003888) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 7674701293364533772296) (lf 15906480301) (lf 15906480301)) (node (lf 8412417942723020161048) (lf 891817192172601406) (lf 8412417942723020161048) (lf 8412417942723020161048)))) (node (node (node (lf 2483101701) (lf 8486529178191163850776) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 1035951066443415610) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 1103503964563554326) (lf 14027448523) (lf 14027448523)) (node (lf 69826908110910) (lf 909808493555613716) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 14026940557) (lf 8043591158634331406380) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 8412697192288196706376) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843413) (lf 1130514568285077542) (lf 1843413) (lf 1843413)) (node (lf 3293521) (lf 7674755344256643710998) (lf 3293521) (lf 3293521))) (node (node (lf 12416393367) (lf 819754095341912116) (lf 12416393367) (lf 12416393367)) (node (lf 1581121) (lf 116556689129556) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 5682272789415183171592) (lf 125909316706469) (lf 125909316706469)) (node (lf 16644137018) (lf 1071967769371164704) (lf 16644137018) (lf 16644137018))) (node (node (lf 10773132750418740527108) (lf 7379562420672666271798) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893165251) (lf 1130507969201946632) (lf 13893165251) (lf 13893165251)) (node (lf 7584202832) (lf 675616912067182604) (lf 7584202832) (lf 7584202832)) (node (lf 7379508360984463310872) (lf 1071978769453793374) (lf 7379508360984463310872) (lf 7379508360984463310872)))) (node (node (node (lf 13221798021) (lf 8412526031313100505116) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 8412616123096857378880) (lf 11879702695) (lf 11879702695)) (node (lf 1513271052884082760) (lf 1130534358689366042) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 3318163) (lf 7674701299961603538964) (lf 3318163) (lf 3318163))) (node (node (lf 46730922074131) (lf 94565114003500) (lf 46730922074131) (lf 46730922074131)) (node (lf 100617327796375) (lf 1117019164847685704) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1130525563669954602) (lf 1794139) (lf 1794139)) (node (lf 981868290979348504) (lf 855785094605422618) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 15944730714125) (lf 8855337974269622157364) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1080983764853407834) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 792708304429383688) (lf 16040911047) (lf 16040911047)) (node (lf 136352864723016) (lf 8191237164420267802660) (lf 136352864723016) (lf 136352864723016))) (node (node (lf 15369281669) (lf 8486457137089800208438) (lf 15369281669) (lf 15369281669)) (node (lf 14027399365) (lf 1130493675819008012) (lf 14027399365) (lf 14027399365)) (node (lf 974947) (lf 765688905285763084) (lf 974947) (lf 974947)) (lf 864774695634288664))) (node (node (node (lf 1269899) (lf 8486367050803601473564) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 1117012567240949824) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609772716176) (lf 134704133701664) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3178789) (lf 882787994900365334) (lf 3178789) (lf 3178789))) (node (node (lf 86321931657349) (lf 1117002670293975084) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 1117012568046256204) (lf 12416639129) (lf 12416639129)) (node (lf 15101321423) (lf 134706147819630) (lf 15101321423) (lf 15101321423)) (node (lf 136349911932956) (lf 855775192826560544) (lf 136349911932956) (lf 136349911932956))) (node (node (lf 516123) (lf 8486484157588052852788) (lf 516123) (lf 516123)) (node (lf 46734412161093) (lf 8855473108646722584676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876169) (lf 7674593206973476683784) (lf 1876169) (lf 1876169)) (node (lf 136354475335776) (lf 909828291207708714) (lf 136354475335776) (lf 136354475335776))) (node (node (lf 12416508069) (lf 100064014712886) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 1130525561656688652) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 891813890684928012) (lf 2056419) (lf 2056419)) (lf 7822320290746845429784)))) (node (node (node (node (lf 1335431) (lf 954846692342661144) (lf 1335431) (lf 1335431)) (node (lf 1342104577746755618) (lf 1080976068271767610) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 112713566560397) (lf 1130496975025029142) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105593) (lf 7010456383720266088468) (lf 2105593) (lf 2105593))) (node (node (lf 1187979) (lf 8855446047466539712540) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 8486421118188385828936) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 1130517866685792292) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227973) (lf 999900282413105174) (lf 3227973) (lf 3227973))) (node (node (lf 12282175639) (lf 8855464070661142249516) (lf 12282175639) (lf 12282175639)) (node (lf 4362592311) (lf 1117015867118059604) (lf 4362592311) (lf 4362592311)) (node (lf 15369789603) (lf 1103512765488545886) (lf 15369789603) (lf 15369789603)) (node (lf 981884783653765174) (lf 909831583300042784) (lf 981884783653765174) (lf 981884783653765174))) (node (node (lf 11476967587) (lf 136351522308148) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 1103464381204840456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574827) (lf 7453367386077380771848) (lf 69826572574827) (lf 69826572574827)) (node (lf 1116978479695626264) (lf 909834889216999492) (lf 1116978479695626264) (lf 1116978479695626264)))) (node (node (node (lf 4630618117) (lf 1117019161626460184) (lf 4630618117) (lf 4630618117)) (node (lf 24741830492172) (lf 125352782102586) (lf 24741830492172) (lf 24741830492172)) (node (lf 13893198023) (lf 137999044313114) (lf 13893198023) (lf 13893198023)) (node (lf 17249018081) (lf 7305658332095684329492) (lf 17249018081) (lf 17249018081))) (node (node (lf 936845489248239752) (lf 8855247897879028072492) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1098977826827436180) (lf 8412724213885960978504) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843401) (lf 1130525563401519142) (lf 1843401) (lf 1843401)) (node (lf 3244399) (lf 765696601867157530) (lf 3244399) (lf 3244399))) (node (node (lf 1269787) (lf 136351521914932) (lf 1269787) (lf 1269787)) (node (lf 4362469408) (lf 8412724223781565628506) (lf 4362469408) (lf 4362469408)) (node (lf 1892455) (lf 7231799291609604079624) (lf 1892455) (lf 1892455)) (node (lf 105562445430848) (lf 828755800930730020) (lf 105562445430848) (lf 105562445430848))) (node (node (lf 10773348927599370608644) (lf 864791191127326774) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8486430125394151096454) (lf 1130512367248523272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194349) (lf 7305586270103599759372) (lf 16175194349) (lf 16175194349)) (node (lf 8486313005409049673752) (lf 8781532989073698357310) (lf 8486313005409049673752) (lf 8486313005409049673752)))) (node (node (node (lf 1368199) (lf 1116991674103791644) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 900825487046672448) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 137999849668640) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 7674737328758622568468) (lf 3227913) (lf 3227913))) (node (node (lf 46730922074117) (lf 8043645201829859950636) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 109959619362888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51683154083866) (lf 1130507971886301232) (lf 51683154083866) (lf 51683154083866)) (node (lf 1080947482513244184) (lf 936849887898239002) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 17594132365324) (lf 918833287144243252) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161584323) (lf 1080983765792981082) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 891787497707929608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1008918476045942860) (lf 855785095410728998) (lf 1008918476045942860) (lf 1008918476045942860))) (node (node (lf 125906229436549) (lf 8486484158687564480566) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495625) (lf 1130496974353940492) (lf 13490495625) (lf 13490495625)) (node (lf 811059) (lf 891789696731185164) (lf 811059) (lf 811059)) (lf 83569997725720))) (node (node (node (lf 42334217805837) (lf 1117002669220233244) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 1117015865775882304) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 134706147213344) (lf 14698586323) (lf 14698586323)) (node (lf 3309861) (lf 999881586956828694) (lf 3309861) (lf 3309861))) (node (node (lf 117108257235077) (lf 8043735273822407524396) (lf 117108257235077) (lf 117108257235077)) (node (lf 136902151184565) (lf 1026932873683042380) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332689952801) (lf 1103496270666399806) (lf 53332689952801) (lf 53332689952801)) (node (lf 918828891043889196) (lf 936839987327189024) (lf 918828891043889196) (lf 918828891043889196))) (node (node (lf 778303) (lf 981883683269722164) (lf 778303) (lf 778303)) (node (lf 55531042021381) (lf 136354743533668) (lf 55531042021381) (lf 55531042021381)) (node (lf 2040009) (lf 7231916385199915925512) (lf 2040009) (lf 2040009)) (node (lf 136354877988966) (lf 7453340383171314171946) (lf 136354877988966) (lf 136354877988966))) (node (node (lf 1450151) (lf 954868679756480570) (lf 1450151) (lf 1450151)) (node (lf 981897982156300426) (lf 1103473178103300116) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859763) (lf 1071957875780075532) (lf 1859763) (lf 1859763)) (lf 900803495471939608)))) (node (node (node (node (lf 1597579) (lf 981868288764755992) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 1080980466318344250) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 1130507970141470742) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105595) (lf 7674539170375017906196) (lf 2105595) (lf 2105595))) (node (node (lf 1433739) (lf 1035913683316555804) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 918844283602698312) (lf 12282388627) (lf 12282388627)) (node (lf 1827015) (lf 1130496976098770982) (lf 1827015) (lf 1827015)) (node (lf 3293511) (lf 7453340372176197894166) (lf 3293511) (lf 3293511))) (node (node (lf 18143619768341) (lf 1117019162968637484) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705591) (lf 1117018066141347924) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 5682263782215928414216) (lf 1876069) (lf 1876069)) (node (lf 136351656796214) (lf 936856480001851424) (lf 136351656796214) (lf 136351656796214))) (node (node (lf 12013854883) (lf 136351522471988) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 134699301470216) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131957436235982) (lf 5534689831825006821388) (lf 131957436235982) (lf 131957436235982)) (node (lf 7379472332187444281368) (lf 909835988728627270) (lf 7379472332187444281368) (lf 7379472332187444281368)))) (node (node (node (lf 10000343173) (lf 136349643423768) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 126452293746746) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1130500273828397082) (lf 16040714439) (lf 16040714439)) (node (lf 17248821441) (lf 855785094202769428) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094675) (lf 7084369473998944649260) (lf 10403094675) (lf 10403094675)) (node (lf 531458844581576726) (lf 1008916276150272072) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1646745) (lf 1103486373719425066) (lf 1646745) (lf 1646745)) (node (lf 3219847) (lf 891797393312579610) (lf 3219847) (lf 3219847))) (node (node (lf 120407060603027) (lf 8486367063997741006900) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695665) (lf 1026940568922259546) (lf 141300197695665) (lf 141300197695665)) (node (lf 65428391780423) (lf 8191029983444245594120) (lf 65428391780423) (lf 65428391780423)) (node (lf 981894678989979720) (lf 855785095276511268) (lf 981894678989979720) (lf 981894678989979720))) (node (node (lf 99517413499043) (lf 8486403093894271664182) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453641) (lf 1130517864806744072) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419363537) (lf 6272586616372495335436) (lf 141303419363537) (lf 141303419363537)) (node (lf 810731504266543128) (lf 8781587032269226901566) (lf 810731504266543128) (lf 810731504266543128)))) (node (node (node (lf 145140366778372) (lf 1116992773615435804) (lf 145140366778372) (lf 145140366778372)) (node (lf 16040583343) (lf 8265096213702441074752) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353741) (lf 16443179040) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178765) (lf 6272586621870053474326) (lf 3178765) (lf 3178765))) (node (node (lf 83418980732527781374738436) (lf 864785694911365164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 8043735291414593568844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 1103503966308384816) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 774704907143184412) (lf 101166075904032) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 10537353356) (lf 8265096207105371308084) (lf 10537353356) (lf 10537353356)) (node (lf 15235342531) (lf 1117018066946654304) (lf 15235342531) (lf 15235342531)) (node (lf 16712081639) (lf 1071931485487104008) (lf 16712081639) (lf 16712081639)) (node (lf 1008922874092453972) (lf 7231979452087373643814) (lf 1008922874092453972) (lf 1008922874092453972))) (node (node (lf 161635054706722) (lf 1117015865104793654) (lf 161635054706722) (lf 161635054706722)) (node (lf 1646729) (lf 1130507969470382092) (lf 1646729) (lf 1646729)) (node (lf 2056437) (lf 828752500785184780) (lf 2056437) (lf 2056437)) (lf 7822284261949826400280))) (node (node (node (lf 95118293082253) (lf 8486457122796149047324) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460881) (lf 1117018064799170624) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 1103475378200330276) (lf 1728707) (lf 1728707)) (node (lf 3309863) (lf 828753600967917590) (lf 3309863) (lf 3309863))) (node (node (lf 117110136348821) (lf 8855392013067104190508) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 1117024662674341964) (lf 16711688377) (lf 16711688377)) (node (lf 6510215200) (lf 1103496271069052996) (lf 6510215200) (lf 6510215200)) (node (lf 1035922481624170540) (lf 855780690384781344) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 6509830169) (lf 8855446060660679245876) (lf 6509830169) (lf 6509830169)) (node (lf 117111747289283) (lf 136354743697508) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320978986) (lf 882806691161735176) (lf 60480320978986) (lf 60480320978986)) (node (lf 16644137086) (lf 909828291610361904) (lf 16644137086) (lf 16644137086))) (node (node (lf 11879620745) (lf 105560230330426) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 1103489670777962516) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 8781505939988143390732) (lf 2007269) (lf 2007269)) (lf 7822338305145354944536))))))
set_option maxRecDepth 524288 in
private def p29280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e630e864f0ac608e45a3464f8c3a2d3c11cd06709a230ea0f0c61d1ff240a462484ab02f705c46894127a05230d460d87070c42187c2f785e70aae193c093817b00da0784114822b0dfe08e42e6856b015e40bc35a857b042a34146498a0b008e081c0488bbb083a0ef467e46b5959616745b686b50d6e192432586a50cfa419c6568caf06a20f9c1b885268dff08ac30f861d1986099410a8a83168e04f461c8205069108e68308b8083c305ec09387070bce17bc2ab9029186a306c310861f03c230ec0ca90670cf219ec32286490d161a1410c857b189240bc2e68c4b0b5a41b20f0c621024e084c11c8245034e07240bd864f0e0e179c2f78557186a306c30f861d0dfe173445288cd03c216b46618cb3032a419c33d86490d0a04f410c859716990786036861d11422d2451d808b07ee029c0f048cd8c3a41ac68746ff8c42049c1098239048a069c0e4817b0c9e1c1c2f385ef0aae30d460d902f114a32bc0ca90670cf619243428219042e1bfc30e8597027a2d32452c61d0af62b2c51c8b4716da04ec293889f06e2022c57c46ff995e3fd4833423982f6049c38385e70bde155c8148c350c42187c30e8907119a246c48e857b0b9a40bc09e8c4882f7049c38385e70bde155c8148c351836188430f861d207e057c452822d120e233411c891d108a029c2e6813b0dfe30dc0bd8912914b2f1c0b28bca8dff187437f8907119a246c48e88450af6117c09d83f7189108e630e8907119a246c490859703c1049e3839029024e04e461e816518b104e60388257044608e481f41278c3e049c12b8329065a0b241a441278c9e1c1c2f385ef0aae40a461a8c1b0c42327c61e8c5d0166049c09c8207048a32040c781df0cf2191434588a517ae332e1188268914b01b401e808c8273330c09c889f0b2e2292661ca3f0b2e28e2450c61d169228ec09d88a0824f0154661806b024e0572661c03d007e058262ecc35198a193c38385e70bde155c02a8c1b0c42187c30e85cd199616b45a48a3b159a07841dd809b198604b462e464f8e0e179c2f78557205230d460d86210c3e18741dc905b207e31e43278bd7193e30f46629069174e0f742e68ccb0b5a2d2451d813b02be2282834c02b209e017c0ef8653000a191434c83a68c9f40a482d903f07721c1c2f385ef0aae30d460d861d20d241c43278073085e0fdc22d9075045a247648d89210b2e247283acbd317ce2e4c839d04f20cd416e1dc87070bce17bc2ab9029183630d41ef907320d2193c817c42f205d193e30e864f188e416c682464fa0ea419c33f904f0c9e2eec34f9064a0eb187461d905b195d413e33c867f0c8a193c329869f209d41ce383823900da179c2f78557205230d460d8c9f198a2e9c83980af20ea029c8178cc706a20e9c34c869f0c8a193c329867f00be00040ef5075a05230f402a80a90866333e0b88ccea0e7188430f85cd20e508e6036825704460cb411c82c9042141ce30e8c3d199641ae2d68b49027a28ea827d04f00bd1a7635d869c997b095c65e41e1a0520ca4196832f057609ac34586450cf20784835507187720f74834506f8cfe1acc34f50698bce17bc2ab86210c3e1734834506d970228ec10a8268a0d3187483485ad17022d2451d821504d21a2c322867920ce41ae09e8c3aa0d332cc68490670cfe193c34f83a8a0cf06540ef506586a20e9a831c54320b940be036861d205d418610a8a3aa0bf187c2f985e705b60d24193505d86a20eaa82dc57b147204f45a34c5d808601aa60dcc1b205230fc0b28c5ca05301bc8144c1b9836059c62e470784b6410a37fc7070e02166c37f505980f2099c82bc66120ab1afc346505380e610bc05446918c9e1a42828d051189a05d4604505182da05c4618504f80060e9a826cc3d02da305a825c6a507cd19ae35e866a991b32345d183bd192141260ce8226a06740cc33c504784b60b6a822c6bd0cf1410e30f832d065241061748348a07f188481ec247049601c412b8197044d40ee35e8698a073187481bc06f028540d619682510691409e2f985e700aa015c16d9026a0671af432950318d7e199263cc07118f140be20983f6a05b14342be50298c3a40a263cc257044530d663c861d02ca059c6278c3500de40a2815c19503b940a60628146a04f028c196502581360cb2811c34906514086302862ea03f1114211501d839a3fda80dc61d203301bc0a341a184be0ca20cfc19f034217ea80bc11705b54056040842ca02704ec0a9500f8c06403a808c2630665403e14b82b4a01b3fa4013500b8c0e18c2804c1890669401e06682a6a00b061c19a4283a00217ea139c28304e602a2801c5b70c51400601080230a393ffe040815e843f095c10f4ffd84aa0882237c58b071a108a232c465013a11ba7fdc2af0182040a7fcc073086e0d6c1fd4ff78c060bcc1594ff584d23fce33c8ff18d7a1a2a7f7c09d09e53fb61db85538a92154c2fd4feb814202940134fe98332066c2fd4fe7888202a27f2c0bd02093f8e219846c9fc3094c2d34fdf8c7e18a27eec07306aa3f721e8c05301660f440354fdd881e10bc1f94fdb88fe12042fc85e305663f660eb81c3004d3f5e2f885e30c513f562c7862889b30f8c26c4fd388f211ec0134fd184ca16d27e7c29106260c227e6c19d04aa07aa7e5c26504653f26224844d15e1) (ReplayFast.packedGroup 6 0x1aa681485f30bce187c45245df8be6179c2ef883d1fee0b6449745df8bbe17cc4a089b705c60aca190c2290c3a187c3108c3d00e20894111800f004a065c0ce809b014e093412c83fb187230ec61f8c4f189208c40ee8bc70cfe024435983fd0d520f9c1a78c45083a312c2e685ad06422e2a48ec1f705ad1996332891d040a310248ecc39045630fc489c20b188119961888665063e0c4c54688cd0c3e082c1a348cd8c3e0d12332d0290622191418a90290be6179c30f8665114b0b641a289b68cf313a427d4665a05219944db82ff13d919962f985e7052919162f985e713de0b6414ac1f905bd03762ef85f306160c3414a8291051603744f7899905c60ad43248c431142229206ec0dd03da19145ce8c410412080c61f822b187107b662190290287307c0b38c6281bb23346218c632052307c091890f00ba194c32a86bd0d7e19e4332902b194a03745ef822f045a32240f68cd681bb01bc30e890917fa03740a48142921301bc30e8908921f01bc30e802b005a2f7c5fe8909817e05640a248cd91421914452c329188220f617482f3125d19164508645107a0ca2450c25f04a2049a41ed0290c92177c2f985e718360a041388339065a0ad416d81e9132a16844c686ff8b3230d235bc291063e0c2a345cc3d0af63122322c6450d151ad621a80a88d17098c093861f06920682325c2c90659192605f901a8c8b191412f81e08a8301542a0464584c6049a2cecc6d02ce30a22a0c2c9023514fe14582a48a7715046048165181912ae62c816502ce30f48148c16860f1af4341413d8d7619f209cc6bb0cad049e09c81270e0e417c102813c83c31984194413d8a760c1c0938c3518361874107813d1ff230a46498bbb031e00bc0f084ab04d2165429f44ab8d1e192c32b84aa83c308a41158c79198d04f61078307186a306c38386210c3e17bc2f38557027a324c6488ba30a8607842e68c970b5a0efc5668577170907865d18c910c3a40bc7ee8bcf191a41a209ecc35024e0c1c2ce8707031e04f45dd81e1005e14fe0ef86790c8a194c255c05d024631b209ecc351836049c183859d0e0e193c29d86210c3e187403986490a8616542cd8bb70d161734222842f0a7e0fec1188023027a406c255468b8d1620f2324c18f0e0e179c2f7855703be19e432286530c922edc017805d0d17048c63446498cf21914345865f00e6306c30e86b50d6e40bc2178fdd17260fdc5d98231006e192235bcc351836188430f85cd177e16b4134906d045231e45d346b58cf2191432f8653005e413c02e83bf077a048c63880730c3a40bc2178fdd17c60fdc118864987fa01f22cec61d185230445cc8c27031e150c0ef904f077e0ef46168fdd184514ee38385e7060e167419385f3024e0b6c29d86b50c92331a35ac61d00e60ca4053825707f6008c80d904c8c93095c194459d824e1c1c2ce86490d6a305a324c59d024e1c1c32446b584ae417c330c2e9065919262f985e70c920b6c65e832c8c930ba419682570c91167638381270a76417a29fc61d00e63fe41fb8be70826342229dc1270e0e14ec60a816718ad14ee60d8205024e14ec1158c1102ce1982183cc350b3a15ec29f83070272306c0b3853b045619861028c528a77065429d464f85fa0bbc193459d8a7e167463c864982ce31622cec3070c42167410282448b3b40fc036853f04ae089c010901b0a83059c0b68c368a7f0c1c09c8c35024e306c29f8c1700e2095c1138021181a406c0b28c088a7f1884109857b032a08146088245045608e410c89270b32134e342905504d10c1e383812720bd086e016805c82731c1c62b8707024e059c60a41278e0e04e409341e1995e150c6824127824e40a461a8c1b0e0e188430f861d0b3a0c1c25581e1195e01cc10d85950b36134c2e6902f085e3f745e983f7195208b401b83fd04d2415c03e45398d7e1982269c61d0a71086e3838c1b186a134c383861d1836188430f853f04d21a2c322821b12122d3c81f902f0b9914fe1158c7d040a3282269c5ad0b3232cc817903f17a608b449341e1986a1c1c8148127060e12ac2ce81e1186a150c0ca8c1b1a0a134c09e853b84321a0c34286450c921a2c33d902b05760c9c1978266827b30d430e85950b3614ec817903f121e04f4469453b8c42187c30e85cd0a732d5c09e8a4889a730d42a18c1b0c42187c1168be7205e173468485ad09a6166c10a8a4889a718745a7813d148112ae30e8c3b1892150c7fc8c46860f40a40938707186a0c1c61d8543094e311a183cc350b3a049c383831109a605c465b84ab195a14fc29c857b060d086e341813d0435134e61a859d0af6049c18885410a761ad4183c64f09a618c42ed83071489193e30e864e8d6b049c61a859d0af61874268864f96a616645a7857316a116768148127186a1c1c64f8c3d0a861674662417b808e0232093d0290e0e049c0bd8139187a16762558cce827301c412b82230272188430f8207041e091412b902282f7049c2559029186a306c383817b03c215ec11c8c3b02e232da11cc19520ce086433d86bf0d0905ee255861d1ff240a4114822b045a08e42d6859d02f631222cec57b0b3a05c40b58c368b3b2fbc64d8cb71a2a01b402380af0122419c1fe841d0cf6340c324834f209508e6255902903c215ec2ce86b70c9619f411c9067196d)) (q (ReplayFast.packedGroup 6 0x128c0b88f2c93ff249c7858359040a3b9a4f7cfe903b126de1a983b686b308ac1ac49a98c0617f4181492f817a046a493c9271ab1134e2698218924f083c785491d86a60f1c1cd491b8a660e6a450c1651de91a1e1a9839a86b3064401782190d0e01721abc35906ae17ea35fc25f06551af601a823120b11aee1b88449080d1ae60b28f1685bb04f40ee42d585aa17b416e46b3a0de0e9a358c0591fd9097602c825c8d47112c20346738d7619ca333c6bb0ccd190e35e86428d2b1af435146778d2a1ac2338c6b30ced19b635c866c8c8f1afc32346518d7e19c2003c651000d193632680068c8f191c00346438c86001a0f0c8a103c1218e0388ffc843f01c410f468580963fea1f9c07307e502560368094812301b404842b78c060ada1fac07307e90fe603983f883d7015c0f5422780e2089a110c0710441088e0388222844b01c411244df8c3a137a270c61d09c1138e30e84e289bb187426e43b780b20eda08dc055023501ae029806a811f01b4047408d80da0232049c06d012514d62ff8534892f180424b42b58c060ad215cc60305710ace30182b2828301bc0a0414580de0512272c61d09c904a6094868490b7015c7e646ff8dfe3c5c0b28eda8d071a0c10c47078b1618a237fc16f02d23b02345c2051d8d19fe2c782448cd30cc413345e78b1e108a2cec4f308fa138a29dc231006a01e2101c007040619fa1e8c02307390b4603781ee858f010c1e8425d816a10c405441ef816a10cc05441ed90b60c64431414784e202a206ec1ed03de096c19682d101ba097429d85e70872051a12ec1ef0e0e07b206ec1ed03de096c19682c70652187c1a4825d03da07bc12d832d05a209540a380dd0bce110461a425d83da07bc12d832d05a20954828825d0d1507be0f781ed0dfe049a255c6b90cd1037648e80dd095615ec2ce46ff83da07bc48d45e7a052179c0b3817518e9179e606816b186107be0f6891d0be6179c1288329065a0ce40f782da83db24740f68927123a1bfa493d02902e605a4606469f8d3e063c359867f03bd051e30e81468d172474345414780de40e40a38015017e02a40568162924740ec329492185de0b5a48ec921123a049c48e892112351a6632986bd0d320e92490c91d04a20ca419c816518c124760b7816518c51a9634d86bf0d490fde03983f69237097c82149138c3a0fee03983fa8faf0d441d2425d888209743eb490f85760cb2484c02b00f9236602f868782721a1a345c0dd0d16313a2f8c5e70be212b2467c1390d1d2336017805c918714dc2d448a5866209aa41ec4f708a51f5e2a885a88e57094419646898d661a22380c2530b491a86053846c8d2f1aec34b468d832e091a342c0bd0a8119f634a86a084ab01c412a46658272198a322c25106510a5659e83e315e50a4e80d80bf02c5098618a833282f701b4056823d02f509560ce8255044d080e359864c83df40a4620414385160a9a06ec0dd040619143329029028640a430f82610d0a19f42f985e70c420b7c16c81e5209207bc17482450d19098633e85f30bce1884197868d05260b7c16c81e520920982149c32f052a0a4c52246838d063fc41334685868e1a1237fc169186d1aa6145830e8d1b233c493831511b11a1614a89fe8cfb1884038806d048e1c02332cc370c8a05a4621464584061992130c1ef0489080e06e85f30bce080c45082610c8a40a419081e106520b6c13a828103d2248c2d086ff1235191606e82610406228433e8275050231e44918c3d03ee30ec11c85370c8919f606e82030c97228419442618406228449382750651080e10185f30bce0984621864b04ea0a54105891c8c9f082c16b464b84c2310c10185f30bce249c18a831f11b2230c174891c852b0a54189831f15190a564f78315136d09861059029040617cc2f382d904c209d44938295118509862f985e705b2080c13089b7151a0a5618f8ce284c317cc2f382d90406338c18a831313dd080e2f985e7148a233c13a826d13fe0ca4489902904160b6434240dd8be6179c06e8a4504060984450829520520c840f0832905b60a040f48a41147219162d086fe852b098410180dd188230dc450864f0412192c35487d684c3080c06e826112250a4e18c89a884c329142f985e72052082c16c89a9119a19f44ff420381ba29142f985e70cca0984814868d0406335c14a829313fd0a5630f834684071a3410189ff05fe290a101c68d205229142f985e704060a4e18c82951351080e11482932052307c6608645045608b46528c8917be06541018909043a2ebc5fe8687121e048432bc6bb0cae0172346d029148a17cc2f3861f06860b644ff8685935219f618c8ce284c3310461f80dd0cca310c3958a450452187430f883d0136029c1308c39045608c461e8bc7044a09640078c4f012218ac62684f30cfa2904132834713fd19f630f86210bbf117c2e6426181ba199461f883d0e5608a40f785df1876029c6218c3f148a30f41308195043a1a1c34286bb0d7e19f4346902b20ce0c6429b826b0b56167a41ec0dd0e5608a41118c3d0456081461c46a99812048c5ce46659142410a322c1ef03ea32241158cd6852701bc14945df832e0892190c8a106590a4e1128021203503762f985e701ba0c44332830f05260a4414583212052191418a85df0d5207bc41e82df136d) (ReplayFast.packedGroup 6 0xcb41a14eb58c7203742fe86290142025c039806d0aee15b42c8846d0e2a12542124e8580e601bc2704e5f889a16ba711c5bb08d9384e04f801d0e3f15940f54719889613e238ac07300da1c541ec83d308491c56050809700e601b400f800b0e2a0e6c212842b0e2f170423647158142025c039806d0b1615a471746e18e3e384c3708e170e2d1b8625987190dc2383c38a4e15888e0dbc7cc4e0f80da01bc0b080cd1a251c6638c801b001601bc0a4813b0966130438a86c7020a061406a8e0e9c2712e438f4da5863e318a6d1c3750a4134262b181ea8b0b161431446fd9c4e38540a68da48d8b1b7c362806f0dfa061475c431d85fe0c7239bc5871b450c163908d09060a1cda701c2891bd3034c1534de185120a9a375c07100de1bac10a8e5f1c26047c75b473780da01bc39b8d089b9f08bc1158de89b4f37841168f3c9b4701cc036845f08511b9e3738769042a1c8603887211b4605340a78e229b471c8403680711b46052c6e7476b80e601bc6d3431d8e5e0c7470186f10276385c3b54e11842a0f8c7088f769c071c7c1488e029c233a1415e8f529c0701b403782f30e1e401c0b04dbf8a1a08541f185829b7b11cc06c848c9b5b069c29f4da788ee138a18ec71f05220c7418547379b7a0af47018e5d02a236b2272c7371b92369c00d811b09ca36fa2a3c5470bf5139626086f105220c2c09d876b00e601bc23e84e50efe139c8054dbf8036046c260871e9b7b01b40378eb51c2205446de47379b4e006c08d84c10e3e0c7c3bf472180da01c40378dbf1d6e054470947118e6e1c8418a87109ccf144c2fd4e29842a15fa6e9c50d0a453426036806f1a0b34246828e29029e374a39bc313063e1cda684cd091d753916036806f1d7237040a88e149c5f11b42144e1d89d2135a70bc07300de383623e84e29bf7180c3144dc980da01bc0af4dc380da01bc0b04da78036046c260872e9a8f05440a58dc89a2b098c2d94d1388e61232687c4450b69342670b81511b8534160a5814d1b4d1c9e27487269a0701240484cfd8b36408266bc215061106960d181a50bf50fa61a883ab0d4a0fa2321c18f0c852e761a98b9c999f3c4c0a68ed8998f063c0d74cc585ea330e07a82b899830ffc2028dfa997b10543144041808201aa65bc59915b132ce5c7892b12462a42657c50d0a49248e132833287530efc49183a8842f08ac10b4cad8af60872654c02b194b100403d4ca18096042232bc6570cc5327e33280789937094419540c981924062649c6470ca932460c8822f042d323628c86110bf508660c8822b043132262d6826a989310dc6244c819c1a127c7044c7d84ae0c9263ac4af096e0e5a634c0ad0121318e10a85971ef53176285852298b309d41a44c5781e20ad2629c1c50565313e31c8628821b02fc0a04107821a00340834c4d8b2e18ba625c0af08d531261ad83b6988f1874314439f8c6a18a21cac39500220e7a622c0af0121310e024841706aa0e5a620c289054930fe2fb8534987b175c2904c3b88ee125a61cc1d3056d30de0458162986b0e3424b4c318c260b62616c1cd057130a631d8628984f0e3429a4c238c26045c16c4c1f8c7a0a041a447078bfe1c1a60dc18909fd305e07e8496982b145c28a8026982311dc26e4c0d88fa137a604c0ff056d2ff606d815497df0bf41a44be78bfe18a25f1c6010c512f7e13a834297af112c2044bd38a1a160a5e7c25706592f2e024808e874f0e9c491c92300bd2f1e01e808e977f13c45ddc47d09b92ede06281409767163c2154baf813a026c2d245bd8b7a0a125d3c0c902812e8e23e84eb09b9172e01b840500f9134e0a090370196137210ec22b0322134a104c0a708d1080e10181de83fb07f4104821d1d8204940918ed51c3a399c09481691db5087610e81fd0b9608225ccc08b02bd2d4e017805e8b97172c5a98ba3173204a47d4816b1e152e8e2518b9896a7082c72281251e152d3e28e85fa948b0944142490f86be0d742fd46b988620eda0fec1fd169e3dba345c18f119a40cc0ee4339852e0aca0fecb53043a082435c890f1daa094419c81fd1d8e1a2c466490f82ca09445228dd9005601743299045121e40aa522c0ad00da05c40b2825117323cb402a8a45169207bc21e8f2f1e563c942a183bf20e52e761e383b6948b015405446b98b9608741058ed48413087435c8209041a360c19c8251148a0c925ccc16514751ae610e85cb0413351c1048ed48b9705bc35c45c58b9617143144b938a1614925c5c02b00b92e06053846696af186c2664b539eb62d3e105821c83df09440f74b4d820a043406082b295070d341d2421d843a3dfc10e8a831edd29261ab839a85a7110452442cd85a60b342fd4b4984be3f9a333c6670cc52a0e10e8a831da92d1e202807a93ff0e6c2c58428843b087476681651e05249e21884669143171c2e08628843b087476581651df51bfe145830884830904314433b867618a2345c9ff0ca50d660128398843b228410786ff0622249c5418d47043a38740948e6702460d64345421d832a049410d8653208a0c1c0ee821d15f30a441854927924e3b02450c8a11d912a3601081d8950705944934a4984be169a522c2c902da34ea51cc229012127fe0ca904503ba0aec19249279e161bfc49389ff147238bc0948a3b82da39ca51cc1211ce6))) (q (q (ReplayFast.packedGroup 6 0x5fc02c8055036a32043b68d419d46048c78e4c81836a34bc2ac80551a7604940918c809a77016402a8e71024238b20dacd2f0782156422683b900b2015400c80091a76350425a81b5073635220dac1b50782016402a8d499d46059c78e41b581ba016402b8055036a3a040b38ef2836b14cc29585ff0a3e016402a8015002e1a2c6408e711d5a39ec01684a10932063c46685fb0caa196c3288691036a0a8c6a48e9d05820a826a4c05900aa22941058e888d1717fc02c8015002e05cc0b38f151dca3ca425084990d1617ec15d832705ea0a826a0c17f0db130d623a8c349a7705fc09986d89a4f355c0298d269a67136c2794d2f80b215640298d5700a61564693c05900aa059c69c4d1f8b1e022c2164559889a15640bf877a8edb04cc24a84cc8ab3111c1df876d0c7a16e41dc8d271a5e34cc2ac8d1e9a67015c02a80531a661c6e0b38d4c8ab311f4267805500a61c6c26d85591a823ad469d471b8146016402a80531b3a12b42a186130c1e0cac6c8871a8ab305fc00c80091a9212d41cd855902ce014c3bb85431abd3526267817f00a635246af8d591d6b0d4483186a507c9352636c81890e6934be1df805500a6352469881651a5d3526029816d02ce350a693c0a500aa014c2798d3f1a4e05b46a44d27802a40623b6c76d1a3f014c1dd8055077e346e69b81671aa934661a883e48ee311cc245476d803200241dc876d0ad60e6a3b6c3b90d961cee30080dd0c511c8e381870d03561dca384c7091a4234640a68d1e8e131c2468e814f1a851c260a8814b1a351b2e00c80090b0e14c41cc466780f6199c06f417f9d92186c0bf84b307720164029801900121b2c6c08eb51efd1b2e1dc8053003200241df83bb0e7513267bf8d8082ff05fc2bb86ca82ff186c00a8009023a1d74066817f1d960424264872302861c220bfc57702fe047430d80551db61c4c0888e6a874f001400083a68d971304365417f9d9205fc26085770ae61b5c365473b9d6a35fa0bfc6391d9217f402c805700aa014c00a8009023a186c0bf8ecb05aa409c2598109097a1cec3148f770ec21db43b883bb1b011dc60298d7e8edb0f040908e8e8ec301643b083bf078239423b0c05900a634a41dd8d268ebb01540298f528e77005408e800902120154029873b0e12036479e8d2282ff12cc30d8053003200242b6817f0aee0e6c3b087430eba3ea43b647618aee00640048ec90ada0e6c30d805500a61d8438981111a691d86226857300a61d843b88fa986e635fa0bfcec90ada186c00c8009097a0e6c7d4874302fe13ea7d4c0591eff0efc1e08f949eef0064004853107353dbe2c686289e4b036424846d78da2113436b4ecb8c1a0b9c76548cf919e09a277ac6050b3218b2764cef5097a3b247924f539e7a3d4c691805500a63d6e08f8d349ea7015479e80531aa13cf679e8123024a381a79ece27024239aa796cd3d023e34aa764c0a509e6186c30e85fd014a02647818ec89e57048c7874717814a026438b4f2581ba12f42fe861b1f563c5e04c80a51e0722842364d9180aa014c69f82bd1b213bee7d185431f5d3bd62608eb69dcf0c648054edb8e861b2c0c487329db3048c0928e0a9dab016402a80531d2236040918f089d9b16340e98c3f987e0aca765c05700aa0a5c16d4ec980aa014c74a8d8502463c3275bc4f90da13ad62b6839a9c47029404c8e229c8b413c0ef4e15831e077a34bc03d015601aa1bcc3ff07ca0de434b86a69c273fac1db4e0f887e0eda6f2c09d013616a261ec47f06c617ea4ffc159021925861f68bbe90fb022c2c78428909f02fc80c476980fe057a3b3c7670ed21e3c06c887c8ed3034c06d880c8ecf1ed442780d512c11d7e23a87578c2617ea3aac5d705511d4e1b987458a1a14823a0c2e5201d1cf61b885208df31be42ea857c8e6f057c0ae804501211cb628585208e4b01dc2064721987a0a9a38ac29b01da0ada37cc4e909a91bd62ca85110af91bce2c7808b048d0f4600683d08de30c6419a46ed8686098c2d846e98dd207f2375c06d00e216340e982488dd301b40388275038a090a373c1c505711b862fc82b283fb07f439781fd063a12e42b986f50e5a1ca405080970aee1c94236844d00da01c46f98f71045a08bc7c082011e8907f60fe84b90dc11b96039806d003e002c4ff84248dc307f46e486e1063a028404f80710e0a1bc437287370efa0cb43bf85a51b4a1de2372c75b00ee1b9410a87788dcb01b40388de483fb07f438286e10ef21b7c3bf46e38c1214442ed46df85221b1618f8cd6884f08c46f241fd8966385c25e871503fa1d7c3a287670eae0c16239836f091507f618e84bd03fa0c14259801f00161c541cb80a1012e119c70b84270d8a385470787548d8b383c3a044278e7a1d4c22384f8860b12cc0fe8639063a028404b83050dd212f4213846d0b920d22213c4f90dc601cc036801f0016113422386ed0dca15a42c3839b084d0c1670986e109ca027c00d800b09820414196830483fb385c18e84e51d6a1b143b48e1300e601bc03881fd0036002c26884b30982041472286df0dd61b02362c6e709661bcc36f813b09821b12379c4c1042a006c00581050e421ba427486f28dcf006c00586f90966130408286e69d6b18e42fe80dd00da01bc0b086291d6e3ad2763c4490b5d3ade18e809f0b86) (ReplayFast.packedGroup 6 0x366e00a8149032a05040a5805900aa059c7324d9582ce015402c816b1d5a140402a8059184a355e06e83b91e2d3556332821a9a4f01640298d26836b13dc0da4d4182a201ea694c5f5092d346e69684cc8edb016402984999aaa356c1dd8d56832b06543b084988be314143148625014a026420f8d1b08d1170602a80531a6e15661dd8d3c832b0ee4052809900b2015c02a80dd1a5217c41e081951eb238dc7408f67195604cc3b685051de6048c31488a108d2081410583fd083e366c7aa41959a52037402c81950b8215642828d4119ce18a26a0c50501ba01646a08c010c51350606e81331a8115662e08d2901ba0ee4702855900b2365471645599a5203741dc85589c0b05ac24c4d9582661db22e0c5f1078234a46ca8498832b17c41e08d29077201647288e05032a063c2e082051ea1170605280a30132016400b85c108d208142c782211e713946694849900b201540ba8e909c0b186c2f88031078234a424c83b9014a026402c8055040a082c6ca85c108d20ff42c5841f0af214dc70281751d11381602c805503be19ec29c81751cf61b446db4d9580b201540ba8eaa8da308c403e45f19a5217c424c80591f2a39446ca86d11e3a01647ca8e510266015475181230c311b4602c8fc3026601547518d2b09ee048c3684d959a5211141e14d29877a17c424c8d2902ea1262694c05502d639ba3b6c0a5013211b469488a08c3312e436c45f18932139c02c80550be2126430c876180aa014c0b581751a61186624c816b0932186470284950ec20ee430d876d1b2a0efc02a81751ce9381624c817500aa05ac7024e09867e18a230cc4990c32016402a8e089db7063c0ee4ecb842a3f3a75ac5990a891a2e02c80550bea17a4256461987721d8406e849502661a2c30c836709221d8a72dc59906324082704c1751c111d861dc86cd014a026400c80091cb6378c75a839b0ec23b2606e8ebf8a0a18a26cac5050976365275ac49900aa12540ba8e069cb701640298e5b092a348c72183bf1c8d396e24c80551cb605d474a4e5b8932396c1dc800900a6139c02c8055002a0efc691891b1aa213dc75f84bb1d6a042275fc0dd1eee1b3431486170edd396e02c8fa100a601646c08e5b1e113ad61598e9d8bf2395e2f684ac99f7341c1e08cfa9c1706ac1554de3814a026420d86cb08d11dee3bd82650e69366e02c80571e6a378c01786578462195c4844d1b801231145f3c5890c511b3600c80090c0217fc1cd44999c16014c36684990a02357402a805302ce34fa345c4951b291266366805500a6126469f81671ab912663458e0b0d9a12641dc80530a062f9c1dd8d1b0266131c06e8bab1d9235fa6cacd9b1d7d346e02a80531b2a346c6cdc4951eed34a600a80090c0634a26cac0dd1a8337ec00a800917c60422694c60102112f9e366805500a634f4294c1671ab5126602986cd00b2366c24c86cd00a601646c0861b1c16366c281868b02662ed406e83b9002a002425784a102121d8c31482ad1eee17ec6ca852906e61dca366ce0b0d162f9c25786cc8dab029404c85c1082211a2366c3bd078203741dc80a50132016402a8d290a0214147d18ead1e52342c09981230d9a18a4450837308d2162c36a4d2980b2015475581671e4d2f9e06e8e0b0d160ee402c8019001234a428085031a8204cc2638e5707363ddc5f34e5b80b201541df8e5982ce3a4272bcf7f1f3135063458e0b1a5214042818d41095e03741dc805900aa005400481090c0618a47bb8e57077e059c7514e5780aa39560b38ea49a8303741dc8059003200246958e01092a0e6c1cb81331a81380678683bf1e1134ae78e83bf1e3d34a606e83b900b200640048d291a563c847008495073635041cb4e0182663c3a695c5051a5535062c58ebe9a53016402a8d2902ce3ab2694cd2907720efc6a08505095e037405280a30132005400480171caa34047cd81330212228431482b108d2107c2c78f4f1c021b0c110820b046208bc7b54e5581ba0064004839b0e0e0e5a6a0c05502ce3ac2694c0dd0772016402a8019001234a424a839b072e17fc2c586290a0a140c69581231d5a0efc7584d2b9e620efc7944d2980b2015469483bf1a8134a66958d291d4934ae2808ea702463c82694c1231e3d1d862b5846c8d173964695805900a634a402a8e091d6a1a2c36881231c591a2e69580591caa395c72184b5023a01640298d290ec2015470480571c6e03741dc80190012246c1cd852b0d15396669580591caa395c3b08c011cb203741dc85031cb6131c7644e5b80a6016469480551c1238b40918e430c361b6272ac0591a5639642808e0b9d6a05fc3b74d2d88ea125a695cd2b077a0ee46968e0b1d3a394e06e8f169c170efc7054d2d877234ac1de83bf1d3a03742578d2d1cb639542828ec89a5b12bc74e80dd0a02394c7bb85030c5134ae69584b902fd34ae75a80531a5a014c5ca80dd07721dbc25785010a0634ac3b08ec99eee18a275ac4f51d693afe00a80091bf6042275ac1b509f1382e02a8e0b02ce38c274ec019001218042ff839b17fd371e74781231e0d36761de8f9892370064004891a8ab3029404c846d00b2339c45041b580b201542ac81b51b233a440b38f089a9300ac32b807a8ccf05443334c8199023afc0a78dd6990305440a58dc6836b34bc1e085590772)) (q (ReplayFast.packedGroup 6 0x26402b80190012119c01c8e830732147c299820b1cfa3a2c0c788cd0caa14e43288079036628e46dc40e180a6001c02a80170cb2038469e81b50c361dba070c05300aa2e5c6ab407982a201e200bc00701be0ee400b80e1077a080c280850500aa03743148de31cde05ac753420380aa1b3461040e1802e001c280805500a6038200bc00701be0ee401c8d95000e005c1dc80dd01be00e4366862900a6015428180e18ec234fa00bc3b901be001c01c80550cb2065406680a300ae00640048017005a0efc741861b1cea3b6436c84c70736246c28f8e7d031e233432a8651036608a41058e8b04560884743403980aa17041de83bf1d49001e1d18195000e196406683b90406065407081210071038600383a3032a196402980e1023e0b741cb85010ec235721cbc195000e038408f876c85bb03341dc82038c36346a070c007074619640ca83b900722d5c0668d2c80730e8c30c4007874619640ca861b000e047c36c40078cb2186c00383a3032a1b6406e83b90d9a029404c805700a604846a68d5b1bc634ec1058d1d1a9e00cc764846707fa0b72003c16701be0efc1dc83a3032a02ec32c80cd00a60e5c0038d1d0c36082c2668d4f090e03841fe8417186a35641a8871701be0efc02980571a9a196430d819501760ee401c864304061aac2d581751a5e1142070c05300ae353404c801900120e64048808f0a3e14cc11481491a9600e40c781b30cde19d4339904509561a3c0ee80e104ce0aec151832f0605001e1cb80df0cb2065400c800918ea0efc029800700721c5a003c053077e347420b8d5906a2108402b8d4d07721b3430d84450176105423780068a5319ec0ee441581ba30a4101c05300ae35342bc8537040a080c6a5439781be0e8c0ca865900660e5c20a84af077e0ee400c80090a520e6429886568a53014c1df8d59080201d422283b908521b2c105865f1a9d10560ca80df0cb20e8c01984150be20ff41df820b040a014c6a780571a9a01d46a5824b0a51197e1df805300ae353436b82dd85ba1c5a2f8c4150be2037c32c83bf0caf00241dc8019073201d402985330416352c1258d4f04621bec22386f6882b029400c841507e917c606f8659074612bc1cb452984621b0c16ec18f0da2198c08882dc872f01d41df83b90d9a014c00c8009072e14a42f886570a06366a32bc019014a244c65e45f187722d5a294c3b91eee00640048397088a10a21d1c3a30a52014c02b871a8a5312ec06f8195074617c432b8529096a130400381b50edd001e1dc80bb014a028c0298d5906a2246c6a58039031e001c33e90630756230c6af4203831e080a294c0530a521b541dc8367023a372c1fe80330176015c029869b1a9a35b46a083510cce197c34a877107c91a6e01983b900a6059c6ac817502da35746a185011c0a1a6c8318e231abd381600a853900f605240a046d581ba0ee402986d51a76059c68e46d580a614a232bc5f1077200640048657096a0e5a32bc5f1082e0e8c0ca80cd00a600540b3817502da35746a184db02c605122f8c3a30cae17c40b386d49bb3178c2ee84ac8dab0ee40298b9f0daa0064052891301323afc7814717840a352a2f8c0dd0746195c1dc80a5013217c46ec84670e2e10aa6ecc0530a02059c6cdc1751ab917c61dc80531b3614042f881751781366e1dc80a5013211b40b38053173e228232bc3a302ce1db21d1c0df07720ef46cd81670746037469d8c65014a02640ba8f210a023c0a1d1c1671b36037c1de8195005a196408e83b900ae0e8c7788dcd040a372c76e83fd0416195c77543a382ce366c32c80df032a38141dc8dcb081e0ff408e83a29b97029404c80190012119c2638396874700b405d821b0ca60e8c6ec820506a2190c6e543a38176086c32a8539005a00541d1807b0292053c10281411d6538160b380df077a06540168659023a02ec1d182051dc534ee3668d3a9b37037c0ca8659023a059c1df802d0176015c77b82051dd20e8e0c788cd0ca6411432183a303bd19660ca80cd0eba19626cac4af1eed1966029865900aa34d40b38d509a77378c0528099083a119c336cc2908d119660ca802d00ba1964336805501be0efc7868d2782ce3a52336c053032a033402a813507721b3432a853901be0efc01680a50132378c764846707fa1074693866d09ce3ada693ce6b1a8236ca336c16702ea3c3a32cc0df077a015474781671e0d0da6118818f0d7a01e419786630ce604f466381dd05460aec1814079846201e20c5c265066d037e02c818b1e12037c1058f0081bf065402c818b1e12349c00a80df02920da40a08c8086d30654693818b00b23c2406f814900aa39c40668d3b043605cc32d8691013200240468229066a099a06fc05900aa39c405d80cd1a76015c779821b0ca605cc78a86550ca240c429c802d0772037c24386591e4e19b478e8369040a190c772466d80b20064004839707fa107403d8dd68cb3015c02c8ef3077200640048017088a0f04695891b07363b9428f818f036608a4115821f1df1062e0ca8d27005a0ee402c8055024a36546cd8e0502ce3a447558e89078206d410d8ea30caa196432e861b0ca219b433b818b1c6e1dbc26386d89c6f015402c80571d020064004891b072e0e6c73d83fd0a3e063c22882650365381602c8055041639620dac4f50369) (ReplayFast.packedGroup 6 0xae2861c61309020a7c2fd50c18c6640845a584e916c5405e309901693ef03c415c47db86261f6a4d8c9f7063e26c285fc319062a26b21f4c4d107d142f618a830896032b6c2238b00a177030406185faa173186c7cc50b7862a1d8285ac48509bd25664ac8447129d42b610082b29d4b006c8564ea3882218a269bcea51a6e0efc75150b381360caa0f1c1e305b542c61798c1ea15f426415950a386ea428a856c00b0212370a855c9290356266a854c1f305b5429e17b8344a14b0c6449150a386e62a72230c5952119115e230845701514146288857e8ef741443bd50a18c7a09cc1a4509f8c1e17ec1d1c519074542761bf8496a0fb06ac15582a5019a175c83e8496a137166c83750998376072c013509785fa307a811c613204542562c3842ca12711fc28c8eb4a12311fc646508f8c0e3bda846cdd30b6208ac8374a9b86ea0dcc54d508b8ae62ce2844c08702c5421e2598964951b012c546508583121bc2841c44b09fd2c2606c85d895432c242cb8e5f0aee2a82840c577149941fe1328336a0fb0d9c292507b8b2e41ba83cc6310ba60a9a83bc41902bd41d60d59073854a175c2915071889a13e2837c50d0afd117600780210211115622a845ca0db03646f0506b86ae0e62834c5910c51418e0ae815f20c30114084505f88fe3f6282dc1890f41407e1f0901ea0ab0be462b42f585ea315a828c43907ed413e23f85faa09b0c1457e504b831213ea824c04902c1410e2238c1aa07f0364153503981b20aaa81bc2650b2e16c2818c625069140be70784e2a0572d9c5b489df1f5e2daa790cf21054d40a621c83f4a04f112c798502385de405a803c4010b650cde0c483369ffb04dc7904ffb81b21fea7fcc36f1e49136623984d89feb0e0429a4ff18c0e18ba7f6c5971cbd3f9e2b586409c5f01b40398097014238ba7eec517037a14d27e6c44b089a251a7e1c5110b2a15fa7d7c5971f53181c3164f95889210323bdcff91df11c0e3bd87029b7336e42154f77885602bc2364f6b86ca009a7acc71915f93d561f186729ea7112c2d74f5189d213e27a7c0f302c53ce61f18e52924318444904f3581be3eb2798c5970b5d3ca61f086f48b9f165c2be85cf0c5d3c86066815c8813112c03b84089e3b16642d84f178b323c0e13285b09e030d541fc4ef9823612b277bc4e90c61241e0d589069de706ac7594ef1922a39944ef4eeb8c22146c2fd4ee59bc2277a771c045015a023276ec38f08593ace1548eb30a493b261aa8eb7809a0e6275ac60f0bf53ace1b380cd092d3ac625a88329d5f013c756c04b092d3a9e1ba837315313a46027839a9d17166c302862c88b7116c68f415780ee055a3dfc0d50f7d3a264b48b2d1202399c58f4e878c220b6a741c1ab0e350e5e14083969d0315cc4cb492183d2248273dc0470129399e0d58dd29ccb06ac620447188e2123272cc60f1ccd394e288859b0af908de03b82368e27001c3894e5184c60912725c50d1b453926057808e9c8b0d8c28e4e37885e10ec2e64e23885e0fd270ec44709fd383e1ad843707e938160e482449bc7117c6164dcf885e11b26e5c1870306209a6dcc3fb085e10b26d3c18509fd366e0c284fa8def1bdc4364d95834e149a60bc38f182d35b617482d49abf18046234d5d800e1d42399c0070e65356680c815e9aaf03340a14d55826e1aa26a7c023002204226a5c59b1679350e14482a888bb117405446378bfa18dc3144d4188fe009a69fc607063218ba69ec60f0aad34ee06d81429a670c443174d2f987a0fea68ec61b1aa11be613a86f896572cac2cc8b22959b165c2cd8acc998f165c2cd8b24997b036c06c8798993f165c2cd898e98eb12042fd4c4f96ce13a45a8439f8bfa0e7a616c63b0a0d2f9e2398e1c978f17f46274b578b2a2ca2568c315146928e613a824a923712ac5694387870e10b2489c0db1bc1230e1c8886383aa14d23f1ce3f1c9618ac724478d8bae0a9a3b6c8a901b62cc23b0c59920411d7e06d82a68e83036406d878c8e37036c155471786e632ba37dc53f14851be60e4824a8def06143f146d781b6124236ac0070e9d1b4622684fe82a7061c0a946cd830e2a3a2ecc48d0bb20a9a365c18709fd1b0e3028eb486f30d3c1bc46ab9b9e369a34dc3710e59105603684148ceb00d436846738b2e1be2337c6010ebd199e0178cc68cbf00cc6a0465985e630b232bc0f10e81190e02381d8874f150c1d34619835608da2f8c4ad0bf20b6a2e5c43b04b2168a1d3c3a71c89170622084f28b43012c085459f86ea32ba298c4ab15a2165456b44ab8b32165c5654451964e0dd457d421b8056086a20ac05301562d221f2c0ab178d0f5e23b84de874b17ec1ab83a38a36009a1cbc63d0b990b762a78e0e833b0674431421b993e0172101c1a5044d06d621c8d32832b03142a040e18c762f9a06fc59f014e168204cc6510cf501e6024808c80730d342e586630d3a0e9200cc04307ae01aa00bc54303bd001e02a8053000e037c00b80191a620ee41de820301ba029404c8f03077e015473a4019802e0154003865901be06541dc80e1005a0ef41df8125040600641fe80391ca636e46aa8d40807300641dc83bd0406037405280991e060ff409283bf00aa029401c84171d5e0d4410d86530d2a0f940b584cf09e63ac200cc3b9024a0efc0168055014a)))) (q (q (q (ReplayFast.packedGroup 6 0x434a16ec35305b91ad605a86b4936b059c6d049b389be0fea35ac2530d69269e008806a934b0eec541469f869e0f9a0eec1dd2066018a2a3c5470a861a7a2a6c22b04d108e611582388a8f150c1a683aa878f15342a342dd878e0b7246fc07f02c51bf6159900f00960412147c58904f20a3a002c0050df9234e5688a7e919326d451f831313d522fe4f38a81062628da45ec8bd13660c7c4fd48bd86320c544d247eb936a0c6418a89a68937129424d85fa8fb71f6c45f88c9063e237a3edc8bd118e0c4c46947cd8f821f6c3f547c18f821f32873d0bf21cd322e64a8c8b080a2f328b4ca6510e6036c4a24dc78f7e205a65ed0cf186121fe6e38d7e90b311445b84417809217fc300841682170134085441786aa105a00ec01d04911f0e02491688f231e4443f80d910a11f063e087c28f7f32f43df8858a33713cc87980a8a33302cc88c49a186322682511c9d314460c4c533519783123e2a8cac00f004a0e6a8c9c18720253ad623a8eb4a32303fc6e1518b8b160e3488a46f98b1a1be200ec00b003a46423b5c09f065a462a009c76b002601b400f801b001600740828f370211464613c81d8a1e71874050807300de43ca8c7cf0502463a326d4c1211c7d32066408da8a3170c748c5518d892a0e6a8c5c06d00e207f413a8bdf0c4a091a18ec2e90639462662486b90851461e0128023054146160e289f6873f16241cf4d29871a34a435951838046120c8c0c14109c503ce0798c36a2ff0fb427684dc90c716341c98862a2fb0924056808ea2f7145c0e086b2851f071412240d1851e034415351798bfe17842ee85fd0af207dc2ab4909905a112c40346658cca24228b9d17312d145862fe86010c06266c8b08b30991f0efc64751778bfe17f40f48578a2eb155c2bc517386ea256a05dc0bb0225104e20980af085e11a28b8c1ab18b945be1028baa882f105c1ce4bcb883a2f2a8b6c1eb042145ae44c80db162d45a62ff86010d0d459e17482d6a2cb1ef40d58832a2c7220c06c8856a2c3036441d515f906e03644c8515d8c0e0c7c317515b85fe2f7a8acc3131f9e0ccc1098e50a2ab098c891510da176009a86cc10d09c50d660078358a0cf011404a4ebda1b2009a73bc16d02ca05c473b428d851a0a9a70dc16d02ca34c26e0c3310d7900f601e910c8a1f011c622436b863e0a44184415188824542002c15122aa3702001c231000a000c33d85390ca219d40d9850f06d614826eac2190b2a419a544c0bf0186137a4fec2e3067105460a88dc0936b2a244fe831f1369281610a8a0307c6281212cc259044d37166e2814f029637526e2cdc502a23af26d4ce1b1b51455e10683489c3738b40a68e1a9b8337440a58dc0a2ab053c75c515385620d228a8c25f0b49453e0108102a29b0694110514b8a6644da731c1691cc5452603b87aaa28f05048a2c00d00460e628a1c02500460a841ab48958aee1a5a437c8950f2206244375141807e0422814c355205144fe3128244a27b1a5c108513b8b12091289cc0f90571233e467805ea26f013c0ec5135a1aa009c07282b4a26703fc80743f388720fca890cc4d06224482898c1cd22591bb618886eca25f0bac1a042e185c2403a896c2e10671448e28691230a4544ae13d863d068d3cae02790ee9897104c625469384d2113c33b86929d2f3a5c7958d86a2533e4c2a18f8e802f063c00b476f85160c2a3a1c7430edd449e2fb85e905b544966b385431b01324e649805e8e87001c25e8742a24741bc0d38213048944861318342a23f16346948534a23b022c5d94c278c7e141a461c58f11851ace2c58c268b7b094c2de40178a861acc00b511b825643c288cc03f00d5445e23980d50919445603680730855444e037807309c5444662486b90845443e08c82daa1b3433c86c510d815602420fac1f505bd0b662fb85e905b1442e239848ea21313ac80c47c1862a1f02883cbbf0151432e1c990caa20b058c0af80bf1941440e0268108a1cf439c548510188fe0d9210dc21b1af9413e309904e84df0924125826f044d43960eb90e4a1ff08543544f3782c6057c0748f36846708541194f5b89d6303279ecf3d1aa23d6c69150fd871a10b2186c213026e0c3287dc22b066543e61c18479092d3da611586fe98eb183c63a4f3780de009a213cf69084e3cda877c07321dd22f618c8315117943de18a830aa1eb139c60650b5827e42d23abc47d0ead0a4e314829302bd43ce2ce84e0968f3df46f582311e7d00de01b8b46832f065c11250f1818a046a877c355004d0c1659a8add16060c145ac50ed8c7a09ec122834721d7095c11350dda1ba22e282fc5ff1f1217fc86c905ea1d3097c2d450dba1b624aa873ca4b062627ca7c5c31506693e2614b87569af735ec7c483bd1f1538067008d509fd7121409f8feb2052138a7f5c4dd09be0fd409f8fea9c6f38dc1fb43a9805e0ea2872cfd921aa4392866c611219e17ea85fd0bf2199439607482b493430c544d050e386a64352870c4a30269437e04d8328a1bb24dc10a8996a1b72e3410a8a4aa1b3184c63a50d781d2009a86ac2990536009a865c3832195433e14e90cea1a70b142fd4115822a4062868c4a9093a17ea08ac1150269433e14f8026a19703fc86550cd94020c7c4dc50cb8e2a0adc14c8026a193290c2cd8a3ca18f111c20650c581fe) (ReplayFast.packedGroup 6 0x31740d3901104211c4e2b987130aee1ccc39a80070e9a34fc2cb874a8e6b15dc6ae47138aee1c4a399c733097a1cd2824c04d2091473e0f99174942f095c5e54a03942e280c2258a0e942f111c2268a169bb7473c2d7414b8296053c0a68e30829726d40a58ddaa3ab188c1a4504f968613a45af4ec580ee26d275ec22b1bbd3aee7e984969cef0dd42064e63a09e3af2242cb5f16fe2dec5bb86731685120e2428483004d39764f88a8f0626291a6d4c10f02ce39dc0ba8ec488a716b422945a18b42042c29a4af39076291c54791d9171d05b60b2816d1ce105be0b7816d02ce05cc75d416f95e605940b78e6c95e7398c72e4ae39b5235f2434c19d18f20b5a42eca9715c60dcc57941ed83da217443451cf87fe15f2886c053007e44328e4c1ab0a7d471e494892b0ec2247a3ddc8550f2a036c3dd51b1805a049402e5199816a11b23ebd1c9238d1a9668c86a50fad4616171900ea30717e423c847b2132302203cc42900f2108a8b1c1c91b2943b63028ef6966f15b459b4d9f889a367a82bc3730e59332e33a90571995284e4d08a12a1a706941215047886a11b26e3c13b0d6d221603682428f7f1efc6e3888501a625aa4aec13b15f121d604f90cf12b921860278533123907b642e81ec837306e40e3802690bb218442e887492bb184c8238cbc90bb0c7c42e47b392ba202406d87b2a10f421c8b180d501a625a2843c8150f2e036c3de4fc7a1a620ea7e2cfc71e4613dc7e24861862a0c4c430503f851640fa4d5c1431bc226aa806cb6316ce3a2c5b54feb9c7e3c1408f8e8c9f1307dc12a82429dd7451424b4eb592b6034c43c4e8190561f9c0c387948d9b2da436688a89a1f0b041934bb782963e2a45fc4a3176e303245ec8bd117d312e18a876e979717b42f285f30bf2080a4ccc6011d69265e1f79182929b00844a6469f87fe1a7a4cac63d2361263617c9184930b09ec89d497d8056017a4b8c42f18950f6e1ed919892cb02bc5e549578b1243b201cc3bb007109be2c4826e929b00347f549418c063e223abc61d0ead22d614e8eea8f73012c806433d867a18a2264c4c91f411b2e07e80eb074503ce07989968ae3383c60843c584c6343a079d1d712fa03cc4ab83c50896111c2b88994878b475c4be83c5239e25022afc58917c503ce4b889650aee25348eb86cb12fa0f144a0855f132a113460d8fd10f7203cc45a455f8ada26142bb894d0abe263428590870a4125c62b689850aee2534429c3730917122c2ea85208d9715cc4ca8853078a25048eb897d0d9611342bb894c878b265c2bb84c10f7218e42fe91e11d02475c4be894d096625941e29087130a162c314861d133225c427491d4878b475c4be8e81132a11341e284ff024a12428f0d1e509ce47828f2c99912ae475c4be8e81132a112c8f28f5112e147964ab899723ae25f4740899517760f8425e84b3129a25941b786a28b0b17fc2c2508786e6421a2b8c5711299478e30d8f0ca3c33a048eac99523c247544c651e19dea26628efc58f17c5135e2398d131ffa135a8eec2e91b55476e28986b2a3b3060c7c54d6d83d235b28ebc4b9132d47562b289969edf17fc7b751d38b123f7a8e8c1371eb5473e26084ff03121ee28e6c58d04ea38128e5c3950736012421451c9a3922e142cd8b88a393165c2cc8b82a38f2e1c5c785951719463e8c78d7c9d333c4474c81231b1146fe2c583ef070210aa001c18f046200d433d80030a721944323853b01a206ba8c6c5990b5d402624a91b491c701348c6479fa30e243a19cc339096622b406685d911c50ce62b9833909821e7a19cc8ed0672235417b90089acf3bb473f81231acd402631c91bf04c60d22472c2111183096c0f5433985ce230425c88cb11ca0c4c80442e785ce0ce28e2c1832025470e30b8628a383142c6d1505f852e417a8dfc5770aca23a478e88f0a1d30c7c46846618b3641421eac3d507290546220825f02be0684874815100de198485051bd8882169254dca9b15520dc457351bb84fe0d228dcc3d908c93dae07e84951ed543a687491b90ace1b528dcc56521d3110487451b791021474800800f0205429e31c90a6a1c7016487151b5809a353c1cd51b380ea08b42134a49801e00840824963809a29223dbc2b119411e463c8896301aa036c3db4963901e034c4b14a3786260c7c52b46998d3228da6a0c2151f85030e0618d40a36316246af51af982a074c6ca4e49808a39228d6c045011d46ae06e85faa35300941125199826246628d3c2f913ed352e2c38c28967f2d146a58b3ea34b435415b438f871e125a611d12d00960b82172c29705ca308a8d1c29705ca405a8d0c1c513f9467e2c7824a9103008c008810290ab220406a80d910a9220644080d312cd25768cf887b01a625728cfc0d501b221328cec929122a112c47a50d39152034c4cd50338c4a0d0a801ce951c8e04846c24dab8c7e0d126d0c5890b1e11a230cc0b51fc50aa614581ab21fe085430c814f0551367e2ca85ae9b2b163429a4b9d8c7a37ea568c36707c24472541c3671b291f3e1b381a7195d1f360e88101056d1f063e087cd06320c7c3e74437886e2e724f5c0310782017a4dac9b51b3e128c4f58daa947f16e48014a37877e017a4fdc18f005e017c0d986718ce2196a4f5c16b1b41168e2a785a293cf04bc08d849d0952)) (q (ReplayFast.packedGroup 6 0x10d42d248c99d9e059478247eb8fd62322414c5f510522e728f7c10d056947b68f481cb0376479a8f5c47d216a3be28f4c2b3057203ec3a751e780121d3c15a4e638532398a0e1c1c30e19417e273905ea3cb04ec18751a7839a469a8f0c3830532414a76ac6011da9475e23a84e3174e42ba8d7c1071369415619683468a1f0be4301905501e2469c2f9850ea34b1b7c519519b813a0a128c1d0bb0209120e24184dca2ff07344fe515585d2451e13a8316a28716347ef5135839e06f401344718b1a11c2883c5150a2e414a235c09b014e11aa87dcbaf208d20a607584968ea321bc0c1818710511c8e39185150ea143d635c8424a1df400485d47a58f1e200c03b87a4852b0a545b650e5a002430a870c1a50489435e0068090a1ab11d425650cf87ae10e486550cd9876451c1eb50cb88ee4362857c6010c3a11dc2fd42cf8bf20b3c25650538202414a850c0d30306389a84fce950246361284cc00902c5417e1f08c10a0a703b401344ed89da13748bf8c2707e2388a825c0eb004d402e07580069ffb11fc6984fe1810a0e627edc2fd09993f6617e83169fa70c7c8474f6b862244aa287c16301c2352c287803d21c230b2710d1911c41176e2ed89c315ba28447e98ab315f30c7c80584e71ed62be27e9ca11063e181c2578ef715793dae09b83d69ecb18fc1a34a3785e61b9a2edc5db15ba270c508831f0c0e284e35b89f5826e43d431849af8b2e02922edcadd15562b1c4e18a111566181c14884730bb6143456a49a1934226bc4d08a3713e9268650983131342271279bc1a504493cae0c381569e4f14fc5084edf85fa2f7a76ac4751a6111ee24b830108f611e40e881bf004d082604d820884ef09b413b80a89d7708141214df19d7637c420083ff1bd937c67cb84051be13aee6f98fa708063e621e2c3c51a3d39e68a183989ce302c40354e6fa1e20572736c0ff230939a634b81629cc7292415b414784fe051a003c0071d75120e00384829c4b001c73147b9800e1ee2710c007230506e600381b890eb001c43a46cb800e1b2a6b3c0071ed5357600391a49a9b001c8d740c3800e030a1d1c007074534c6003909e9a43001c8294cbd800e3caa35ac0070d69324e0038cbc982b001c8664b9d800e30525a4c0072335051e00381469283001c89a4777800e441a3b9c00721dd1d8e0038f368eb3001c8724751800e417a3a7c00721a91d2e00390ca88af001c22b4743800e433a22ac00708a91cfe00390a08e6b001c84c43a5800e0e92399c007169107be00381ee85a3001c1684273800e09ca391c0071fb11c760038fda8153001c0544027800e009a386c0071fa51c0e10085cc8ddf15943fa46d986ea1fb236ac58f178d1a2e064815c8a7b09d438944f79ffa1dba1bbc6031fa905fe2c7808b049102968aa85b080b313043f940579556428c5634055800e42ba029c2fd0681002600380fb21ad001e00484b9000e00240bf84e70e86014c02c80550c1612b423e873f09d21d42029c4bd0011005e1de8f64801300241e986d480130ddc1058377001213dc100805500a639e46b081231dbd002602b80530daa13dc1dc80550e6a00246b380171da9002636a80530ace002402a8e98801300241bb8281014a3f8227bc4f70db1005e1a6801689ef12fc36a437786ee0f6436a447183a6092a1bbc6d500120ddc386847105d21c7429e877309ee1c8c2b387770a161a2c25887631b461d6468f89130ddd1a2e3b985670eee0d9c396453d8ade1b5227bc6d506ee002423882e90e3a3104386447180ae014c108856f0ace069c3b98c5d0eed0dde2b785670ee61ddc00482f300ae014c10881a718b90db631e8be2864b161c5f143178c7e0d22180d04b056d0af607f904b1811076e6a88d8709ee361206bc587173903561de8f26819f085483740a381fe125a00ad0450ca6017a004c74f09620c0423889410e9e03546ae86d90e66028c02b805300121d8c06c80d7019e1c34171871d002a076c0908d4d057a0c946a941db800e015c02a80531cd234c40ed856f07a61dcc737836d1925035625e877680131d3c25e80090e9e0c0439986d9002b062434540098e9e12f43b183010e9e11c402b8055002a002425e86d901aa39a4710810905c6044438e40d58e9e12f4180873308e2016402a8015001203547388e2d02120b8c38e82bd066903563a784bd060211c400a80090a7a035408482e30e9e12f438e83010db21ccc0518055062e04441958e6c81ab03543a78471041615bc2ba82051c4a1dcc3818da30e9503563a78301000e1ccc02c8053002a002425e84b1096e04143a190fb030e1b643b180d51a4238b42b783d907a61dcc7188e2b06da0ddc34c50fb8e9e12f4377504b8bf2125a808c58d17c51d3e003874f1abb186c2384941800e15942b3874e8ebb0f845d1474d862643ec7e7430188e2001c25f83010e9d1d2e3ac87138116467a345c4b70e8511c6238874b0e2612fc36c4471802a002408e84710d16121c084875c8d171d2c38984b10ec511c63ae80cd00aa014c02b8d670e9a1c4c39980dd01461d8c6ae8743031239ac82584e70d1611c44a0871d06560af48c74d5d896e1d2a3a6c4b10e971c4c36a4749823a13323a3c0ff092e17e415a473580aa014c43f47138e661c4c02a8057000e0b5418880530ada15dc2b287470e92) (ReplayFast.packedGroup 6 0x34e43eb91fb1e8e3dcc6fb822f233904367668acd0b8209d413f82710dd2098c85882f30c0608042bc82b905661c742f6829b0532453426680f524020d9c3b9810d1b1a16d456c410d85e60acc2f684cd057248948de810d08ca033409587d7243247ec0b68d88a4030ae438e82b30bda489414c80f5128217dc9009100a44b04ac256520188722d22766cacd0b8242c41798475096a09fc13886e9040215e415c82b31d9a04042f685f70e9e44041f883f8959b170485882f3159a1ba41d98fb904e208040fb85a305720acc90180f509993ee628d899905360a648fe4acda1623ee423282f30aba0e545664fb98b82080417990b108ca0ae424a855d1599170685885c1197b32f47c3c1cd0af132f617982b304220a6446045c18dd21704858846505e632f415c82b50cb2072c1ca85db0e9e38ae1d984c8997b1ba43018cbd00960abc0dd8e19818634c407284cc997b0bcc10881e724420d022e0d0b105e6386432c85790572072c37481bb03e60ad414d85f70bda0ae425a8d2d197a475c3a7829b0236170270cd0b105e6386414c82af042238ac460c8c1068138ae8588e1905e60404374874f08ca15741d985db092a132270cc0ed02021ba480e8ed50af1371630783a30aad320690090e28ef700c434c42738b8a09cc6134571893e15c21fcc77b00460fe2139c4ef04e520ae2a4849a8e131c2441583bd07823ee2384cfb51b160efc7d8414d99021c241de8dc5136a38ac0a68e1898eb31d47fe80269c5b0f041df8f869c5738ac1de8e2ca447008c1cd45c18bda480c1d985c121a94886896832c8e97464407f874a9b3b10ac040846c9b1f119401183ef082635626c6cad9153a112c55e47f18ff21fb422587f0905736341dd8d8e900b48040398355143915462a8821090032014415844910010fc61f880a89a6f2e344538a431b8e2d422accd371b3a156269ccdf115f92b3626485da8ab3156469c491b959a246a50ec74f14392016223844d1009239631c856511c91f163e887c522ba1ff2338c6710ccd0bde17b921f8c720d2290ec04d0735486e1ca84c8a20f441c786416d877e05b47694d69965a0dbc57e4017802e35a2238c58d08e125764538a4312ba2d4290cc4911659485e5a682b89ecf162c1c08c3e9ec73afc22b85909d5710c48cc4d6f92021d4c48c4471857203d430188c308e20914047809b040535a66b48d6e9ad7097c1964d699ad20eec6b54017802e0f041df8f62802f005c7b34d79805a00ac4da4d779aee0eec6bc4acd8a622b326cbcd731b3215ec6cb4d9d87820ef475548e591ca0d0a6bfc63f237513262648d7f1b3a3612909c4950e970dfc3a551fb9f5a3e9c2bd8f70a3df0e3423251e1831e000c0ef51b38b162f8a8bdc5f706c9146e2fb85190a36287682982b491f7287410a88faa2b720fc5b5818511552b365668adaa27b08544804f7f888e2bfa6bfcf7f077635fa88fc0a70659441e1e08f069fcb0acc15a804b1fc943e63eb915c9d9b14cc8f082b291c70134471802302091e3e76684950f1d074e76681d31b73484c15c491b92362b5a694c61d1edd20a65ce87430cdd0fee8c5838d1051001e694918b071a162c87c8db9008e001c8bd808d013a02bc1fd846e9feb32341d18c149f2b1c4c0bf824d04052ede6258bb7028509f613e808f04dd03de2cb857c81cf462c69486b301ce03dc5ce48c391861bac0e98ecd056603d47ca4d5d80e201b412448c383a6163c15b88c30bee3fd2461c1d30dd60adc6ae85f7118543b65d391ee803b1624038806d003a091a702c2631c0943665ce9162a0970d9c61d4fdd812e027c1424c39871a30ea3c7c6eb03a61e3c61c90f907261d3a7cac3810e9d1d2e3a582b495072a0c86245138a262662710c1830f991d663a3919107061d625e5c0fd01d62e724e7cd1f0ee621f213ec589013609f45e58244878b0f1438949cd939a273c4e990ed1395372e5ba8b6d1cb62de2553c34d0d31215603b8f9490272c8c572869b154d1eee3dd8855102521c613c858910e136563018c288147388405148978b1a07246ca911f1fba145407e904a838707340e14871848a092c42d913c90db1acc8c591071a511f364388189112d1e3e38a886d1b2a17dc3e646f78f1e372c37b8a708e9717e48fd42cf8bda0b3a0e1c74b2322070a84ec63922b52536011894c88f311e484e4d678926359a1b4c02b06d1168e21f85a28dfb0a5c37e4699877e1a626a6c2632365224e23e90d890db1bac6a647598eb247a23c7c86d0f1e0624449521588923f42909c04d16991d2e8c8874a9f13011401f8f890421480e30785f724061d3a908c58f038a1b9c6298299241a2d34044920f849647fc124520d82fe1c4c8ffc26d044d433e2fc82ad23fd0fd686583f5021a433a1cec04d0739026604c81dea4170dcc1b887fea0d7180c3e6906a942b0dcc1b88a14a413021c0284a8395061d1a903c4570a0d481604f8328a4070ecc2ab4e178c3a385c23e8d308c230a5c30882e303d20b6c301811921221cd2900c1cb009a0ae28ffd09d23f547f68298735057147ee14c9053071e1d3a890c597224216c20ebc2f90e9e075a8fcd1bd1df1075e4a0802100a9070e07f82bd092e075c0e151f78a3244028fac4eb23d531a609f8f5a847b08f46344cc5839633128f9c2751fb147c62cb8b729d9f))) (q (q (ReplayFast.packedGroup 6 0xabc0e6804705e6180c25e823f0fae114470684dd02b212841a0834906ae0c4431291c70856115e22b908d0dd511463eb80df047e187461e83ef06aa12844ae834106220cb48e3846b1f8a115c375846108a1115e22b8afc922f16548f844858526072c0e281fd0376030c39c8009008e0eb448786e9039a069c1798341125e447c24284f3095a17a448b4485897a0f8424289cd9ba631745c1495d962e2bc45af91c116c5245e1e99100921f159c02348e58f3a24aa11bc237170e2dfc59a91c11605230658e8d13168108de3b082368f432bfc5bd8b8523822cc211bcafb046e228a3cec8ab22b6055c581479b86ea2cc23acc9cd1626423c58347398dd20bcc1a48293039a1c740e581050c3e180c39c8a890942460c14981cd008e159c8004739869218e40d38d1b0e47374c2a4471d8962011a374c20105250fc61f887768cb32d2c6898b268b832d2c41b871d16c515262a48b7e87d70fac1b24293808e0f7c1494457965a2e0c8e08b7685ef346c81684848527011c2ba804705e60acc8968299052608442b388c0852744b402382750ace098c2bb87d70b6208fe4948b89148e27c436f8b8e83ff1e6c3ce87a30f423f4c3d64079879a12b2023c04700f10106020806b007e0ae2023c5f30c3e011c1798ff7056a07fc8a9407985e601e211ec203048501e60238079040e44b203cd0b100f2011c11e820713ed08f637491ed0022011c035809b04fe2b3203cc079008e180c374901d039a19642f685f705324434098803f230601ac1c1827f206214d203cc23d008e180c37481c518a628dc2f685f7007e08fc03c423d808e081c11e42739f923dfc815423d808e180c15c82b3007e17b42fb823d047f13042599182847b07f403cc2b3008e0ae401f81fb041a15e49018d6b0681011e30182f300f2011c8968c2305ee372431f83171b560c8c11f8621052602b411e80a908ae13bc613423f9b560c8c18b8dc905c203a489686031fbe1c8c139823f1afe02a42778f63184d0bde023807905e644cc32b912d0b82133217ac573099907465658ad30ec22b5a023c07905e6011c18b8dab04a212ec6e491ed1afe0744011847f0152407408d84ef075e395a0e8c07905e6011c18b8dab04a212ec2578dc923da35fc011847f0152046c27783af184e12b422b8d210bd20e54880404785e601e402385f305ea0ad407f84cd0b820aca06bc07300da37c439c40478dd2011c03c898d01ae011a0dfd1e9037e07448f340d780f20bcc8f681c504ea009486288e4808f011c2b680470cb201e417980470eb203c4266404785e6035c023863d0691011e03c82f3008e0ad407d80e901ae07f417b81158c0615e47fe91ec808f035c0fe807905e6243c07889f7026a0d040b184a3008e0574196874f022a026c5dd83ef0121243e48780d705ee1332488c5f70bda17e488084ad036a0572472c8e50999243e14c829b01ae01e417980ff0e8e20140ae9019177e0bcc0fe80790e8e320425990c50bee17b48e782f322a20d0206bc20101ad23ce5718e8c82db05b448b47ff93ba28b45ae89111b4a2d820b6c16d13c5184654d861106e20dcc22690030ffd1cd61b8837311e51c762748e968c230dc41b98ae081af0bcc03c90c513ee035c266416d96fa46945ba407980f218fc1798349040201e4179831702da09c4910416d85e636ac03cc0dd00f1043610a886680f30bcc03c84c10c1612cc086912d052e1caa086c07901af05b417b4079a162035c03c917f0af1035e2b18079021a44c489681a70c2201b40398097014211b421283670a4e1dd203cc07901ae0432375cb7119fa2dfa2a4c89d168628d46e389e483af25744f6407983ae32f4086890f00f20bcc1d9854905720ad414d87348a9301e40eb82f30c06079c02582af0376152463a41e78aaa08420ebc0790e3a04341798eab0dd6075c15c82b502f60a6c640842506b61cd20ebc10d0e3a01e475586eb03ae079a375c00b00da01cc0fe84250dd61a1a0f3cc4904e209d477181e7039a072c343825d0849079e62482f30566079c64090f483af0bcc856807907661c743a78cc5099901e6858871d0dd201e408684cd198a075c7c381e68887110c05441e785e63d9c2bc40798ac61c7408682f303ce06ec0e58c3f056a17dc3a781c5034e15743078201239e34dc87d8d6b175e40cc03c4d37932e15741f084851ba6346e69b89ec987f180c1578e1883cf183c17982b9056617e414d84cd01ea489461f81e7042130fe13881f7237a3712487cd3903f91c7638e810d01ae11d425a82f30c061ba490984a51a3603b47318c3f0f720abc4874e6387663ee269cc58f1c5d1c7608680d70e3a3e1c61fc86d0af11c7625a810d05e61ba49098d1b01da040406b84750c0634c4157871d03ee079e0f38acd865a0d0238ec60f0dd211d425a82111b8a09c48fc410d85e6043489682970c261c7426084b30e573f94854471d821a42c48bf857922fe44b40d386110ef2374c3ba416d8e56429a086c16d021a170610082f682db0bcc08690b109661304731856d11ca09d40b645a3925e12b20b6c591178d043685885c1159a04340b6820118921ba417982b9056632042bc8c3f0c4a224c1a28311060a1f5c860416d8b82080423a8acd021a31242e0827504fe024c13886e9216211941798603056617b464085a3229a) (ReplayFast.packedGroup 6 0x176c24984e583fa137e68d85491ade1d4c0e94493857204c4159829901ea00241ca84650e1215e41d981e71fba2502246c4b50025019641c87d910761eac631883e8027004c25b80130aee0192179c5d50a161234149c7591651019e0c2818314ed019603381cd00ca004c0048567040e069c17982930a46142c41b42938f820a4a179c2f3056a3cf422bc29b02350bce1578fe505e5019e15c8065242e019c0094293864e0a4a033c0670012159c2bb8575125e0bcc41b87cb0fd220fc72d883a862713cc7f780a705ed0bce19390e7231d0a4e37b8f04829b20b40c387e880cb12c4009c013008201940a68207242d07b648d8f9283d70d941d1857883a72cb466b8a20802705340f6801309721b9c0e9800903d6176a0f6c013097207b415a829b0012046c15a82871e7a124a0f6c1ed0972004a11bc50b0a421a6c1b98a15138e0c4c52c41ed80120c9c0f6856b0aba037c0ffd0e70fae3e4a0f6c0090bb605340f5c327125e439c8c7817b907220543a98832829b12bc0094105877a3c22009c009020a025c9028041029a004c27280a109e605ec8c78e970e221ca4393873082f71b1c36986dd0d923f4c367414d89ca01b40378f3d0f8234143604105820a1b9c0e2814d169a011462985f30bf217b423584df242211940e98db900120c9c266856502f60a4c26483a118923e2413181eb0f82200478c85b51d0107ae193918f1be222f43f588530a16288c3618ae682f7129c06f8465064e1324179414d820a1b9c629829920a617cc0e285f90bda11ac26f878f092a12cc62985f30012176c320857906ee0ecc11b4105829a041415c82b5040e072c14d81bb034e0bd4266856d00120c9c0f58ba703fa07fc046817b175e02bc08d8f3d05261f040f688531ba620420ffc1ff02363cf20ffc3270f8207fc68287990f261e0c36f878085e7246c4d08f9283db1bdc179816c83d713342b682f500120c9c1ca80950236115c1494105829a041401f8207169904160a681eb0396180c266856d020a182c06e91830aca40020f5c00905ea13342b6892f05262924112860b056636e45a685f9002201140f581ed0a3612b435c8eab03cd146e30c8fe30422026c38f4293864e26848c787c50ff21fdc2cb87fc83db159437441eb85ea133419384650c2207ac3e088011e9637f47bc8fb50f4a08bc39a41eb88ca18442648e0f064e463c6f888bd0fb6159442987eb15ce1184572414d801207b40f581bb039628740118293056a11e414380950ae6124c0a6811b1e7a02cc020414d80120734103814d1e79124e3e087ab0fb2335c41c414d834e43c40a6429383da180c14980dd11410a4e0f581bb039628741038495055e0734301872b09920d7c06e849a83d7002419381ed0c060ae41598715019a040424984950be617b414c874f0ad63cdc2b9829300821a5c05980b10136425408d90ed0f3a158c6f281eb0a361eac41f8833107220dc355909a8a373e442a3835b0ae2146c45388671122217c4248e1110f1146e2e08cc10a35170650c8aef238a29722a3cf571f1e3e4c7c685471e7d146e6678df885270acc2f68573057212542b582990bee17cc2498101019a002430188a105263b8c046821101363422149c5db064e42543ce8785231e1c24403883f10660ecc24f85710d3617020f6c71d040e1c740dd81cb143a008c38680090f2a0a4c23c8f3d012a07b461d877323010a4e38e81cd0a36183c149451b8e3a0abc0e681bb03961c3414986030a3646aa3caca1d0046046a38ec2b30be6180c2fc85ed1e6e17dc15c8101019a0024193871d00821a5c05980b1175e1e54359855d0ada1f5c3ce8fbf1ef61aac8ce479d8fb642fc3ce4795975e0a4c3c3c1fb24051c7615c8495056617e42f682990e2a47f42fb8009064e1c74359855d0ada119406f87d70f0a1e1c4d08d8d1f211e1e1938e990f8220047df4785917e129c1fc83648e3b1c74395c4b30bb51c7615c82b3092a1c7414982b30bee17cc2fc80090c06079c2b283650992190475184648e3b17e424a85f70e561c741494739814e466a395c4651d560fac8cc471d892a38aa374c42518921322308c465064e26848c787ed0fde1fc43f983751f69137e0e2856310e111ae30180410d2e02c404d823c88af119479e87c110023ed46fe86110f4911568838d5083db1f04193814503fe34143c287870f2a20047e8414d894e0c9c25985db119205341b3852711790536193814d03da1c22221c7510fc90bde142916c85e73bfc78d85ad1e310a4e2598578846f119426441fd932e43cc0134009801212fc02340c396b207f459a4009818600220fed1171155030e25b80468013011c2ba82f300120ad414d8293038a0b840fe81cb0e9e073402383ad0186046c1e98910818715dc25883ad0bee17e40d380c306222e9c2b3823f0fae471c1e9910107c20bdc4cb84df046e139c31990da818715dc2b3823f0fae16c41318340801342c402382930376002406180e908d60c8c2b381c50c2603fc2bb82af039a0bcc24290a90622011c30184a3094e4344722851d01be2eec00f901908ae3ffc22a844288af1e843eb8457238d121606f8201024d11ae004861305260abc179845183e60b5a061c00905260abc17986130e3a1caa004d0b105261ce448786e9090a18740e581c503fa06ec06180ff0012)) (q (ReplayFast.packedGroup 6 0x176c19381b70e96159c2b280110046007c6e284cd03e627da0dbc5192202159c0088023003e363c38481fb1b89018603083ad002603c403083530e8e0ecc004832706ba070c2b681b7046e07b40da80dd131a071462985ed08d61b9c2b6874708ca127c26e81fd15922adc5618a95158a3d5455741fd819a1b0459f8d1303f90a5614a8b6d16e62dbc3398b5a83fb2c6c5908599163907b6004801300c20d741a9874701e206d41d981c30ada06dc4c686e7019a03740e28c530bda11ac11b8327093e13740f68465064e1b0442982f303fa0c120dbc01300c20ecc0e1856d0b22037430191c28363393c69283c11c99018600480f1064e01842bb856703fd018606e80f10026180c0db81c30ada01841ca80ff0c2e1b9c834406183620bdc629806085ef17e48bd4061802603c40db81c30c2e18543a3856d08ca00240118025064e180c1128591188e08dc0308709040e1b840204061864e119448d848d1f7e3edc7bd806101ca3a9c1ff8a0511c1070e2bc81c3234e13320dbc5650a3211c42ae83950b5207cc86241b186c615dc17b4001836200040db448d9342123217bc3630ada004c1aa874706c2002417b8c53038a1b9c4c685f30bda11ac2328355125e1324308448d864e246c03080e5205a3edc1ba8a9885ef0d8c2b68591004a11942b2801306aa1d1c1b0800900460c9c30186150c2e311c1fb82370082029c04e870905ee069c32c80e486c70d541b1801301e216fc2b7800921ce1d1c1a583270ace1f5c7dd8fb7091a07147a6803b07be46e46c986991f7d1236873848d01e916fe00490e7064e119423887d71f763efc7db83bb1b1916a60088023003e3712020c013040e27dc0208fef1df111c63a3855d0c1e473c4fb84cc81e3004c07881b501ba16a46e491ed06a611c42c38dfb0b7e108a2d4c0130b5216e66e491ec8b53004c07881b506a61d1c2dc8573004a09641478009075a439c012825906a6004421f83270ad6176c2a38fb31eea0ecc6f285a9124e02441298fb51bf23e14200822d11e91b1e0e2898d0aea21c22dcc0f108e30ecc06f41b580e60d6c8f640f1836a037407885870b71054e51a8b7f13ca054c48c40f188e2002436380dd002606d43208dfb01be1b3421086cf01e2058a367c013036a1d2c6e491ed06f61332366c0131b9247dc8f646c7836a1b1c2b98013036a1b1c30186cd18ae17cc51f46cd802606d403991ed06aa1d1c36386c98aea13322dcc5b91bf51b1e009807323da0fbc01180df0d8e1594004864101ba37ea363d01920ed06d60da857308e206d21b2c09b013a169a0dac1b501ba180c51f41b5836a12fc00981b513ee469c36484b507290a161298284836b06d40098dc923da1b1c62981c50bf217dc862836507a61332363c0dd0c0628fc06f85670012190406e80130c0613340e19068836b06d42b98470836b002400986c718ae17b4078898d234e01cc8f6835506c2004419384bf0bb6439c0da8709188a058a0dac03d025a056c0da84ac8d9311942ed820709911b1e36385750ace037a363c01300e647b41aa8747099a0bd4238c56501bd0c165998b57165d03965608ac5159226f472d8a4e80c32a945548aad149a396c4dd4013802603940308305038a230c2c681af18a60a642f685f30bf247fc23846c19b263edc1e08fbe80c3004c260806084fb2cc42cb8b3480c3004c25d8060835f45f4122406181ca1b9c00981c500c209e4147825502620842030c0e500c2314c2f980090c820dda030c01301ca071489c8c53053208a40048327060a0474151827d21ce1b041dc80690d8e1f5c06f8f4d1b2600bc03086550ca206bc33381911ec2216c7bd46c78026002419380e5038a44e46298299060a09f487385670d830e542ed84650d82151e2498547163d1b067da8fc90d9a3c4a355d0e701e919666e985270a4607441b9850b1645170651a8b7b14fe2dfc85b8b7089cb374c2938ea7102512363eb90e703ae40845c68b351c962c0a19cca2313620c5418c89a281cb004c25d80e4860b072c661429381be246c19c8f4d1ef608bc6ff4237934222f411b87ea83fb148454d87610526368c42e40e581ca130400941d78fae2e1c5438d3f13d103d651a89e516ee0a4418240e5802612fc07a81cb039a06ec0d38009091a004c2ed90e701ca075c0fe8997003625020ebc1d70a921c5c58b8b3513a22c347e98a2081cb002424680f5034e07342ed90e701ca13943758b7689cb124c11fcc5d195e2e0a072c563001203d40e685db091a072c0dd81a7064e004c873823f044a170427282b501ca07f439181d689cb439c143829b09c917061ca84651f923ed47bc8d69092623ec2a3c36f06e62bd2249c37106e62ba2189c705042a1cba07ac013097e03d20a9c6df16ed03d61598299050e004c15c80f501ca002424683130ad6176c87384e502a50c1651a8cd71231074e0e9890082a7004c246800905720acc2fc85f3062615ac2ed90e702620a1c06683270c060e541828153026e40bc2494153861628c443381531401124e4508708860b002415c848d0626439c066830503ae158c860859b0cb10c4e00982b902620acc14c85ed0bf203d40728009064e439c249823f0a8e07f42ae8f670626384c912454788ca3e4428dcfc91b19124e009848d0572039407a82b3053200248738287064e) (ReplayFast.packedGroup 6 0x362c7a48f5f0cce063c04c40658186006408a80090146004c17c82fb0c0608140fc82b70be6019475f8163083e1642032c603056e17e42f985ed1e6e439c2ed83271b861c242a78065029a4824901414da1ce176c19385470299045606180e901f6004c156800905f60064301811501ba3afc70b8591083e35620a9ca7f04ca246208ac2ad0c060c9c2ed90e701ba07f207ac91901ea29fc4f2831916fd03d65bd892314fd030e06184af0031030e004801305f6081408a85db064e006417c90e701ba0adc2fc8287018605ec07a8547072a05367268d8b024a3c4a07ac5050c0609cc1bb84de8187002400982fb05f2006410281f9022a0adc2fb85db01ea34f42c980c3174e3d6a061d0e702a6030c0a6415390662c7c5a19117113903d6009800905f60be41028115056e0a6c14c82870bb6439c2a784a70766054c1ca891d009203d42c7920e82a7176c87383270d8206c407880f502a6151c6c581211d35054e2c786e5085a022401340f583a6214c07a40c382a6030a08ac0130032002417d82f9095e0452139cebf0a02104426e4115855a180c47183270bb6439c06e882b0e12141475f817b022a151c4978d8b1e26048c74d411586ee104444981150a92137c68d80c306e6174c13e862e82a718bc429860713a1053641f8ff10f9503c641c883b0b2e20fa00cc01305f600642bc409f829a1e5a00cc013041e004c17d800905f2081400c84cd0c82027c06e8376813f027c86782b708ea180c15680ed0202027c06e8d308033004c17d82f9099a1194009820505f6002417c801902a603fc15e9191181217b468785db21ce03c487181ff810a058a078ce6f0a6e4354273827301e2059c75041538032004c10282fb00120c9c2ed90e70e2a119423a81ff06020d9c030815283ff183c06e8603055a41ac0fec82b0e110066009820500120bec00c8c090be6180c320906881e3354c78c8ee107523c5200cc6410b22357c2ed8d1b01e21d141b8801883d71fbc36c87f2839720e43a28832838722fc2548d2e836f24ac5c68a4b15223b2c4f940e5a1e2128c1eb409f813e02840724153a302045668d87450a9103c657a8b7b1232485453f40e19b9e10aa030cf012052433200cc0611431004e07885750032180c078801301ba352a009c009003212e400981cd0bb6439c2578327072a151c7c6401380260064078863b056617cc2c290c50bda15cc004860321ce352c61480e1050e17e4193850f036e0fe435581d30aea0acc2fc86030be617b479b8573218a16ac1ca85db21463d247ba8fb30b6e170c0fe8cad1f0904166a881051e0d03c600c84b901e2037c004832703fd03962d280e481e3004c07882b501d20acc0e581bb0aba006425c8567022a007c0a9411581ba04520dbd113174613ac8f6835b097647aa078c0190976006425c855d0ace176c00984af01e247b43bc87650ea61dd2078c0f10012006425c855d0ace004c257829b053217dc14385f9064e183c00f801107661e1c8e782b9036e483487381c3023612b48c784e70f9620e47d7883a83872e345258cd7125506de25c85db072a132428085a281e3159c2ae860f0032004c2a781b701e212ec8fa40f18976004400f84b9053617cc2fc860f095e03c422b84ad0a0637ec80c815f084210640f541b7853247b4005815380da1d8a078c39505ee10ec1fb4019802600642dc40e580e20c9c3bc87050e5e1dfc3be90e718c5018652e89c911ea3b2c57e4041807a058a00cc04101e2002419380130c0615d42b985630ad6176c03080e5036e161c149836706aa0d4c0a980dd114210a40408019038607b4396891f17062e1c36f89e88033081c4fb8018852701040db858700260094072800901e215d411280610ad615cc2ed8563064e180c3a3815303fa0a4c1b98cf31142108c1ad8fb10e1206d42a181fb1ebd0a4e5968b270b362cd20fecfb71ef60dcc0b641b780260104072800901e215d4030856b0ae6176c2b183270c0606dc1a9839501ba4314450820703862a0c5bf8b710b362dda0f6d0c91495070e7dd8fbf077e364a0dbc74702a6124c39681b58e8a2e0a072c5630d8d0186004857321cd01060308013004a03c40fe91a9036e0024193804106f60e0407280f100c2004c02081b706f61d2c0f68009064e3e4c48d8853046d01060f680610026009407881fd036e00241938041077215dc1d687d71f7646a47bd90db07fa06d47de86a5099e43020dac3ef218105b6596913d144101060098061004a03c40fe91a9036e002419381c30ada0104072c16d0ffe039422685af122e29ec6e589e0808307b400483271f1a07b402080f100c2004c01281fd036e070c3a391a9075e0bcc0da81a70cb106d60048327002606d4078891b01ba07f415c829302b23c6c2ce816b1f810bce3a38009064e0dcc7c98237860a331c595404180120c9c0098747004a018407881fd03da46a40db81c30ada008c02082f70566315c0d382070cb205b43ff80e5089a046c8c788311e6220d2020c01301e206dc03081c303da0d2c004832706c20fbc6c7860b00821c2448d8d931f763edc3bd8fbe8083008c02041ed836e0024873856d046e0d9c0f642378012004c8738577134215b445e81b70e8e0ce41b981ec83fb071490641ed917a1cb43f541b78766002400980f100c21594873855d0ace))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7c887446b922a1eac0c2884888b303f4824849688af0a7c05e83f4850b0d9414244519aa63bbc78a83a71e35106628d8b691efe2b621fcc44d23190fd60f48e8687e3012c0ec43ad993e03ca038c07100da091a0e8c08503a10ea68de91ce803f002c00f839b22290e1e6e980f286ef01c4442436b848a09541084339811630dc19c815e810f021c1c343638eaa148a071c16302be038c80c4361a06a0d121aec365208d0c06180806a869709d45f74339817e440a182c20514710c06059901485f713dc0a14195825206540ae42f98c1e12b42fa81f91a790bce09d8be685d70d6489b41018202483a173c1e90a390b96401880d06de1fca0f5d20b03d50b8e00f83f085af012c7c442cf81d6359a15cc00913dd0ade1978750838705243d940fb88ee130c0db80fb03850ad604d90548537165c6ed429587c22f5a149c5991d8d0a3e1ba8371155909ce12f834681af132406b423f8aaa0b3a113c77309050406022810083fb029c19441f185d60d220ebc5f51796125a0e9c393070620a20e8c0fd02c5073685d85a0838706dc61d41bb98ea009c2fc83b30959049e13a8126816302c412541b791020fd20d8c3110dfd06be3328b8a834304bc2564101835e46b404d822681f318ec62340f586ae0062076c82307c6201a02acaf516860f8c5bb40199fd22d3a009c0cd000f30e4003400980320b8c14b801303d2183c16b8009240a004c14b86030012183c17181e905ae3a1c325909102320152074c049092d030e80c815c8133012490740138c06004c2b682fb0c1602642598009097237248f68019052e461417384bd0186004432b81bb0ae646840d3847f03e60b6c16b84a70622437c24282cd06521424053846d0992246c0e886590afe282410a88e6818703744b14099802613040d880990026182c17d80e8813312cc009408d9af638b46bb4013811a030c00c86570c26026436480130b0e27f414b82e30012117c31d81a0818702347368018811b006404681b103fa0064171861301d1023604c8019036e04044fe81f30032184c0098587052e0b8c8d080090c060b5c16d90df240a023407692130c9611640e1842a813300240d881a7039a27342e040138c06026400991a122fe03e42b985910186185c62340c38012026400982970186195c4fe918501f218348bf8e6d097a12e42b980cd01e906ee0f8829300d503d60d381f309ca0b5c18881bb01ea1d8446041bb852a2cf207cc0990026030c4fe81bb034e4614066917f1cda195c14b80090c0603e42ba82b681f3015c11f82730999025e04b806a81d307cc07c40c3818602640098297051e0bcc07481d303ae405a0e9c2970c0629240e9428f8132004c30980c30c3a0a5c30182b5036d03ee03091452301030e04c801303fa0264009828f0186180c37e80dd21c903e600982971fca0b6a074d17f0025030e25884b30132004c07c80092342403c066917f01f612bc074829b11ca030c17c850b05ca0ae217cca3d1146404c5a542b995aa2a7479c8ab280af151c02b423f847e03ea15bc5c1056e0ae217bc8d316fd0bce807801285cb1cf457888791432464c57742bd8f362bfa15cc5250baa142c2478b26856f317442c42b587ea30f486542b388ea12c477542ad9db23cb214dc7e90f56201c3cb8f2b1059055e4928745123103a646e887314ba03a40ab429990021fc2147d17f003103b680780ed020244cc309829700120a3c1bf909513fa02340f98293a1be0b5a147c29700a9068638181a108a109ce3ab8e45174507f68d181d783ca002419482e483a71d5c7228892838b02cc10840f981f2403a0dbd185003106c64fe801881330b8c00cc0190ad60262061c1890306226204cc0090026026417d90e6813306c400c80990b1206da04cc0c3013205f419a41b781ba3652061c01305f20bec04c80190fb21f2c41987ab0ac6030c41b40998032004c17d80091372280414881b701320a3a0dbc00900260bec53f88dd14022a4400c8a8b0a1a08542bf859b0ac62a1a0d8c01305f60024873801903620a3c109801305f600240db8a3113be3f3c53b41b780260bec00c81b1051e084c00481b713722a441b58a008363004c17d800921ce004c17d80090032158c0d88a3113be29dc5af8b63018624520d8c1b1036f060419a41b193722a4450086071dee284c537406780ce03a40c4889881f72ddc57a8b7116fe3ce45a140f595922bdc5b0883520862a02074c7e900ce21ca06aca5515ba1bc44e140a3893234ac1e080d48033028c00982fb001200645478b8f13e21f5c69f40198012004c17d8019039a028c07a858d01d2002400982fb21ce03ea07ad0e701ea06da0bdc2131f85053656a8a9d07c62aca08ac21320a103ee05180f58ec2075a051c55d00310266109830880330264004801305f61f5c19390e701be006405181c51e9a08a41dc82a303f2083c7b08d93005e19c402f40e994962a448ac89f28147439c65990e701ea028c3b08929151e27c452380c38e9a3172051ca87170a27a4852891e8133159c00cc01305f600642bc4065892a238a00cc013041e019400c80c300260be41028099056e12bc1ca85ed1b86422487191f50d15026630182ad01fe03ec074921d003e03747fe4065818600240098065038a08a4051853705f60a8c10581f90e260c9c2ed90e70a8e) (ReplayFast.packedGroup 6 0x1bfe5e782468dfb421c8d746598d2e1962378c5ff22851bae18891dc8dd33ce4079417f808a02fc0ac810282c3022c0b0817e8dcf009400881d88433086401788d88dcb44946c44443962e110c52f85730aca15b43728b1088872c5c221832f0dd21b9c58a46e98ae62c5a373ca5f143642dc58c46e596262c6458a86e711f21b9458b46e7801245c44af46e5962616643028d33213904c60988495001246d42b684cc870f41cc1c3466d88621b9433689268dcb107c6d08c448dc3158c624464b8012040a31dc131223117d605e81648bd73bb40b581671eba128c73f44939016061c3c444858a1a1212221c5651625049e2b28573213a037c093416182c2084c6aa42d18c763a0215bc2b70885093618a85f48383049c32540c98bfe032406e8fd48193124c168861f186e2e6405f806f011617fc12681c1070246fc88e80c91879093661b8b99017e4064389824d05a2187c2ff847d04050b465cc806f0bd6124c0e48713049a1b8416883ed04ed0b4643e82d109b91b865cc884f186d13f631584fc8dbb19048ef447b81fe11ea228c45114791b6629f81a706661bfc131821322751b4e6ab8c36892707240bf4451970e11440da8a87062a0bec24945d18ba23bda249c8a3036a2edc543432586e63c920daca3d036a2e142b58324836b16ac0da4325836a2e0c1928b270aea2dc43a98ace864b0c940dac1b513d243e45c34325864a1624366849316c51b3630080dd1fbd124e0da89e9064a2e1c18f8607132a3bdc5a54325923e06d44f48b83147a0a4466b831f170d06d6192891f147a124c0da865713220a2c15380cd02ba04dc87f8b82864b28f424981b50cae264414582751e4244bc09b8311061506d622881b5028628f2170c2e918b106d65c380cd05c2457c59384b1159e1b345b181b5169613a427c8447089a2bec5c2863d01ba0c920dac6cd16c60334170915f164e30ec1b381b515f61b4c03a84b1218e2b3a369c0cd02c6124a0dac0cd05c2457c5938c3b06ce0e340da8b708d9b0334170915f095e2c9a249c009132228f414588a3054e124c06986cc8d9f037c7b946cd896a20da2dbc78d0afd11460048990888312f4023443d8aba037a21cc53307290fce00480f283df136c1f9416f886602a20b2c495220503be007914e81c70bf414080ef07720594071820d0b523802071c20d04fe07bc0a8849f05fa0a0413f80ef07720594264827502de038c6818f4f0879038e07782fd050209c413f83b902ca45e40f784c901ba10e419e842102be038c0378776887b0e542b6855d0fad07be0b4844103de10f417e828101de0ee40b285b71f21110617e83e782d235f20f7c27104fe0bf46d58b4882df3eb46c483bf1f49059621981651b564662077c2fd04fe0a0407781651b5612fc7f141659b9207ba077c16501de0bf41068d5082cb0bf40778167041a128c69a41518e6601b40a840ef89460bf402d8135087204740a4827f00c6195429c816f02ca03bc0378159028e1ccc366843d1e160f9c6548f0c87cf375c1d381f71b9903be0af816502de10e413f806d028e1ccc21e80ef14763b02077c27505fa016c09a80ef04fe024408e80630cba19dc3298695207609c47848f1107fa0d4483283e70b2a15ec22782231df9059617e816702ca398408e80630292059c0b786550a720bf402d8135087209fc0378159028e1ccc21e8e93088236ec6db83a703ee36c2220c02b00f6100474a416f823a018c32a853905fa016c09a8439029209fc1388dab169210f4220816f02b211440b381691b6a3a7c6548ea088a311440b98e731cea32a46d7445180b607dc22846cd9e5e37740158ca51e6510e60398439028d078e013874303c51b266f8875a891f123c45c46c19e8e3e0c1188df68a1f2b642878a0f09821fe4023894f0d82050a287c4b9157613043fc8a530312143c19a46c786224272287ca0f0ada2b1456d831514a6011c4a784c10ff212cc55480d91b7a382c2488ab111da143c54d46c181b212cc55446ab996e2b3a34cc0d3030a404a04bc00b012d0b6642b853f10cd075656e8a55062a28420e0c1d50382009a062c0c5095907d62f485f703ea0b62345d0e9118919ce6bc805c8ce320fc18f87d88ccb2b3c56e859b15a919660b1815f017e450215bc11d10de0adc0c28a728c771f340c28e2114e9026602780988c2301b403984288bf3360c6c384d11a8917d62cb85cf0c66134462545ed8b2a02922eacd551c1916fe0d585be8b8706ac5c945c18c7e1c1a2dfc009126116e63d582150fb116de1df8f8e8b53127c78784a702ea39aa2d3c00d2445169604d8b808b4738c46ad81211ce9168652a88770ff642844a8459d886a169a141c29f050516160018eda8a9345943d5452384ba155a28dc7bb0f7e16643c8431386261de21f5c9091075052e0a58ec30296351c70f43b187620faa287c61d0da914160dc824288e3184c238434b8c720d2a049c0930f55014e31f862d0c5e139c188850700a6111468a4093900e041c84380931d8a1e5a281cb8d21b641445c3447388e61dc427c84d506ce407a27bc52b03ad13960ec91371d590e461c083910e85137e2cc8b788933229c06d8b2c89272c9c06d88a2891f240406d8848891b165c76344858e8a2b442be4083810602da070c0e108c9120e42480d30f5511fe7fd895088e3)) (q (ReplayFast.packedGroup 6 0x15ac7b78497008a28e4320404d803a037433785150b1a07246ae8829023230c42388f6f03ee072428b90eb227d00762fb804d22c612cc258801c80a7115408285a504b900760268475092e12d403080cd003a0a5c14e829f009a02247078053095e0a1c16b804504f23aac6f882a712b501860668297053a0a7c026801d011217dc14385f30c02040c6e48571094e127c0dd80608113163c88a8089096a34b4013810306b64472029c04d053e0a7414b85f30c2611d430082ef040a014c0448d2d1f2a040a029c20b040a0ddc17782e9003a013414b828708ea014c2b18497019a15c4030c451054e1ba2029c4af0af20ecc3a181d100a3123420c806709fd007614b804d095e0a1c15d822900a2007416282c305820ba4105820f040a3a7427380530b121194030808f0a1e123438c8a9c811f028c384808d002e3b6c7f9866880c31e743d24053858a184c23a8051096a013425785f30c02091410185a50f41014625a804d053e0a7414b85f70b1e44540448d2d004e040c8808b9907de1e6a00ec4b5009a12bc14f829d052e17dc14385f30c2611d430080510b1209e4029869706d61a5c00e81a70372440403085a50e9d014e13c858904de091c0d38207040616940304051809a12bc14e85f70c2611d4232857903d2155c12c805300a2125c14e85f70c2615e40f4855704b212d4026829f052e0a1c0818dc9059e10ec13b8243034e081c030c4c90f49014625a804d095e0a7c14b800b0022071c282820d0992014407e81b70f31014e02684af08ca12d414f829d052e17dc2f9869709922ebc0298045010a30ec3cc405380da12d423a8601004e023c880849702a210ec0bf87b105a9013614f829d0bee17cc30984750c020134030806d004e074c1a9837d00a612cc170827505d2189431e8341142e0b34191824507523a72029c29f0be6018403681d300a615cc257804d053a009c1be837f06ce158c228872d02970b6402c409988a207b4354871680a712bc026829d053e01840368027096a0df41bf807506ce0a5c143805309661064206878110f1014e030807f009a0a7414f806d004e0dfc2f981d3095e0d4c1be85f70c26026480c84b300a60b8c27381e50af210642ab859302950b6653f8b5f15ea410c758414b8b5e13e45b44099809a0a7414f806100da009c1be84b50be6074c14b900902b90186257804d096212cc24a8163053a0a7c3b985f70c26475c14b814100c2069c16c8205000901861b3920f04de163c3c1814a809b0d9c14f829d0bee184c43184af01120134027838b0092026413784b30f06058c03091d70282052e20c814b10f22264454871f0d45022623a858f01120e3c025920e891b2d9c5b58af116d2123455e423f853a0a7c01383b3047e37123d8c4a3181a0fdc16741518c260b340a884ac8f5f0d0432047a5854a25423d0c79d0d5629545088abd232e2b723cec0a302ce15623cdc29f203102c634b80b100d51e6655986ab12a2284455e869910ed07d619e81f4813f09e4320406780ce027a3cac2e908ad14be2ff83910a5e38923c9d087054d1e3e29f87648d43026c350478d889a369a3c4c21323c91e1e1ca839b0092467a3c2cbcf0485056e878892f0236435c0ad478388361192376c6ed0c5d1e064038de912b51dee004899a8eef3aa46cc81231e45124e24987de88f7464423d421795ea2d0c5bb8f3916fd06460c882168ecb1d943ea87d9097a12cc35588530fa51d962b687d8860700241814759a2e21d5e2b680588d571aac3fb46ef89d218ca355c7fb0ffa1aac31c82ff0aca15cc3fa850f0c0a4482355c7fd0ff61aac30286ee8d571ff43ee86ab0a1e165c31783150fa11d1e2b9850e8d5715cc3fd451981ba46ca23fc3190eae0cd2220c4410e5104c61ef8130876314641d841bb8c1e06ea0d0c1a10999089e57988a880a73a1411340138eb2004c02c4015805e005476d40138ada004c2b584af14222b74555828b0a1e0a8c153847f0aba11443558605216e014c52a40138ad6143c56e8a1115aa0a2c2cb876510ee1d7c3ad82a71556004c3a347658ad6143c56a8add0b2e28442d784190192157447787639a8211423adcbb714a91d6602c856d13851d3e0578d2080b32b1c2b9874f149e011c4a48a0905160a9c3a78a4f008e252456387591546036402c475989662b1a3a7c74f14111d5e0b58ee68ea30ba45ef474f8a1e2b1c56483151586165c2b29021158111864c0829b8e9e03cc230875112f214344c18597014a1d142c7829b12a91d564c087550aca25ea3aac981130624f42b9897f216e1c823a7c57312fd11863a7875512fe03cc4bd875112f2118445847558aca26023a8c56d13011d3e2b989808e9740b42d783ff0a411d1e174855d08ca106479a4721946215dc390473d8c36391a390ca310ada1cf21e2c3c5186e0d9c06687208e7b28c45168a070aca28bc259905708851cd61ca90b88e631eac45c80d9120116fe2df88c48e57034c44c47298f7a12cc3de85770f5e1cac39487b48e5715b43de472990a61ec2393c57b01e51c8e56a814d1ca62b7238fc8a711220f8c43c40ed81da20e238ec00912a11c5e079859b133d1c5628a85348dd3256c4cf86e912e91c4640391490f2d1c36468892b062a23722fac5ff1cb104ae09585f48b7f16fc4f2470389f24032242c5970909) (ReplayFast.packedGroup 6 0xce01984550c76127c8598f0f02ee3c12019c3531d6d008e25884af08ca180463088a08043009c00e84b1003211d425784b50606019c7138dd100a63c2c0109181003212c400e84af096a0c0c0338e27004e37442d48f0900a63c2c0108351006608a40118f0700c23c34200807d0cc61a741d5872d00a9018618182c702363cf403040239ba2100c0a2800510f1008603383030042006c0068023228a287478384031d6a201a029c0190962007402984751e02125a029c4af096a019c18180e518760acc1ac8773100a010c79e85a1105a38744034027803a0f942588019004e392402984b5092a12bc03384550111014e00c8050804f00640138051896a0c0a013c4af003a12c400c84b507ca009c03385db08aa04140578926804f0f94036914506b22594024802706a6046c79e86ab00ce380200ec05302ba12bc258805308ea116406e80ff01d60334259801901320c9c00e809f0b1e16343b585791daa0a1c20c8051054e03cc798899e8133026404f862504ea0d1a04fc0dd00a611d422c80ff01d6006405580b104ea027a058c76b074502ae25880dd003a125425980190ed6052a04fc01908ea18043078999054206648704099892a12bc25884b500a611d422c806f01ba03fc25980190c020c0c8738f8d1afa02241e083bd1f223e3c3b489270862129424f879f13664472044c6ab14aa2b7455e9085138501be03580ab02bd014e259808901fe056407580fd00de12d4258801908ea180405880990c1e0e8c0748e7101ba26641508199034a3e54124858d0bb639e425780f500a6132413a8e0f1be2027c52e847f160503a600c808902b202c404c80e9064e05448738ce282a301bc04480fd01d60e8c30780ff02b2006423a860113320a840cc90d281d30d0481886fe8133026403784b101d2052a07ac4af01620264044815901d612c400c846501ea406c37991df179e1eba0a5c8970af103d605a84650b1e0382074c495011102c625a8019060602240ac82751d7612d400c83030112056413a8bcf068e1894182409984f202242c4815901d601c412380e900321cec25a86350606187c63e80fd01d601bc01380ff026e180404c409f93721f2c0c489de8133084c8c3825921ce424c04c8f928113022404f8023016203a64ca901881af01ac0558162816311d424b809f070611e400880230962022402384b3003215e4300860f203639e204fc4b1011211d424b84b3095e12d400c8c3703fe0e642b581c908ca163487880b1083215740da80970d5620fc41683f91075025e15685a2811312d400c90f10962022400c84b3096a0c0c19390e719c6027c61b8096813f12cc2578fe72021025e00c8327096612d41818475092e05242588229073203a40218deb11e6086a044c4b3096a0c0c2578475092e0d9c878847902c601d434b8f3d0d56201c863882c80e31a341254061860603b40338f0a80a326ac4cd404d93ca2d7c5a18b7f1fa628d200cc4b10031007631e855e80330144102860108ea184c00e804d00a2018406e80f500e219bc7f48e45223a12cc00c835f040e07cc2bc88a105b613242518c110e461142038c061096a0144026801d0c2611d430080dd0cde03d400491b7092d018602881c700a201c40f4806080e30374044858f003a180476a861100e217142578e2e811311d400e860101ba32343098051096a01341cc849701121ee46e4864a8113007425781e9096a12cc07587950c26046416f8311012d0186102847080a312d425880dd00c20144026801d0c2611d43008c8d011218942c784970732012404f82750ea20c8c11e409f80a211d424b801d009a0d9c3378509095e12cc290814a8113018400e866f0a9611d43008c8d00a2013425986131aba0224124824504ea035c074809f0622193a074cfe1092d035e00e866f0a96184c23a86011a5a0e3c1d2820b08e1027e257809780ce0cd453b8a551c3a2972044cd5d00c20074337854b08ea180445a80891daa025c87586130c9d025e028847501d2092a044c613023243ac16f4061803a014402684b30af2162413c824501ba184c23a86010cde069428e8357092d014602684b300c216242bc81e901120134030858f08ea00743108601191a12bc2598eb7013e19bc2c483c700a200fc107809708ae3712028c46502a2082c13a80d70d9601420a8c37704221b2c17480508113013403084b30111027e3008475003a013403086210966154c044c5890af10186026801d0c2611d430080dd0cde0224030819f05cd01860308613003a0b7c06e866f224e0224257804d096611d43008629067619040a881a5013d05462b1851c8113007406e866f00c2184c30080250c52022489382df067643ac04fc645227d022630080dd003a018433784af096618a412a913f03ea027a030c495095e0464026801d0c2611d4300806101fa128c04780890c3a42bc70b84dd07ae39144ff81a50491023e68f911d0e2610bc2e491988113018407e80b10112082c08c806101fa11d425380b1011215041658d5d019a0134259801d01ba11ec15d82290c023fd45f185790b8e114410b87230dd2023c1b140898232357402684b3003a11d430080dd1fea15e413c836a80c301840078045241d018608c864a809b0374257804d09663dbc1748fe6809b03742c684b308ea07240268393095e))) (q (q (ReplayFast.packedGroup 6 0x1a0b0ca11022a143c023895102c223bc14e8ad5053f3504058429d853a23ba0b0cad5008e254414581150a1e0a7c153853f019a069c0b082b10bb60ba400e81ec856315748e6817b82f6114214fc04712a2284431f8ad5053e0aa417088ee85530a2c3758cd6853f2b5450881150a1e270c56e82798c0e0c7c626411584f223bc004811512a109e6004827912a10a768e4805884f315ac02c81ab1e4d045656a8a110b1214fc0d382790ac60914228866502290a5e24c82a6850f24a472e8b4684ef1cac230427396f642ac62e426f946a06ac49b4105884e041475e8de684bb190c1f889b484b33a443c3425384a609ca071c0e317dd09561a38345063a051a124c4fd0b5d08f617f8c1e845b2994116856514c108b65338a65210208b45318599047a12e4532423d845a080c531422d8ae6299210dc4431e4a1d5210bc58b21f9080e72f8442839b17fc0e641ff8c8e14a20fac5e10bfe45d20f6c465072a106402b8f9883cb280c39041d795fa23d410a8a1883a33cf409a800683973f344ac41c7951e2a448738a0111ba318c54541bb898211020dcc8d720b624120dbc90712dd06d62b6881a835b15b45a041a58aca25ba0cbc72d0b2a1bd437185af09120de20aac75f161905465ac81510aee2ad20a8cb5909822d6441284b30ada2d140048977064a2c3a0a5c14b045e08c465d414b98fe08b46414105884e35341178f3a81f7188c1a389a881e3153c2bc40ed8f6e0ac454640d5960a2c3431c82ff0aca2c1c8b88c5911ed02b635c80b3134d0256257877b1662025406c84bb000d02ae6f089f0812b12dc023899b148e309c31f877d095e2cc46898b55177630342178137036e1dba049c8a9114e165c45540078066024c41d800707d620e4798883e81270414003c09301561fa4003863d012a1464419409580121ca404980ab0fd2001c3b2828b0b0e18f441c850d012a3f5c7798eb30f56069c13d8712812b20e40048729012602ac3f480070eca0a2c3cb82a90f5614fc4ca827b034e208c3c4867e800f20e40048729107603c400388331cce16bc3a2902d0f5611140d2400781e220ec049883901561fa400487290db60e3400380c903ae1eac35987650b72065c1458cd70ce21f2c2ae82e90d9d001e41c8033105a024c0048729000e033425886ab0556367c0d391db08a1024e00480fb012a20e42dc876500121ca404983e1102a1aa409b8e0d1046134426b409581561fa40498095019203b48e6821301a9025604a808b01260f845d98367039502560198095107620cc11480ab0126205441c80090e52201c1f580ed06ea02b406ac7d901260f8400485d50e5102b628681490af6149420681ad20b216ca04ac83301561fa413d809307c2205441c8e4b100e022c38987cf1765024e04a8213107202b441d856b012502b604a821310722f4c7e180b11065025605587e9012a205401980ad034e261406a883304ea19fc121880707d601d473b40d581561fa48e68094815b025405680ab239a1fa2056c0ab0fd2025441982751072205400487290b3e201c15586f3210d025641c85b9107200240a585490b061444058409397a620ca019c00902a200cc07a80d501da05543d58711095e421c08380930dfa026c04e8095015a0fdc0078e3d1c6a08841158e3882ab00cc06a80ed100e02ac3f48155033e20cc3668589107612c435d86aa833f0374378415581ea002407dc729210e050c3ec40d581ea00cc05587e90012187406a883b0ad603ec2a4899523a615d48438107072a015c5ff40fb81aa20ec2b58833001203d401988071072167c07d881481ab20fc30e883901561fa431f859702aa3dbc06a883282ab474407a80330e221eac403879700121ca45fe8155102a033423b849709860d9c42a86aa81eb00cc05587e90c7e067c07a8d29129a1eac0da847709da002439487ab107202ac3f486db0eca0a2c66b81b78622051c1a341b580121ca441c9063026e43fc3b240f5833e15ac41d803301ea20e20cfc4af033e03344198033100e20541ba81b501561fa40198009033e353c2758ba31c46309a0dad10b1045067e41c8033100e057409b819f11be007440a81b509b2208a0dac0ab0fd200cc0a884eb08fa2e8c61384ed1c4612dc234802512ad067e0ae81371072002439487ab21fe1f62019c15101561fa40048729006614f43d581b5033e20ca0dac0ab0fd2054431f85ff0e0e162c62385ef10461acc29a881506ce1dc20d2c3e106ce179a0cfd1c90ec905460d3814b80121e3c394414585161e4a082c56b1066201c2b184510aea1a6c3554033801200cc00484af210d03d607686f5016102ae055883e81d3163c4d740e5a05a417c31640d58eba40b2055c0ab0fb102c62ae84508157002439480ab176e1e5a055c31500120bec394409f846a401c2c0407792b6215c03b88b8813310840af8163017e0592044ce8300b101f606c844280cb300c5fc85ad180d018630084cc80a70c8c05440518b321bb201cc5870bbd00ce39481430ec9009e009895080430064028802080473b9423040218042007425784b500cd008601080270962006401180d509623b242578dd1003a00641148033085e119423380b30dc20412019c0331e19008e0138dd100420074258801904523c2c0118f0d08022a74019c0331e1200e478384b500c9) (ReplayFast.packedGroup 6 0x30ba0e3c5fd0c0214047ed832a837b02848ea832a82f304d40788b9f02f214040b58bc082f32e7c2fe8601099a05e40b38b9682f30284097811723aa084412d832a826b04d45d68169173d05ce0fc8baa826b0f6413681bd0a6e03c405081c702f205cc280824b026a079c113424b8142188c1a385dd0bca07e416f89a9023a233432990451c2a32d40bb8ca282e717f43008465099a1d241fe813503f205cc2368fe3049505ce01780a1015e01743298655208a14e413e8cd502e6306213ece150cea2f42125c4311bb105e606680a10bba1794125855503ce0b7c0bc80fa8497004c113811d0266092c1de8ce684970284125824f98b6059c60c424b849617fc3008603072a169c20e810b0292233432a85390a762f740b48bc8844f17f430084cd0a0237620e3c5ff002609b40de853701421804301827d094e071c80480bd020e41840a4815f223645dc11383bd049e3362113c0a119b633d46338dc117c9071e2538013038e0ef467a816918cd071e2fe827d094e17740e381f903ea092c2c980a10c460d1c2fe84450bfe18041ca841d02c616bc11341c7837a03c405082110aa233948bb81c684fb004c0de80f101421794490812f0422079c2a881c719ce0ef4125ccf102d231920e3c62301420d0c2fe80f1088a17fc300862706ce0e5420e824b033a0a1c0ab8fd1038d09b60788c8702e6303c2518c9902d63142127cca723c22f820e5c27d165906f62ff85fd07b215e20bec1ab128905e6099812f17f605cc5f840f1840a03c46728bab0142334c2ff86010c060f3c21c8e9107fa06f4373802b045206bc62f817902fa4162078cbab01e207cc2f581cb093e129c100cced02ea30720e5ccef0bfe17842ee85fd239e339c1dc83a681e303c45d58ce7077a0f6400940f18bfe17f41e480f0837b339420e8bda819f292c52385971485028606785dd0bca02840de9167019e02841918200837b02840f481ca814307dc10680cf04e2072c2b38013049e02841da828f041606f2127c0cf0ed6051a067c1cb0ac6093c2fe826d04160acc05a8a45019d0ace0e5856700260834105824f19d22eac1df8c9b19ce33842538173183909b6159824f04d90b2e091800684db09b419542b38416093c2fe80ce849f17742f2820104a2093c327420185660802161c3fd0cbd0ace2b181ca8403072c2f285fd03d2159c81182b300c2188c1008506856717fc3008627016a0a3c050801f08d10a3e2f085dd0d6a148a100c1cb0bca128c10583f4839717f42ff81cb041a082c1008579190a2eac01783d907a60f346738ce9154e33920e7c1cf0b3616545be41d596da245c5b741cf89be2dd20e5c20d041617fc3008627175617242ba8ce900260f041df8ce519ce0e5421b87c3085106f65d5816199d20efc67340cfa1ce338202cc58f01160fbc1bd842a80270acc0094027862a13a426a8ef70dde174c39383088027009c02c801303962a9458484c10d5501660138009002615944a540138a6e075448d828f002501462328fac80270144013801302c21aac09380270bfa033c31c8c4702a2011c4a98be300b105861a580268027004c260802680271aac06e80510026271400489530512295c56b80cf004e18dc55f81610c6a143c7e182a50426069c728833682c3009c06785fd188e2f8c0a880599b7a2ab2009c2bb0012254c0098ad700a2033c01385730bda143a028c1cf00b20584028917111e1014602880270ae6143c18d876082c301440048953115a009c2b98f170a1d014601381610c72011c0de89530c0a0bfc2b980510a1d0ace2598026837b0584013823d0a1e06f44788599051f181431781770c5906f63ac802682c323540e78059001245c449c40cf804e1884067839f0a1e16340b0800912a603cc2cb858f128e0a3c02c40cf819e05840048939126622b44a9831503aa248c2874161856606f40b081bd019e0b0c46a8e6714a10b0e0138747037a0b0c013856511d242dc46542c39e0606ac29f8597141906f63108027073e163c28782c3037a2a6455c85650a623d4a0dec2cb0b1e2a7c01384b3098206f435542cb8a1a0b0c0138621073e143c2c7859705962a4c8168565152e3a2c36184e90d490b2e0138621073e143c162c597051f14343a541bd955a0a3c79240cf8c4a033c01382ff18b1033e0de8047019e03ca161c4b9004d033e0e78059019e06f44e08e6511d50ace0e780588397159401341bd837a072a0eac573004d06f60de8027008e189417f81cf00b2254c7338c5911e1073e2b68026837b009c3ab80cf037a011c0138565137e252c3038e67189a1b1c47441bd8c4a009c30282ff2241033e31282e1004e15b402c81cb037a159425582ed0c4a1bb43028acb11d2033c50541cb8e8e009a0dec0270eae011c4a9816195ae399c478414d83961182044c31505f5009e38e808910ee009c50881d505f50456359838d039e06f480591348113284456e875b004f011c4a8816110ee0acc47781151556022428f80db1bc2009c4e14115822a143c15988ef008e25440b088770586016401389c31bc2380c62080cd000e069c07384c7153a106455e84090e4a412c0a64027808e0aec01342c3808e2544159907511dd0ace1598ad485833784069829c8567058443b81150a1e011c4a88a111a762aac56e859722ba00644e1429d896a)) (q (ReplayFast.packedGroup 6 0x1962fe8603128a350c4dc405f831a08140b08013006204f408e80630ca61a540c682fd05de03b401b81730bfe17f42b3805f08a2019462a8c51002a021c0a980fb82c200c407680370c1216b409e811d00c6194c81d850b0e5a26942a240878b5a31dc62880a10c4e08a412289fb0426172c285857f18d61a7c29040658b5a047403186530026132c0b4806518fa037c67c40658b5a019465c8ca305a605ac65a40658142189c12285fd08a216b4183816b00ca021c09a406580ca32fa043c0150c0200b42fe8627043208ac0c889fb120224548ce829108e6065a032ccd105a6333202fc16102e604f404d8031023a018c3299045060e063417e82ef01da00dc6588c6f192a05a467b8c7d199237542d74031831a03b404d813d02c2004c01b81730bfa00c4102856700ca017c6374065814217f430086030b5a019462a8c51002a0aec07d9087032a077c090800680cb17f402fc125000d00c60c68205031a03b404d813d02c2004c01b81730bfa1804301856700ca31540188c7b17ee017c0838655029214e429d8bd120c202f41658c1280cb02843008603010e041c0328bf317ea005415d816b01f60b4c602408783ba16b405080130bba179431185fd0c02189c301817f18a232745fa81e7068e03ec64382df066202f483081092206021c6458a5c83cf3144169816b193105fe0a480a10bfa180c00a8369057603ec0ca81df02ce31dc5e482d317e605fc6d441df981630cc0b582d3185d077605086010c0632c46378c03192a041c00a82bb01f606540b38c2a837b159c009418d98be05ac67684a30267059c60e40ed8142026c09e8161006e05cc2ff85fd0c06266c07682110bd6063405091d518be06f42fe8a8e81db17f4301899b027a058401b80ed065e0ba413589f10d1e04e45a9805f005a350a076c037013605cc0b0813d01da17f409989a9057600540ee81bd151d07761028c50837b004c2fe8007031212dc5b44133806e058409e811d05de018c32d869104d204cc2fe8603133631042fe8603133617fc0de41338bfa27c2076ccb118aa03b40ee802d006204cc5fb41dd80be196c32e86910cee229465181dd05de1afc65c8453030232220eec9a90592059c60940ed98aa004c0508623065e0bf41a3803100be196c32e86910cee322441e8cb9196a159c16940318bfe18043018029005a00c4015802f17ee329c5e88c7b0212041c0bf80ed17320f420c6c11d00c6196c348826904522dec0f3818d1cca077209ec13d0496093c5ca413d84962e540ef8bb101362ef430086031a9e095c5e0813d07fa0ffc2028bb9172207bc8308b9b017a386a09ecbab04962e540fc803702e62e9404d8bbd02c217fc3008693089e08a435686af01da04f43488ba104d63b6c19782bb1351095e0b58b9e849707e41259160849f04cc5d5424b82c2089e25f801283f30584009803701362ef42b385ad01be2f0a0efc16107a6004a0b0c03702e617fc2fe83b902c22e940fc8bb1044e2e842bc818f0a6e077c8f08681172219f43e18417176a41745dc422782c245ba0fcc09b02c22ef41dd8bb5094e05e65cb8167173d05861dc8173013617fc2fe8161196205e467f83bd1a0e15e429b8ce9040a129c64a8c2b1c2a411432988cd024631ba0bcc09b02c20ee40bc820519d105e62ff85fd013615e429b81791a0e05cc6588037192a38548f0868117d619f420b905d1a1905e62ff8601072a026c0b98cb1006e189c1a987c31d2246245f58c950a6e47820b0c3b9006e05cc2ff860107820efc0b08ca719560e543e1886105ba0ff45e88c7b197216b46654161877e0f040b0820519ca18044308ce682c300dc1dc8173013602842ff85fd042215e40bc8161093e129c64c8175181d05e629b83bf07820ee470a867b208a14e432988cd02f233ec253849f1842071e0ba8d0082f304742ff86010c060e542d391b507fa19d40bc8c010242309425185411a1605dc67a4179823a180430185ff236a1f0c4da84a702422f1201bc0a1013633745d480370142334c097824e806f00dc2fe8006806f05e432a8539014200dc5fc812518b500de08e80a10bfe18043018d4f020e05240e38bd9005600dc03d8cd907fa0e720e3c11d0c02180c0509061017a316c0918c1882f302842ff86010c0627ac66c817916a625f402f806319062f64016811d17f2334c0768d4f020e022c1ce4179814227ac66c85ff0c020ee41df8cdb06a61f0c90e8bf90ce6129c0908c1882e7026c0b981f919d105ce0fc81f3014205cc0bc85ff0bfa15e41dc8cd3190a071c06f8cee82fb17fc2fe860302fa29fa0f3c5fd0bfe2dec30086270c0644dc3218ce5085a0af20bcc173013615540bc41c7805e17f430185ad133617fc46781bd83562dea0bcc56703f2052a0b0cc8f1929052e0b08012826b327464382d3193103c6050814b17b22f341158bd481370f64078809b026a05ac62f4135838e129c0b5812982ea302a078c13504be3b3a04dc13502f203c40de809b0251071e2ee85fd03f207d204dc13501e202842ff85fd0136029c12f825704b611b428085791932337c65a8d17199a14dc8f0823917da15ec2098d10837b03c405085fd0c0245dc10882ef059213342808c7302ce30ba094c5ff0bfa06f40e38c9918e615e40fc8537196a38548228653119a46c40918c050252) (ReplayFast.packedGroup 6 0x2de2cb80f280f3166439683730405007e02f84c100f241d402f8063021e422c05b806301f6007c00e8079021e110c06c8f2505560dd40d383c515d5043e07d801f003a054402f8061021e2a84585410f961202da07dc063065e06e4482805f097a004c3688573121503c618a86d8816f054400f80890ec901e603c8151003e022451240a18aca017a043c57700bd01e62b6805e80c712e402f40618ae6017e030805f15de018c5a1801f010e0dd403c408780c62d0c3a28b5080f3007458640638ad62d540a8805f00722bba02fc05f16aa01e4515801f00c62434369808680c7018c515405f803e017c5a180c9014205442c5838516a2243451580dd002600042cb80b71fbe29bc18a8cd701db174c31740a182a22d442cb801f00be2d0c064890d014214247148a2a814328ac02f8b430b1614d40d380a0816f2cec22686d102d613e2032c76102a1017e0a8801f00ca017a050c0090a7e25d204dc5090a41021e004897480cb12145a840338892004a00fc0330976007a00ac373002900ce032801f006606d4032801f006613140328809003e00cc3c580090e521b5c2bb808386e6004a032c08700ca00244ba811d010600240e180650bb22c32043c4af003d020e44880658972007e00f857300c9007e00f8a6f145600244ba80831121019604380651452007c536888f030e3e2c0a8406580ca007c537801f001201944fc886b12760a2c3af84b304590196043809b10ca054418a80651121026e0c3809b02a2009619a8025089a092204dc18702a23e2c51540878012118400f872114d2221c041cbb702a1019644685970c5e18142b2888a804b15dc009401f803e0184012800912ea2244515828b00320552030c06116aa28ac03280798ad62d0a032c90d00c700248e4897480c32434004897500c22d0c5a8855d08a235045154061835614fc5154025803e00944ed889100120b044ba405f801225d483a890c804b007c004802512e9010e1fc8150807315bc0098293016100de2b78012804b22444ed89131619007e25c84c10aee004c00484b3003e0a6c44384430dae0dcc59b401f896615dc0098009004a007c42681850da208f44b9401f8aee004c01b887b064a007a01bc5770026061401b823d0f1a06b201bc57700261b4411e8325161500960a884b30aee004c2b282f5103a0fe4410401f8ada2222000c01f000202843118627006e00942e683dd040e083c09681fb19de17ac25380390a86339a012c037000217fc2fe80250af2083c0fd82070a6e04b401c403780be010c273801f00020284311862707be00dc2e685010ac6007c05086230c4e173422285fd0e0500de00f80010bba17f401b405f893e010e000820f040100e600080a10d2e321466985eb23c22f6a01bc1fb03e900c6221874108c1007e00f820f0001007e012801f0bfa01840188000803f00940508cd3003e00042ff85fd0af207ec10385370bd632148f08bdb0d2e00c6096813318bd00961ef8000803f16ec311801f19ce127c283401f80020f7c0098ce90bfe180431383bb19ca0f54021839b185a317c1aa8429082a05a46704001803e15d4000401f803e00c42518178803f00c424f80130bfe17f4300801f0a8e17fc3008395006d007e0098031003e00dc1de8024806f00c42518c2102ce319200fc01f006200962518c2502ce319a00fc5ff0c02189c00f8013006200040508623077e00dc22f803918de018c8e5802500be32540328123094630aa02fc02518de028401885ff0c0644dc041805e80cb31bc0508cdd006200042d588cd02d2196c67b86910e66097c2a6808304423322031cc6f014200c420b80b700bf1ccc0b48cf6806f004c1df8031094600dc6158013077e059c6374037806210cc279841d081e17f430084cd023a00c425185ff0b4e0ff42f184cf2302052401b8d4917d100de08e8d190d4e04e45c58bc502ce2f22018c0650c0217fc03c80630bc617742fe803100020e5422f81a106a63a4420e8687001e028412c822501e200dc266811d07fa017c0b581af179101e6018806500be000403c8087002617fc2fe860108be151a043c06500c6017c2ee85fd0c02178c0d084a7025205ac02f407982d6319202fc0650026018c01b8031000217fc2ee85fd0c02178c03c8c2f094e068402f8d0a80f3059c639406587b200c2031cc5f02d633b202fc3bd08be0e54680403784ae2f02018c037175600dc0188b97094e2ed45de800100be2ec41dd801480bf00dc0188b97025e188c2fe860107a6017a01bc001006e005431185fd0c020ee402fc507099900de05080010c46189c2e68031006e12fc253812f029500de2ee85e3185601e46ec801305ba0f0461040318c02189c05080010aea158c0878dd91892188c2e682dd084617fc2fe80570142000431186270b9a043c6ec82dd038d00562ba80128003058409e8031023a018c32d8691031a0bf4177803700be0004032817d04cd00060b0801302e6021c2b3805f0062026c09e811d00c6195432880ed006e09940908001196200546f086668003058400980310996063417785fd00be180c0008181004500062fe8161002605cc0438567013600c401b80ed027a047403186550ca2017c090802f0002114462a80fb0029000613280010366064c153412198a2325419885ad02d604d2043c2050319)))) (q (q (q (ReplayFast.packedGroup 6 0x2d9c5968afd06ea00240798f251fa6001c0f889ec82770fcc02c801f148604ec01b407f80b201fc31e8013003e00dc06e855f02a64134596413b82763dac3b7407f9486011c079828b00fe065c5b384af052d065e03f8a4300b2065a03fcb890026016401b8b8d002e2d9c627907080b306dc02c8009035a03ca02cca43006e1de403f81bf00b2011a0dfc0370da603ca03fc037038e2e240db801716ce2cb45218afd0896002407981bf00ea103473b804d0ade01fa0dfcd5702c506de01b8a43171a006457c89ec836702441749024806f00240798925006e01340d586fa806f15ac5c48037036e06cc5c640378ad62e245c68037062206ce3b080b0806f47742b58b67171a2e242ae845107f200da0d6c4990286290a0d2c2fb1485065e00f8b8d114e002407982f30d320a745964193925224942cb892a82db0a043eb855d00120a0405b81cb009a176406c813d800e214c11340b7933e02dc4cd40518832014209cc58b07021c52087c4af071a162c62483af1b3a11ba086d0b5003d01c60e781d480b303742c7808b021e016409c807081eb138400f40d38326007a051c4dd003d0236429801280ff0dbc009405f891e05b486e80db021a126202ac0f3117224dc14f899a802f067c00e914723e609d47b2819505fe18fc170800900be372425b8013072a196407a805701ba065c09a81b30f0a01fc042823b00aa454423480a90eee309c12d87d7093e128400b85371a7a37140468559014617dc0918c69027a06b202ac2ff01ba13bc61381a5086a0be42bc404d809a07e402681dd01a629fc02a801f038612ec6de800681a722740e181df095e01360df800716be077453f8b7f03ce034c02a904f0962004c02684f905d2113460f8b7a81a7070c0df80d3000d077e51a8d3b163d06fe51a81c3051606fc25f8b7f209e004c5af81dd14fe41c484b8b7a837f06fc44e84b503bd07760e1832f05ee28d417d8b7f176e2272069c89d01a607720efc75f163d06fe02a8009131228d417b82fa80ab002402a40a18b0e18f407d405580aa028402a8919065e07d45bf89e5001226241448b770d8a28d202ac1bf001201520dfc61d0eea022c0a9858f037e011c0878059067e01c60389098837f30dc06681de821f011c02c81be80ab262457a81ef08fa28d402a8b5f038e2dec13a82fd068240c4188876f021e04dc03a829509c507be0038989003a2c7c06c81dc838f18f40e340a1946a2d7c48c89890eea0a2c05081ef16ee335c18882e912c2051c1a041ef93ca2624145891916fe1b145bb4055946a01540f78b7e80ab0cbc0fa89e500122624144805f0c7e2dec0cb8589225609ec0e38b7f062238dc02a860718da059c15f41f594fe455453f8009123226245bb82a9146907be5bb827922aa279208bcf690a7d028605082011066079c53f8af5208612c400940a181422dfc4f28607063e13d435b89f50099028657a81171066079c0f782e908ea12c460f8497014207d45bd42019232045c53f89e5001226243a6853e822f195c4c482ef028603340b1803d022e07420fcc4af163d07d623b871909ce30441f086a306ce125c0f7c0cd01fe050c4c441e7963e0024584898883bf26240eec1431469071e2c48192838700244c441b98012267a0dbc9ed14860c7c5c641b59f363e5c2688ed0836704cc88241ad9ae6365c11c8d628003000487741a5800219b20d0c0010505065e00091d281f3000407c41938002311a0c8c00121a1063600090e482ff000419e417d8002352a0bcc0011a6105ce00089e682c3000424d4155800230520a9c0011fa9054600090c28297000485d413d800234ba09cc0011c1104d60008fde82670004120412f80022282094c0010d61049e0008fe881f7000431440d5800217ea043c0870555030e4cf8b7f1256399c5c640879bc216fa03cc0f3131243745e94065801216bc139406380023abc15c40618e3205ac841405f800218fc61b8fd50c922e62021c5390585007e02f8061003e010a030c06300ca0ff402f8087002612cc061844700c2119403c851f06e21cd203cc05f09660194043801300f20dbc2b68b0480f3018402f84b300ca0ff404382ff00f1030e031805f0966030c0328087008e004c2308ff90885030e02f84c10186017c25988088187018c03283fd00be021c009848706de030c17f82f500f315b41ca80788187130402f407980c601941fe8087002611947cc844708922ce2032c05f097204a403080c300be1304032812f02a1019602f85650ada130407d831100ca054402f856d01aa049c36a406580f2276403289d681f7017c0438079002642740a8812f01aa275442989ca81ab021c02380fb20da0352097c0870026208440c8fed103d04b62648012818704a402f808700262b7c42980c2825312cc02f40fb80f203ec49640c38ada2bb2050c395228a1254061407980be00242b2856d00f22cf44b78a27014206dc29f40a18142017c176863918b101e60a8805f01420bb42b9856d0c72002403c8b4112e631648b8890a80f3021c004805f0ada12cc26084b9002601e44b68a25160a40fc40d40a1803e017c021c57314da02845358087002612e40218a6882430e0c1c98742803f002400f410f82be0c34123401f803e017c0d2801f00be15cc4b981510ec2007c18a893481f722bc07986df1269) (ReplayFast.packedGroup 6 0x2400c81dd08ea07c20f0c019009a11d4494800903c108d68e4804c8413082422842338e5a0132105cf25000d082601b87d720a1062e53b818b16d1078683e899a80e700244a2403980720132036c06d00e61b220e8c009004d070e0c08b488367097c7d34135897601fa07cc9291c16266a04ac143143101fe07c8c27088a03b400484b90c7e00dc09a809500fe037438381479e62030a03fc13501f201fc18b82e91eca309c812911f096e11a209ac07f062e0ba47b280f9184e0c8409740ed897218fc09a875106220024013813b001a050c1538a4b019e03b209ac4b90012082401340f98972002407c81b3004d03e625c813505d2051c07c856b009a003470581c281f312e40a3856b009a0744004895b117200dc07c8dbf126d06ce25c807f026a0ba40d984e7001a18fc4f9907906220d1a0e8c13509ce01fc00484b9001a18fc0e880171eca0c440f080a10e0e030c31980b70286033a0e8c13505d2002425c80f90412215c4cf81d11261051e25c813505d2051c0048931041300340ad41d19b8e24da0a3c0090972139c0d9899f016e3ea209ac31700ff12e4003807f028e12bc13a8281001200342ae8135006e07740268143035628842cf8a18836700346f0417d810601320a7c0b7032606ac0d9414784e2002425c863f029e481c00484b9029e051a0adc1cf054d053e006870f02861cba09ac901117240fc46840a59f3a024611c8fa480ff0a0425c87d708a201fc0488451050200340a18a471dea292a048c4e70502098c25c85b1012901fe1408263097200244cf8f1d1335017e05282e4807b348c11c8e42801b12e4257800d0012421c8f9803d006e077402f856b009a41bc004871700fd00f60068009007a024400680db10ce12bc004908723e6123c01b805f0cc211448e482008123267c06d88aa807b12bc0068009210e47cc4b48883007a098c5108135029e024209ac00d001212bc84391f3091e43fc01b4091891e017c11a403d801212bc0068fd9210d00360668163002e18fc1198507015e05f406e8135083e12dc25c84bb007a02442098209001a09540ad81d10416092a12ac15d05d207440de849d014508ce31f8267046613bc12a42679b920ba418b814789de051a119c63f01c600240be80cd02ba005c0b184af064243c425c8007046600f42808097096e099c06c8ae900662cc2133c99b0066256a119c4b90c7e038c0038009002e12bc398817d0b8201340ee81ab01b214fc51041b3806e064c11980ce82fb03340ae82672212033431f82810692058c00b8f6503c205f400681b284cf30b406e812e846337cc7c082311e89047e74a811f1e19097e7d584d11dad096e09d802084b3183c23a8433086212d477c4257860612540e8424f8d1624aa125c32d1ec9071e45c8483038d092627380a2848f0e248f7423d92b641d447a41dd816e07720c1c0b7211901de01388b900ee266c4918183133d01de4cf8077066a060e18a893680ef009c11e856b009a091c03b895b10ae060c39484cb03be10342228c2c848f08f4123899b0492215c0c184bb0e510926013818b1171091e6f1823d847a24da120c0e9014508f642b8461030e3e2c4cf40138786004a11dc3bb002508e61de8012844f0efc00941eb8782004a0dfc44d002506f62679018803f0fb400f419f89b6007a0c0c4f1003d03e6275801e81d311f400f40e58ada0ac2056c3cb0159029628f81ea804f02944cd893701ca162401b871708a2009c00f80f9133e02944cd813b128a11840c08f8a804f267c052899b0276251418a80e908c2174401340e9814a266c0cf804d095e25a42b0875300250396052899b027625140cf804d133e039400f8937006e0c54317902d0ba618cc26890f681cb00dc052899b027625140cf804d133e24dc18a902d0c5e0f840df40a5833e01344cf85ab01d200dc05b81bd08a2181439680a501ca45ca0dfc6330ba6139c0df830a837b089c0de40a58b1e0292113c99f0b5602dc0cf804d006e40b41f08ec70e8a3cc44ad8367088a179a074c037133e067c00f804d0b2e40b41f180e912b5067e2b5899b0aba067c4cf803708a2256c113823908c23ca45d1423988964632113cf39003d088662190d88433190407d419f933e08640cf8945019212ec42b800723b224da10cc56b133600dc10c82b1128908662b580dd065e19043834203a0e2004a0fcc0b70452077686e803703f200dc86e855d03b908062ae804c83f302dc828845083eb0ba460f41f1a0fa01320f7c95b22e223d20f3c84511362144733889e83bf0dc400941dda0de01320eac61b1e11073e14582891359071e45c81c39bc223120e0c95b035623d20dfc13709c106de2238012835b15ac02641a58e8a00da0cbcdd3006d04fe90d8012827744ac31e8589027615ac026827b0b12164c89180368277070407d4117827e007a03fc56308a100de08b807f003a01fc01b8a8b171a229c5218315200a12bc5b3407f965a01fc00480f30932176208bc925148600dc5458b8d062a0ccc004811701e501fe1f98b8d006e2a2c52183150349016683a804c806f00dc5b384b700fd00de02c801f006e229c03f8a43171a12c41798b2c806f0fcc02c8037002e2d9c5c68c4f02762e2452186d31eb104ee5218059003e00dc5c6863d0ad609ec026813b114e005c06e855f02a6)) (q (ReplayFast.packedGroup 6 0x64026800f006e1d141b38d2d019a02440e38087030642aa048c15b004d014e0cb804c808b12cc02980090032007402a800f008a001c0488c97041e02846b280971e96093c0fc81cf0549025e7748195024639f2048c04d01ba00dc0508147215501160298055001212cc00c804d001e33ac7a28045003a028485580971f220244127409798f23dc403cc0371e62436a022c045019a12cc004805500fe003c03c4091835607e203cc00702b601be2308da710ad01b61b381a480ab003c25983030121014e0048023895e008c066804480a33bc42304045803212cc23a849706ce01060d2804c8047006425984b500460134258800f008201bc022874503c201e429b8931117224dc148840d09f2149c1178013080e0fa418740459392256c73288f480830064259804d096208ca011c4b3000e006402684b1001e007425780231d6a077c0d24023804e008c6f08da710bd00fe2b181e0803312cc2588019095e30d42b5841908ca003c23a8497096a14cc0038041012a0c0c00e803f0d2e08341188f0d122a062446e40418966006425a8007096212bc61a856b083211940078045003a057402090f1012d01162588019096a12cc0228475092e12bc61a856b08ca1064295820f01ba001c04b8191018e05ca022c4b3003212d40038475092e14cc25884af186a15ac20c8465007e1a5c1068f0d0df208c4235403f9c8e36140928f0c803315ac25a8019007e1a14022838d096612c423a852d040e081406e81610bea114406f87d703e6014201fc045071a162c8c584b3096a006402584b107f60c0410280dd007e114408a81f3021e037c3eb8051814a1b92022c4b309620144257841908ca011407580ff0032003c029806d19d614b4103913502ae461c0b04053840a0062028c5330031011600c80451cf612d425980cd0962003c2578465083202540238052808b072400cc56b00a2011425884b300aa21b42c5838d01ce12bc8ed86b30272001c22885090bd2444401b90d509ce006423783e102b1006600784b309620e34257858b222203f422880cd1fc602bc37c801881fb0c0c0338f071e1208ec11c809507b6354204dc931133e3b9c4a24055895e12cc02a800f00a212c42328419096a025618180671e19024619390e71f210156259805505390186109820880ab12c408e84b3001e011c02880ef019a014c833858d0201014e37c815b00a9014607f80cd0966007400780370aba1144288801982b60062022c00f096a24ba01fc00f08ea183c289814b024e0abc1504019806e22e449b87171c51003e029856d096a014c007838d07120184309801900fe0ba40fa8045048e10647b88ceb0626074c2958150801f014c007800700c207d42ae82e9007e002423a84970206046423881fb087a1f5c74c403f80c2006430982e9007e011643481a3044900fe03082e90962014c2b584af0032003c21e855d0fae3dcc7ce80510626162c1fd8301022a043c0488d88801f014c2b78019012a00dc25780530726003c03082250136012c022803f0b163b748ed842b01c20ba422883e104fe041406bce53125500fe257801900a6011401f800f044a0e4c030846508320ba40ab8f711c1e37c40eb409b81ae014a04ac56b00a501860298019012a12bc25a8121008a03f4030809b088a085c0bc409b80ce15ac04d412180a6025406bc3931a5902560298095186a12bc03081810ad6106423284b51b8611d424b80070242035c06e82ad0232074a090c053012a12bc0c08dc308ea125c0908c3500c215ac20c84650c2631c427b80d48303014c0048061096a02542578c3500ce15ac0038465083238c475a827721063f1a0bcc56b0831056672988ab1b362daa04ac0530ad602542c584af01ba08620abcf991b0a08e47d0409580a615ac06684af003212d40038009012a055c4a28461133606248414157828623443908a0120fe291a030c56f00a7002425984af009a0184066801900a612d4003815502ae11820aace0b122a23744689197125501e6705818a80df2454705846080a70134309801908ea12bc0f884b100a60ba460f8465083233ac7cc806303be0702029c2e900f207c4258806101fa12d403780dd0142014a037c63b060218948dd405380f2372402981f109620184309801908ea0374031857908ea03f407580dd0d9605e40f48155047e08441d8870080a701bc23a807903e2128c258806101fa03ac3098dc902b23ffc1748c1f03c615e41d880531ad9056603c806f03e212c403080eb095e05640de901b033e028421584250c4a1864820406f88ea01e40f884b100c203ac257804d0c2600646e4806f02b206f480d8181033e018c174873f08ca10646f881c183823d12037c07903e2128c2588061096a001c07e804d019a01bc174887f0467077c04ac09512b507c624a806083c308cc2284079896a01842578007003211d403c80cd1172062e0a188d0813713fc0c5891480f307840f88857133e06146cd867909ce028c1f0807880c3026c25984af00c20786026846123921c82030c4b300c2013404d8475096a001c0fa907d02af267c49b91971289026e259801908ea125c1b3815680c307842578019009a184c23a84b1096a125c0048367049622e43828915037e0954468853f00c203740e08c1708f21d0c04d80d484ab001c6d388488497) (ReplayFast.packedGroup 6 0x642b580210032005409d80091d11008600c85750ad600ca00cc77b148e2cc402a8a4700320084369877a804300840268a470012266c855853e804300645c780c90aba1144010803680332bfc5988037007201342cf8019001242aa00cc00900322cc401c804d057a00544cd8f2501da001c2b382fd03d9006657f8037166200e4026859f034e2e3c15e801508a21f5c00c9051001209d41888213133644fc76f820a807300dc00a8039239a15740304039971e02c4010c9290cc20854523401988a21f5c8104015802a008400c877b0eda050c5234033811a013200cc021003200240324019802a008401980190072002405b40398372010401083150c66139c0048076803300dc00c803b0b2e00e201dcd3b149500e606d82ab00720c543af86d701a20a342db85d7007615f41a7864d0d1232442e98bfd02e218b201cc62f0ba61d7a00cc0371156219c0498315189609342e78633026e0f8400c4033966a2884004822d0042220c5db896880430054029802100662cd45818a4b152200e4495803704ca018c04f8009029e014201cca4b0012267c29f81a70072098c01b8e4b009a16342ae817b048900e65258009133e050c066853f034e1dfc0b1815d00ea021409b86a9006e136408b8e4b009a16345ce853506ce16c42bd840a8067002401b8033004200e44ad8089143100e601c804d058a014a01cc0530b2e00cc01c8021008e256c50c88f50516163485e82131c0a16c2023c597008e16ba019c02100a608b452e8a010012251481f8007006e165c2d790270066132c53b403980b2008452e805300e6280429f81ab0071016601b903700a5009e04185208043002402c80210da6009a010c03700120164029801500ce08540ee806f00f22a440108fca80f301e4286820080f3016402985971c5101be3b1803680cf00dc00a819300a6016449588dd001222e4126870d01d2173c1f082490c65018e01b821521b6098446e4059802a014c02c88d1019e3c0c5004059819201345258053090a00da029c015171e00543bd8015151e02245234041801224da00ac0150ad6010200ac009002a25145008053002a019c46e822d00b2018c52e4067802a00244a28067140101964a2822d10e634ec500401580120054510896900ca2404033c56b046901960788b3480c70dd40d6405986ce032422d817c802b15ac00a804c80ab34ec4544053a2d2050a028c29f0099011e2b78032808b06cc0da81eb0bf100fe7d18ed309a23e7a01ec23b03d63602011c03d1c8100860d582008033139c07a400f896600fc00784b1008e009c01181a700320076839804c801f12cc25a84af007e007401184b1001e0c0c0338c610042081c0978d51012a089c0f58f091e0e129c12b403f895e12d401f8205004500fe011847500320024259820701ba00fc2b18451008a018c2c38007183e1b9c258800f21ce0c9c6be8051092a12a44794051a2223e3411c8f8e808b12cc007803f0032008c0048c1f009a12c417581ef21ce0c9c0ef8f8c807f002425a84b30046006402684b108ea00fc272819b033201141b38d2d01de014403680551cce00da028c367004601441028019096212cc67589990af101462598d2d000e003c03283db0606439c1938078808b008c00c84b3034e014a01fc0190966008c02684b108ca1064175803f03be08147cc403f8966006411e804c8047002402280510966016400e8009004e00fc01184b1001e12d4003806f1f8e02aa037c1bf04ee3b9202cc4b30962008c01f8009008a014402c806d925206fc48a40598032002425984b1004600fc022805100b2015623081bf13350146263807e808b12d40224021803212cc01084af0db90116259800f00a2007402240518966006401f8023009a12c400784af00a206fc855899b0a7e291a029c527009900fe25a800900a618f40118445001e0a0401f8587072e0d1c129832c80a7003c2598303003200242d58023009a12c487383271e7e015400e85bf095e0c0c003805300f21a5c1068deb19963df2029c1b708c2399448a4023801212d4011805300ab12cc00780458606439c19384af00ce3c12011c4b500a6008c022858f095e0152022c4b300a6003c02284af1a5a03340488055803212cc007804d00de0e1a022c07f008a014c011841d06ce0064259800f14720134037852680a7008c02284b300320134258800f08ea007425a8c1700a601540368065803212cc043801d0962003c2578d2d019a03ac04b808108da096422887d700c9025e026842b07c200dc061850d01ee03e2043c41b083e10442578d2d01d612c4312800f08ea057c0de80a30c320ad47f140558966006400e800f008a008c25a8475000e013402a841b083e10442578d2d019a03ac0af81bd0146139c0aa809a80ab11d40118c17096a01142588055058e0c0202ac00f096a12cc18184b100320114011801d08ea305c029805480f33c146be918f024a24bc71f4055809a439c1938f3f2156015410880b504c616f40a78f9280ab067403c8f6c80a716ac2c3846300d603741b6830321ce0c9c79f85c90b763df41088f930ac606742288f6d045632b406b821c807f12cc00c825b009a12c401f81df0479011625a80090966006402a807f008a014c04b813b010d025e2598019009a003c037c007038e06ac03740878966))) (q (q (ReplayFast.packedGroup 6 0x129c6934001800e002467580471f32185400180350ada1594624800f00be1094000906080ab0edc0078d4e8007033400480350e5233ac023812d0d2e081c1068df303f63d147c085eb0006378476d404782ca402400386150a56052a01acf0d009a002401a8d85024a427c723812b00cd00d60038009023a011c08f8e47097a1a5c6f99119013a003c8a080c1090202e46a784b91d2a33ac0fd8207026204a42f58f451f323e840c78035069a04440ff4047800e0024786811d00aa391c00784b9097a00dc34b8185031237cc103820d008d015605e800f228100ce0df8b00804b001c30d81d51a3a08e47834021801e001c2b6844316c2020c00385650e5a2d92005c007001612e4221400b800a001c005822d030e1304003800912d6041c3df8e2705e237844e9400b802a001411681870016008200ec00500390086002822d1f16287a00ec7bb0039002e0028007045a061c0124005800e0bfc03080070aee00142b68573001e002c00481070042391c02a81bf0066287c51980830e8a2902019c021028600ca02ac00f0042014401985d90885008600385770ae6003c02880170016002401887910f7e1eec00cc1bf231900160038005001e014426082f4800b0144003863906c2001c23280190f0638bc20e84450016183406e86d5000a46641a080210a560e4406a8c7900aa032c0a040218682002c00785a7232a050410f8020800b001c004800b08ca006406e86d50c1a103c20e8783001e11140538433086210d411184d300aa05fc2b2856d03ee169c2f5810b000a079c77d817722510156003800b0012003c01085330a5604140e68005108e212c8c6855b108900861b3800b0012003c2d391950216452c00281051086122c4204019800e18e48ab80070aca00642188eab189240c4010401988ca002c02a90310822186400c405580aa038405a921f000d0156232800b083e25c405780211fc610c400cc4d3003203d2022cf431e8208e46b0404181061cb200fc1bd09020312005c0070c720d2413a80070c720d2410680070982001c0058057009a007c028863923760024007856d072a019408480bf0e6d002e0038057009a007c02884650c7246ec1a2834904a2003c00580610ada0e540328045125e015443f804100b207ac74b816b1aa10156007839500a2119414c805f1caa3c7a022c007009a003c00f856d072a18e41a4805700a211948dd8565068a094406e812d00b231242c88063008a0152032c46500ca3cf4033c4a702590196232800f0532017c7cc4063800e18342c88055037a032c0d0401f81ba001c2b6863923761594030800f00fe182c0048ea5068a0d24128806500c6007c0de81c280cb0024007815d0002418a00fc0070c720d141a482510152018c0de80e9003e028a031c0070c7206341b040618982001a02cc49f02de04b202bd097009a003c03f82f480ab001c31c80d280a715b400340518972001a026c577000d00ce0038577001e002425c8461006606fc02680510b0e259c2c5898701061d140794051800e002425c8577006615cc0a6404d800e15dc00484b908c200cc0df800f0ada15cc4c389670106001c31c877101a500ee69182271c8500ce06e8033178e001a019c00700760bfc31c83450622013413f827104ea098c2b285730ada128c24e8009097211842da80090e16263c4ce80a90c0a3bdc01980a2809b001c17f90308077001c01d81bb0aee12e430586390ae60bfc8dd8dc906920d1410681f704a201040b78eab0be20cb2023cf450d7a3e02020c00723c6186c84f403f89d203a201dc00703760bfc00384c10012003c083857709723cf444a820d206200ec16380b30ae6038201dc007023e1cf201cc0070c16139c27484ad1892028a01bc07d08c100ce00f859080433ddc2324019803206d200ec00905a2041c713400d800e00341ca40198bf208e401f40178aca001a00ac573000d00362b48464800f003c0048007003216ac0ee81d1000f005400e800d11a2005c00c8a21006e09d4072804d1496001c83d81a70426090c33f8075143200cc73b401d803a001e0068a21000e1c6c433401d801a005c3908019054609bc114856f0039005e09a8014801b0a2c00b82a7000e0054006916a802f001c15181450072006400b8021120100e600b8019000e34ec42480218a7e06ac25f804d003b06fc0204017807212fc02680190b5606fc04681cb0b5d001e00c80150042005c00e87210e5e292c00380c90df200cc0428f5109f203a427380a3021a15bc1104007804200745108a4b002a005c3908019009a001c50c803309f2139c01d84e907c2090201dc3750d45001e010801d1442005413a8713034e00ec81c8006807709d42c7808b05fa40f41a0401d80421b4c6d6801d0042005400b827500760bf4034903106d500ee00c85ab000e40fc22181cb1ea62ba200ec021003216ac00a80170072013413a8229065e133400e8057083216d417e81a90e8a1a0c0d883408073005400c80e5006d008600a80210c7e01fc7ec80e30a0e098c0b684450b660062010c021008200dc01d8039003216ac010829f00d901062ae80190b5611443eb918d0a0500ee01c80190e42292c0df84ff09f23d4427380e901460f8401b81690b9d00e62b7802080671c842258a188043007402681ab11a2240481f813c8033) (ReplayFast.packedGroup 5 0x167402e86530caa19ac29c803f0082002c0128f11083a04ac6e88e2700f6052428d400b81ba013401c8239044e000400a846500ba195429c86530cd600fc02084a3001605ac7cd400b81ba013401c8239044e0004030801508ca017432a85390ca619ac01f804109460ff40048729001e017c03d81490dae002a02fc04d08ca10740b58df480830ff4030804d001239ac7478047083a381c32f8db2807f016c030804d001e006415d80090176059c08980251c4e02e488140398072128c6c840399f4605ac78440379bda08e46f740279bee1b040d7401980a6006403080170236031c06e9001032100660298061006e00540268027002e014401c806700de00640384039806e0134013800f08fe1f2404687c6806f0144026800f006e00e40458442807300fc013804d002e062401c84fa806f00fc0268027002e181c18c8037007218c201bc00900a2003c01b403f809a0144007801700fa00fc03f804100e500fe007807d00a2009c00a804d002e01a401c80830126018c03a90750a16017c6d1803f00f1024e02682028107080c00e4069801201a41d68065837e16ba01bc461006e378202cc465027d009e049805900a201340108015004e2df40df8c1a804f014402680150066019402c80210126062408e8027001e025401f8097118e274c04185c2812f39948368902807f003c01f4095801e002408387bf1c4d00ce01084650066000201fc051001200fa049c04d0126018441a409380c2003c0468816804f013403280091316142c004800f004e25aa032c04d002e0194047c00f00c2203c046882e80db110c59288fd037e00040a9846480cb005c0048b731326003c0478b2880b3005c004800f009a018403e805900da0194033808f81063c9202cc00f00fa010402c401d8012003c030801c811702344ee403f81160ce4882808e807300fc01c400580120012048c46d23320712002c0050435022600281fc810f00141424085800a1912040c00521bd001e306800680ff0014539407d800a08b203cc00514b501de002832880eb001453e4073800a29c2038c0050fcd01be00287e080db001449f4069800a250a033c0050fc901960028a7880c70014542405f800a236a02cc0051501015e30b80068087001439c40358c36001a000c0070aee001c2608000800701c404182368003001c25c8007000a3c3400780011c8e002401a80030926010c7cc80830ada1d9a021c367000e00142b685650dee1cb415b4003800239a40018f0d001e000472380351b0a015c6f98007005a15b402e83950086195202bc003000e185c2b6800f19d60e5421080fa80073c340008e6902ae)) (q (ReplayFast.packedGroup 4 0x58c008401380320aec71d89b50b0a38ca008c015003a0184026800f001200c428d8064800f001c24f84a7003210c421f808905aa07ec006c003009a361c0ed8d891afa18ac0104007893e129c0018007001734d40ba8d86800f01341db80110012018402a89b71892127c2538015001e1a5c03580ad084a0d940408001053200cc0a681e51fd61f8c06c831500f9000e00a8007009a002c35c800f001201846a78431088a129c1d0805b1d561194350846d1e7a0ff42ce80af0e521d94029853f034e004c00180268017001c026800103d6002c00a804d1892127c007824101be1dc411b8f9c8017013400081eb000e3124253800f00c2003400a829900a6247404780490016007439681bf104d002e00480990851001e06e805b00c201340048007005a002c000812d008e00ea005c019002a00ac017802d00520374030804d001e0024232800b083a106c6bc8ddf1c5e117429790088017037402d8061009a003c0048023008a00dc02b805308ba04cc12e4007809a00e411c82270002002c0038125001e00140c4849100f9003606e805b00c2013400480471e79001e06e805b00c201340078019000e0024012800d081e011c7858f3d09463c3c12084d1003e3ae2005c04d0072089c000823901ba016c030800f0012005423286a107fa) (q (ReplayFast.packedGroup 3 0x464649887500ed00160018011000e037400a8061009a00240028047025a0094006c6a100ee0f9a000c01d0062146c0df8d8906ba0002002c0030022348c02b8d6101ba001c00a8061009a003c004805300b2054c002800d03ee06746ba8d71045622cc03680d90f4d00360088015009a00641088043010e024404282d509460032002c011000e005400180050422021c3724005800600446b08007002a0184007800903ee35d40ce8d71045600143d488ff01b222da002c009001e0184002918d0f5a240c58488ba800b0184026800f007a06fc00287a2802301840078009003207ec23891410bd6013434b820d0026) (ReplayFast.packedGroup 2 0x6a014400b8005040e00540018061009a003c00480071a460004001800d094e127c005400d800a0134007800d025a004429985a6801b000c6a88015009a0032008c009025a10e4299804f232a273c0ec400780c20064002800f0012353c650804b0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29280 : (runProg 6 (evenMask 217) (s29280,get4 s29280 0) p29280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  intro h15 h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s29280 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4852,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5519 u60 60) u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1928,Z6142,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7013,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z288,Z5018,Z288,Z288⟩,⟨(R u84 Z1226 84),(R Z5642 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6356,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3506,Z7220,Z3506,Z3506⟩⟩,⟨⟨Z486,(R Z5275 u60 60),Z486,Z486⟩,⟨(R u84 Z1440 84),(R Z5751 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2485 108),Z6618,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨(R Z4240 u117 117),(R Z7437 u80 80),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u15 Z768 15),(R Z5401 u60 60),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1744,(R Z5863 u117 117),Z1744,Z1744⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6841 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4736,(R Z7692 u28 28),Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),(R (R Z5549 u60 60) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1969,Z6202,Z1969,Z1969⟩,⟨(R u126 Z3197 126),(R Z7069 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z326 71),Z5048,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1282 u93 93),Z5664,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6412 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3651,Z7260,Z3651,Z3651⟩⟩,⟨⟨Z548,(R Z5306 u127 127),Z548,Z548⟩,⟨(R u15 Z1569 15),(R Z5778 u127 127),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6733 u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4368 u127 127),(R Z7465 u80 80),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5419 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6886 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4776,(R Z7749 u28 28),Z4776,Z4776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4927,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R (R Z5581 u93 93) u117 117),Z1121,Z1121⟩,⟨(R u71 Z2023 71),(R Z6256 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3315 u127 127),(R Z7129 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z5210,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,Z5693,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6460,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3976,(R Z7301 u80 80),Z3976,Z3976⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5348 u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5825,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2631,Z6763,Z2631,Z2631⟩,⟨Z4484,(R Z7523 u28 28),Z4484,Z4484⟩⟩,⟨⟨Z897,(R Z5450 u117 117),Z897,Z897⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,⟨(R u116 Z2916 116),(R Z6922 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4799 u93 93),Z7795,(R Z4799 u93 93),(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4965 u127 127),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z1177,Z5612,Z1177,Z1177⟩,⟨Z2071,(R (R Z6312 u28 28) u80 80),Z2071,Z2071⟩,⟨Z3373,(R Z7178 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z465,Z5247,Z465,Z465⟩,⟨Z1421,Z5710,Z1421,Z1421⟩,⟨(R Z2345 u110 110),(R Z6534 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z4064,(R Z7402 u80 80),Z4064,Z4064⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5376,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5842 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2698 116),(R Z6796 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z4578,Z7604,Z4578,Z4578⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5495 u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1871,Z6070,Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z6950,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1013 84),(R Z5526 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6172,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),Z7046,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z292,Z5030,Z292,Z292⟩,⟨(R u57 Z1239 57),(R Z5646 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z6368,Z2145,Z2145⟩,⟨Z3524,Z7241,Z3524,Z3524⟩⟩,⟨⟨Z490,(R Z5288 u117 117),Z490,Z490⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5764 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2507,Z6636,Z2507,Z2507⟩,⟨Z4266,(R (R Z7446 u28 28) u80 80),Z4266,Z4266⟩⟩,⟨⟨Z777,(R Z5406 u60 60),Z777,Z777⟩,⟨Z1752,(R (R Z5869 u60 60) u117 117),Z1752,Z1752⟩,⟨(R u126 Z2813 126),(R Z6847 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4741,Z7707,Z4741,Z4741⟩⟩⟩,⟨⟨⟨Z35,Z4884,Z35,Z35⟩,⟨Z1076,(R Z5563 u93 93),Z1076,Z1076⟩,⟨(R Z1974 u110 110),Z6212,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7073 u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5054 u60 60),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5669,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6420,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3668,Z7271,Z3668,Z3668⟩⟩,⟨⟨Z575,(R Z5310 u60 60),Z575,Z575⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5782 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2587 116),Z6741,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨(R Z4396 u93 93),(R Z7471 u80 80),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩,⟨⟨Z873,(R (R Z5427 u93 93) u117 117),Z873,Z873⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z5986,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6894,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4781,(R Z7756 u28 28),Z4781,Z4781⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4935 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u94 94),(R (R Z5585 u93 93) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2042,Z6272,Z2042,Z2042⟩,⟨Z3320,(R Z7134 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),(R Z5222 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z5697 u127 127),Z1373,Z1373⟩,⟨(R u108 Z2282 108),Z6474,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3996 u93 93),Z7326,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨Z652,Z5357,Z652,Z652⟩,⟨(R (R Z1658 u80 80) u94 94),Z5829,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 Z2642 116),Z6776,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4494,Z7531,Z4494,Z4494⟩⟩,⟨⟨(R u84 Z903 84),(R Z5462 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1850 116),(R Z6042 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2923 116),Z6927,(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4807⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4978 u93 93) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5625,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2079,(R Z6324 u80 80),Z2079,Z2079⟩,⟨Z3417,(R Z7189 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z472,Z5253,Z472,Z472⟩,⟨(R u84 Z1425 84),(R Z5715 u60 60),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2404,(R Z6550 u28 28),Z2404,Z2404⟩,⟨Z4096,(R Z7406 u80 80),Z4096,Z4096⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5380 u60 60),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1714,(R Z5850 u60 60),Z1714,Z1714⟩,⟨(R u116 Z2703 116),Z6810,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R Z4636 u117 117),(R Z7633 u28 28),(R Z4636 u117 117),(R Z4636 u117 117)⟩⟩,⟨⟨(R u84 Z952 84),(R Z5501 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6078,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2955 121),Z6983,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4836 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4864 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R (R Z5530 u60 60) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1953,Z6180,Z1953,Z1953⟩,⟨(R u121 Z3059 121),Z7055,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z296,(R Z5034 u60 60),Z296,Z296⟩,⟨(R u57 Z1248 57),(R (R Z5652 u60 60) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6376,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3550,(R Z7250 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z499 15),Z5292,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6662,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4320,(R (R Z7452 u28 28) u80 80),Z4320,Z4320⟩⟩,⟨⟨(R u1 Z817 1),(R Z5410 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5954,Z1757,Z1757⟩,⟨(R Z2821 u117 117),Z6853,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4746,(R Z7736 u28 28),Z4746,Z4746⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4890 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z5570 u60 60) u93 93),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6224,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7077 u80 80),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z366 71),Z5201,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1328,Z5684,Z1328,Z1328⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6430,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3696,Z7284,Z3696,Z3696⟩⟩,⟨⟨(R u108 Z587 108),(R Z5325 u60 60),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1614,(R Z5786 u60 60),Z1614,Z1614⟩,⟨(R u116 Z2598 116),(R Z6749 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨(R (R Z4420 u93 93) u127 127),(R Z7480 u80 80),(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨(R Z886 u20 20),Z5433,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1803,Z5998,Z1803,Z1803⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6904,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨Z4789,Z7769,Z4789,Z4789⟩⟩⟩,⟨⟨⟨Z87,Z4947,Z87,Z87⟩,⟨(R u71 Z1163 71),(R Z5594 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6294 u80 80),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z3327,Z7145,Z3327,Z3327⟩⟩,⟨⟨Z446,(R (R Z5233 u60 60) u93 93),Z446,Z446⟩,⟨Z1384,(R Z5701 u127 127),Z1384,Z1384⟩,⟨Z2310,Z6490,Z2310,Z2310⟩,⟨Z4022,(R Z7354 u28 28),Z4022,Z4022⟩⟩,⟨⟨Z663,(R Z5361 u60 60),Z663,Z663⟩,⟨(R u1 Z1672 1),(R (R Z5833 u60 60) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2646 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z4510 u127 127),Z7547,(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩,⟨⟨Z907,(R Z5471 u60 60),Z907,Z907⟩,⟨Z1857,Z6050,Z1857,Z1857⟩,⟨(R u57 Z2940 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4814 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4988,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1213 84),Z5632,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,(R Z6332 u80 80),Z2083,Z2083⟩,⟨Z3489,(R Z7195 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z478,(R Z5257 u127 127),Z478,Z478⟩,⟨(R u84 Z1429 84),(R Z5736 u60 60),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2438 107),Z6570,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z4116 u60 60),(R Z7415 u80 80),(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5393 u117 117),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1724,(R Z5855 u60 60),Z1724,Z1724⟩,⟨(R u116 Z2709 116),(R Z6819 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z4682,(R Z7647 u28 28),Z4682,Z4682⟩⟩,⟨⟨(R u84 Z999 84),(R Z5506 u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1908,Z6102,Z1908,Z1908⟩,⟨(R u121 Z2959 121),(R Z6995 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5540 u60 60) u93 93),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1960,Z6190,Z1960,Z1960⟩,⟨(R u108 Z3116 108),Z7060,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5040 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),(R Z5659 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6390,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3642,(R Z7256 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u107 Z535 107),(R Z5301 u60 60),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1560,(R Z5773 u127 127),Z1560,Z1560⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4344,(R Z7456 u80 80),Z4344,Z4344⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5414 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5964,Z1761,Z1761⟩,⟨Z2830,Z6862,Z2830,Z2830⟩,⟨(R Z4750 u127 127),(R Z7743 u28 28),(R Z4750 u127 127),(R Z4750 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4899 u60 60) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R (R Z5577 u93 93) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6240,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3303 126),Z7112,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z387,(R Z5206 u60 60),Z387,Z387⟩,⟨(R Z1340 u94 94),(R Z5689 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6446,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3823,(R (R Z7297 u28 28) u80 80),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z602 15),Z5340,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1637,Z5820,Z1637,Z1637⟩,⟨Z2625,Z6757,Z2625,Z2625⟩,⟨Z4472,Z7505,Z4472,Z4472⟩⟩,⟨⟨(R u84 Z891 84),(R Z5441 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨(R u116 Z2909 116),Z6912,(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨(R Z4795 u117 117),Z7777,(R Z4795 u117 117),(R Z4795 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4951 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z5598,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2059,(R Z6304 u80 80),Z2059,Z2059⟩,⟨Z3355,Z7155,Z3355,Z3355⟩⟩,⟨⟨Z456,(R Z5243 u117 117),Z456,Z456⟩,⟨Z1390,(R Z5705 u60 60),Z1390,Z1390⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6502,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R Z4042 u60 60),Z7362,(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩,⟨⟨Z683,Z5370,Z683,Z683⟩,⟨(R u65 Z1695 65),(R (R Z5837 u60 60) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2693 116),(R Z6787 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4546 u60 60),(R Z7590 u28 28),(R Z4546 u60 60),(R Z4546 u60 60)⟩⟩,⟨⟨Z915,Z5485,Z915,Z915⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6058,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2947 57),(R Z6940 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4824 u60 60) u93 93)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5010 u60 60),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u84 Z1221 84),Z5638,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2117 121),(R Z6348 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,(R Z7205 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z482,Z5270,Z482,Z482⟩,⟨(R u84 Z1434 84),(R Z5743 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z6598,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z4224,(R Z7427 u80 80),Z4224,Z4224⟩⟩,⟨⟨(R u15 Z759 15),Z5397,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1734,(R (R Z5859 u117 117) u127 127),Z1734,Z1734⟩,⟨(R u116 Z2713 116),Z6832,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨(R (R Z4716 u60 60) u117 117),Z7655,(R (R Z4716 u60 60) u117 117),(R (R Z4716 u60 60) u117 117)⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5513 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1922 u117 117),Z6126,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2963 121),Z7001,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4853,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1010 84),(R Z5521 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1931,Z6150,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7037,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z289,(R Z5019 u60 60),Z289,Z289⟩,⟨Z1228,(R Z5643 u117 117),Z1228,Z1228⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3517,Z7222,Z3517,Z3517⟩⟩,⟨⟨Z487,(R Z5276 u127 127),Z487,Z487⟩,⟨Z1443,(R (R Z5752 u60 60) u127 127),Z1443,Z1443⟩,⟨(R u108 Z2486 108),Z6620,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨(R Z4246 u60 60),(R Z7438 u80 80),(R Z4246 u60 60),(R Z4246 u60 60)⟩⟩,⟨⟨Z770,(R Z5402 u127 127),Z770,Z770⟩,⟨Z1746,(R (R Z5864 u60 60) u117 117),Z1746,Z1746⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6842 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4737 u93 93),(R Z7696 u28 28),(R Z4737 u93 93),(R Z4737 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4881 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5550 u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1971 u110 110),Z6204,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3200 126),(R Z7070 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5049 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,Z5666,Z1288,Z1288⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6414,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3661,Z7265,Z3661,Z3661⟩⟩,⟨⟨Z551,(R Z5307 u117 117),Z551,Z551⟩,⟨Z1584,(R Z5779 u117 117),Z1584,Z1584⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6738 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4374 u93 93),(R Z7467 u80 80),(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5421 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,Z5976,Z1768,Z1768⟩,⟨(R Z2874 u117 117),Z6889,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4777,(R Z7751 u28 28),Z4777,Z4777⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4931,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5582 u60 60) u93 93) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2024,Z6260,Z2024,Z2024⟩,⟨Z3317,(R Z7130 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R Z5218 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z5694 u117 117),Z1369,Z1369⟩,⟨(R u108 Z2279 108),Z6464,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3982,(R Z7302 u80 80),Z3982,Z3982⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5349,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R Z1654 u94 94),(R Z5826 u60 60),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2632,(R Z6764 u80 80),Z2632,Z2632⟩,⟨Z4486,(R Z7524 u28 28),Z4486,Z4486⟩⟩,⟨⟨Z899,(R Z5452 u60 60),Z899,Z899⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z6026,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨(R u116 Z2917 116),Z6923,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4800,Z7798,Z4800,Z4800⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4966 u93 93),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1182,Z5614,Z1182,Z1182⟩,⟨Z2072,(R Z6316 u80 80),Z2072,Z2072⟩,⟨Z3375,Z7179,Z3375,Z3375⟩⟩,⟨⟨Z467,Z5248,Z467,Z467⟩,⟨(R u84 Z1422 84),Z5712,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2346 u110 110),(R Z6536 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z4076,(R Z7403 u80 80),Z4076,Z4076⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5377,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5845 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6798,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨(R Z4582 u60 60),Z7605,(R Z4582 u60 60),(R Z4582 u60 60)⟩⟩,⟨⟨(R u84 Z945 84),Z5496,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1879,Z6072,Z1879,Z1879⟩,⟨(R u121 Z2952 121),Z6964,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5527 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6174 u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7048,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z293,Z5031,Z293,Z293⟩,⟨(R u57 Z1242 57),(R (R Z5648 u60 60) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6370,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3545,Z7243,Z3545,Z3545⟩⟩,⟨⟨Z491,Z5289,Z491,Z491⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5765,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),Z6642,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4304,(R (R Z7447 u28 28) u80 80),Z4304,Z4304⟩⟩,⟨⟨(R Z784 u8 8),(R Z5407 u127 127),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨Z1753,(R (R Z5870 u117 117) u127 127),Z1753,Z1753⟩,⟨(R u126 Z2815 126),Z6848,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4743,Z7713,Z4743,Z4743⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R (R Z5564 u60 60) u93 93),Z1077,Z1077⟩,⟨(R Z1975 u110 110),Z6214,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3231,(R Z7074 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5056 u60 60) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5670 u60 60),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2233 107),Z6422,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3689,Z7273,Z3689,Z3689⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z5312 u60 60) u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5783 u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2589 116),Z6743,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7474 u80 80),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨Z882,(R Z5428 u93 93),Z882,Z882⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R Z5990 u28 28),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨Z2878,Z6898,Z2878,Z2878⟩,⟨(R Z4782 u60 60),(R Z7760 u28 28),(R Z4782 u60 60),(R Z4782 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4936 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5586 u60 60) u93 93) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,Z6276,Z2044,Z2044⟩,⟨Z3322,(R Z7136 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R Z5223 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5698 u117 117),Z1375,Z1375⟩,⟨(R u108 Z2286 108),Z6476,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z4002,Z7337,Z4002,Z4002⟩⟩,⟨⟨Z653,Z5358,Z653,Z653⟩,⟨Z1659,(R Z5830 u60 60),Z1659,Z1659⟩,⟨(R u116 Z2643 116),(R Z6779 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨(R Z4498 u117 117),Z7534,(R Z4498 u117 117),(R Z4498 u117 117)⟩⟩,⟨⟨(R u84 Z904 84),Z5465,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1851,(R Z6044 u80 80),Z1851,Z1851⟩,⟨Z2924,(R Z6932 u80 80),Z2924,Z2924⟩,(R Z4811 u60 60)⟩⟩,⟨⟨⟨Z189,Z4983,Z189,Z189⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5627,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2080,(R Z6326 u80 80),Z2080,Z2080⟩,⟨Z3422,(R (R Z7192 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z473,(R Z5254 u117 117),Z473,Z473⟩,⟨Z1426,Z5725,Z1426,Z1426⟩,⟨(R u107 Z2428 107),(R Z6552 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R Z4108 u117 117),(R Z7412 u80 80),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z5381 u127 127),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1718,(R (R Z5852 u60 60) u127 127),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6811,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨(R Z4644 u60 60),Z7640,(R Z4644 u60 60),(R Z4644 u60 60)⟩⟩,⟨⟨Z969,(R Z5502 u127 127),Z969,Z969⟩,⟨Z1898,Z6082,Z1898,Z1898⟩,⟨(R u121 Z2956 121),(R Z6992 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4837 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4865,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5531 u93 93) u127 127),Z1023,Z1023⟩,⟨Z1954,Z6182,Z1954,Z1954⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7056,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z297,Z5036,Z297,Z297⟩,⟨(R u57 Z1253 57),Z5656,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2166 108),Z6380,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3551,(R Z7251 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z5293,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1554,Z5769,Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z6664,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4322,(R Z7453 u80 80),Z4322,Z4322⟩⟩,⟨⟨(R u1 Z819 1),(R Z5411 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1758,Z5956,Z1758,Z1758⟩,⟨Z2825,Z6855,Z2825,Z2825⟩,⟨(R Z4747 u117 117),(R Z7740 u28 28),(R Z4747 u117 117),(R Z4747 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4892 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5574 u93 93),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2012 71),Z6230,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7085 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z367 71),Z5203,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1336 u94 94),(R Z5685 u60 60),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6432,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3756,(R Z7293 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u108 Z588 108),(R Z5328 u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5787 u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2602 116),Z6751,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z4422,(R Z7482 u80 80),Z4422,Z4422⟩⟩,⟨⟨(R Z887 u20 20),Z5437,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1805 107),Z6000,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z6907 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨Z4791,Z7770,Z4791,Z4791⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4948 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z5595,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6296 u80 80),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3351,Z7147,Z3351,Z3351⟩⟩,⟨⟨Z452,(R (R Z5234 u93 93) u127 127),Z452,Z452⟩,⟨Z1386,(R Z5702 u117 117),Z1386,Z1386⟩,⟨Z2313,(R Z6494 u28 28),Z2313,Z2313⟩,⟨Z4024,(R Z7355 u28 28),Z4024,Z4024⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5362 u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1689 65),(R (R Z5834 u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2647 116),(R Z6784 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4516,Z7572,Z4516,Z4516⟩⟩,⟨⟨Z908,(R Z5472 u127 127),Z908,Z908⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6052,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2941 57),(R Z6937 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4816 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4989 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1217,Z5633,Z1217,Z1217⟩,⟨(R u57 Z2089 57),(R Z6338 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3491,(R Z7196 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z479,Z5258,Z479,Z479⟩,⟨(R u84 Z1431 84),Z5738,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6572,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨(R Z4120 u127 127),(R Z7416 u80 80),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5394,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1726,(R Z5856 u127 127),Z1726,Z1726⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6821,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R Z4686 u60 60),(R Z7651 u28 28),(R Z4686 u60 60),(R Z4686 u60 60)⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5508 u60 60) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1919,(R Z6110 u80 80),Z1919,Z1919⟩,⟨(R u121 Z2960 121),(R Z6996 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1047 u5 5) u23 23),(R Z5544 u93 93),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1962,Z6192,Z1962,Z1962⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7061,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z5042,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z5660,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6392,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3644,Z7257,Z3644,Z3644⟩⟩,⟨⟨(R Z540 u79 79),(R Z5303 u117 117),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u15 Z1563 15),Z5774,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u121 Z2548 121),Z6715,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4350,(R Z7460 u80 80),Z4350,Z4350⟩⟩,⟨⟨(R u65 Z847 65),(R Z5415 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z5966,Z1762,Z1762⟩,⟨Z2836,Z6866,Z2836,Z2836⟩,⟨Z4769,(R Z7745 u28 28),Z4769,Z4769⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4901 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R Z5578 u93 93),Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z6244,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3304 126),(R Z7118 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5207 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5690,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6450,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3854,(R Z7298 u80 80),Z3854,Z3854⟩⟩,⟨⟨Z609,Z5344,Z609,Z609⟩,⟨Z1639,(R Z5821 u60 60),Z1639,Z1639⟩,⟨Z2626,Z6758,Z2626,Z2626⟩,⟨Z4474,(R Z7512 u28 28),Z4474,Z4474⟩⟩,⟨⟨(R u84 Z892 84),Z5444,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,Z6008,Z1819,Z1819⟩,⟨(R u116 Z2910 116),Z6916,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4796,Z7781,Z4796,Z4796⟩⟩⟩,⟨⟨⟨Z141,(R Z4952 u93 93),Z141,Z141⟩,⟨(R u71 Z1172 71),Z5605,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2068,(R Z6306 u80 80),Z2068,Z2068⟩,⟨Z3357,Z7164,Z3357,Z3357⟩⟩,⟨⟨Z459,Z5244,Z459,Z459⟩,⟨Z1391,(R Z5706 u127 127),Z1391,Z1391⟩,⟨Z2336,Z6506,Z2336,Z2336⟩,⟨(R Z4044 u60 60),Z7364,(R Z4044 u60 60),(R Z4044 u60 60)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5371 u60 60),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1698 65),Z5838,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2694 116),(R Z6788 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4548 u60 60),(R Z7591 u28 28),(R Z4548 u60 60),(R Z4548 u60 60)⟩⟩,⟨⟨Z932,(R Z5486 u60 60),Z932,Z932⟩,⟨(R u108 Z1862 108),(R Z6062 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6941 u80 80),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R Z4825 u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5013,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1223,(R Z5639 u117 117),Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z6350,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,Z7208,Z3500,Z3500⟩⟩,⟨⟨Z483,Z5271,Z483,Z483⟩,⟨(R u84 Z1435 84),(R Z5745 u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z6602,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z4226,(R Z7428 u80 80),Z4226,Z4226⟩⟩,⟨⟨(R u15 Z762 15),Z5398,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1739,(R Z5860 u60 60),Z1739,Z1739⟩,⟨Z2735,Z6834,Z2735,Z2735⟩,⟨(R Z4722 u60 60),Z7659,(R Z4722 u60 60),(R Z4722 u60 60)⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5515 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1923 u117 117),Z6134,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2964 121),Z7003,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4847 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4856,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5524 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1937,Z6158,Z1937,Z1937⟩,⟨(R u57 Z3029 57),(R Z7038 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z290,(R Z5020 u127 127),Z290,Z290⟩,⟨Z1232,Z5644,Z1232,Z1232⟩,⟨(R u121 Z2128 121),(R Z6362 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3519,Z7232,Z3519,Z3519⟩⟩,⟨⟨Z488,Z5285,Z488,Z488⟩,⟨Z1461,Z5762,Z1461,Z1461⟩,⟨(R u108 Z2497 108),Z6632,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R Z4248 u60 60),(R (R Z7444 u28 28) u80 80),(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩,⟨⟨Z771,(R Z5404 u117 117),Z771,Z771⟩,⟨Z1750,(R Z5866 u60 60),Z1750,Z1750⟩,⟨(R u126 Z2809 126),(R Z6843 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4738,Z7697,Z4738,Z4738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4882 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5560 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1972 u110 110),Z6206,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3201 126),(R Z7071 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5050 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5667,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6416,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3663,Z7267,Z3663,Z3663⟩⟩,⟨⟨Z557,(R (R Z5308 u60 60) u117 117),Z557,Z557⟩,⟨(R (R Z1600 u79 79) u93 93),Z5780,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6739,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4376 u93 93),(R Z7468 u80 80),(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5425 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z5978,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6891 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4778,(R Z7753 u28 28),Z4778,Z4778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4932,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,Z6264,Z2030,Z2030⟩,⟨Z3318,(R Z7131 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),(R Z5220 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z5695,Z1370,Z1370⟩,⟨(R u108 Z2280 108),Z6468,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3984,(R Z7304 u80 80),Z3984,Z3984⟩⟩,⟨⟨(R Z650 u93 93),(R Z5350 u60 60),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5827 u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6769 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨Z4488,(R Z7526 u28 28),Z4488,Z4488⟩⟩,⟨⟨(R u84 Z901 84),(R Z5453 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z6034,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨Z2920,Z6924,Z2920,Z2920⟩,⟨Z4801,Z7811,Z4801,Z4801⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4971 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1197,(R Z5615 u60 60),Z1197,Z1197⟩,⟨Z2077,(R Z6318 u80 80),Z2077,Z2077⟩,⟨Z3413,Z7181,Z3413,Z3413⟩⟩,⟨⟨Z469,Z5251,Z469,Z469⟩,⟨Z1423,(R Z5713 u117 117),Z1423,Z1423⟩,⟨Z2347,(R Z6538 u28 28),Z2347,Z2347⟩,⟨Z4080,(R Z7404 u80 80),Z4080,Z4080⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5378 u117 117),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1706,(R Z5846 u127 127),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6801,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z4584 u60 60),Z7607,(R Z4584 u60 60),(R Z4584 u60 60)⟩⟩,⟨⟨(R u84 Z948 84),(R Z5497 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6074,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2953 121),(R Z6972 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5528 u93 93) u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6176 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),Z7050,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z294,(R Z5032 u117 117),Z294,Z294⟩,⟨(R u57 Z1244 57),(R (R Z5649 u117 117) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6372,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3546,(R Z7248 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z492,(R Z5290 u60 60),Z492,Z492⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5766 u60 60),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),Z6654,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4306 u60 60),(R (R Z7448 u28 28) u80 80),(R Z4306 u60 60),(R Z4306 u60 60)⟩⟩,⟨⟨Z811,(R Z5408 u117 117),Z811,Z811⟩,⟨Z1755,(R (R (R Z5871 u60 60) u117 117) u127 127),Z1755,Z1755⟩,⟨(R u126 Z2816 126),Z6849,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4744,(R Z7733 u28 28),Z4744,Z4744⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4887 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5566 u93 93),Z1079,Z1079⟩,⟨(R Z1976 u110 110),Z6216,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7075 u80 80),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z363 71),Z5196,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1317,(R Z5671 u127 127),Z1317,Z1317⟩,⟨(R u107 Z2241 107),Z6424,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3691,Z7275,Z3691,Z3691⟩⟩,⟨⟨(R u108 Z581 108),Z5319,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5784 u60 60) u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2590 116),Z6745,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨(R Z4412 u93 93),(R Z7476 u80 80),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩,⟨⟨Z884,(R (R Z5429 u60 60) u93 93),Z884,Z884⟩,⟨(R u107 Z1793 107),Z5994,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2888,Z6901,Z2888,Z2888⟩,⟨(R Z4783 u127 127),(R Z7762 u28 28),(R Z4783 u127 127),(R Z4783 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4944,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),Z5588,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,Z6284,Z2047,Z2047⟩,⟨Z3325,Z7137,Z3325,Z3325⟩⟩,⟨⟨Z440,(R Z5230 u93 93),Z440,Z440⟩,⟨Z1379,Z5699,Z1379,Z1379⟩,⟨(R u108 Z2294 108),Z6482,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z4010,Z7347,Z4010,Z4010⟩⟩,⟨⟨Z654,(R Z5359 u117 117),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5831 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),(R Z6780 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4502,Z7538,Z4502,Z4502⟩⟩,⟨⟨(R u84 Z905 84),Z5466,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6046,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2928,(R Z6933 u80 80),Z2928,Z2928⟩,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4985,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1209 84),Z5629,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2081,(R Z6328 u80 80),Z2081,Z2081⟩,⟨Z3472,(R Z7193 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z476,Z5255,Z476,Z476⟩,⟨Z1427,Z5726,Z1427,Z1427⟩,⟨Z2429,(R Z6558 u28 28),Z2429,Z2429⟩,⟨Z4112,(R (R Z7413 u28 28) u80 80),Z4112,Z4112⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5391,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1720,(R Z5853 u117 117),Z1720,Z1720⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6812,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4650,(R Z7643 u28 28),Z4650,Z4650⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z5504 u60 60) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z6090,Z1899,Z1899⟩,⟨(R u121 Z2957 121),(R Z6993 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4866 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5532 u93 93),Z1032,Z1032⟩,⟨Z1956,Z6184,Z1956,Z1956⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7058 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z298,Z5037,Z298,Z298⟩,⟨(R u57 Z1254 57),Z5657,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2177 108),Z6382,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3613,(R Z7252 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u107 Z523 107),(R Z5296 u60 60),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1557,Z5771,Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6680,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4332,(R Z7454 u80 80),Z4332,Z4332⟩⟩,⟨⟨(R u1 Z823 1),(R Z5412 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,Z5958,Z1759,Z1759⟩,⟨Z2826,Z6856,Z2826,Z2826⟩,⟨Z4748,(R Z7741 u28 28),Z4748,Z4748⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4893 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5575 u60 60) u93 93),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2013 71),Z6232,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3301 126),Z7089,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5204 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1337 u94 94),(R Z5686 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6438,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3820,(R Z7294 u80 80),Z3820,Z3820⟩⟩,⟨⟨(R Z593 u80 80),(R Z5332 u93 93),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5788 u60 60) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2611,(R Z6754 u28 28),Z2611,Z2611⟩,⟨(R Z4462 u60 60),Z7494,(R Z4462 u60 60),(R Z4462 u60 60)⟩⟩,⟨⟨(R Z888 u20 20),Z5438,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u107 Z1808 107),Z6002,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6908,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨Z4793,Z7771,Z4793,Z4793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5596 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R Z6298 u80 80),Z2057,Z2057⟩,⟨Z3352,Z7149,Z3352,Z3352⟩⟩,⟨⟨Z453,Z5235,Z453,Z453⟩,⟨Z1388,(R (R Z5703 u60 60) u117 117),Z1388,Z1388⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6498,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z4026,(R Z7356 u28 28),Z4026,Z4026⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5366,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),(R Z5835 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2649 116),(R Z6785 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4524,Z7581,Z4524,Z4524⟩⟩,⟨⟨Z909,Z5482,Z909,Z909⟩,⟨(R u108 Z1859 108),Z6054,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2945 57),(R Z6938 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4820 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4990 u127 127),Z247,Z247⟩,⟨(R u84 Z1219 84),Z5635,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6340 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3493,(R Z7197 u80 80),Z3493,Z3493⟩⟩,⟨⟨Z480,(R Z5266 u60 60),Z480,Z480⟩,⟨Z1432,(R Z5741 u60 60),Z1432,Z1432⟩,⟨Z2454,Z6574,Z2454,Z2454⟩,⟨(R Z4200 u93 93),(R Z7417 u80 80),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5395 u60 60),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1729,(R Z5857 u117 117),Z1729,Z1729⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6829 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨(R Z4688 u60 60),Z7652,(R Z4688 u60 60),(R Z4688 u60 60)⟩⟩,⟨⟨(R u84 Z1001 84),(R Z5509 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1920 u117 117),Z6114,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6998 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5545 u93 93),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1963,(R Z6194 u28 28),Z1963,Z1963⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7062,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5045 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5661 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6398,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3645,Z7258,Z3645,Z3645⟩⟩,⟨⟨Z546,Z5304,Z546,Z546⟩,⟨(R u15 Z1565 15),Z5776,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2556 u117 117),(R Z6716 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4362 u60 60),(R Z7461 u80 80),(R Z4362 u60 60),(R Z4362 u60 60)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5416 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z5968,Z1763,Z1763⟩,⟨(R (R Z2848 u23 23) u39 39),Z6882,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,⟨(R Z4770 u93 93),(R Z7747 u28 28),(R Z4770 u93 93),(R Z4770 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4902 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5579 u60 60) u93 93),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6248,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3305 126),Z7122,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5208 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5691 u60 60),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6456 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3866,(R Z7299 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u15 Z615 15),Z5345,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1641,Z5823,Z1641,Z1641⟩,⟨Z2629,Z6759,Z2629,Z2629⟩,⟨Z4476,Z7513,Z4476,Z4476⟩⟩,⟨⟨(R u84 Z894 84),Z5448,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z6010,Z1822,Z1822⟩,⟨(R u116 Z2911 116),Z6919,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R Z4797 u60 60),Z7786,(R Z4797 u60 60),(R Z4797 u60 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4953,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1174 71),(R Z5606 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,(R Z6308 u80 80),Z2069,Z2069⟩,⟨Z3359,(R Z7173 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z461,(R Z5245 u60 60),Z461,Z461⟩,⟨Z1392,(R (R Z5707 u60 60) u127 127),Z1392,Z1392⟩,⟨(R Z2342 u110 110),Z6514,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z4048 u127 127),(R Z7398 u80 80),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5374,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5839 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6790 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4562,(R Z7594 u28 28),Z4562,Z4562⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5488,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u116 Z1863 116),Z6066,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2949 121),(R Z6945 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4826⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5015,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1224,Z5640,Z1224,Z1224⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6352,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3501,Z7210,Z3501,Z3501⟩⟩,⟨⟨Z484,Z5272,Z484,Z484⟩,⟨(R u84 Z1437 84),(R (R Z5748 u60 60) u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6608,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z4228,(R Z7429 u80 80),Z4228,Z4228⟩⟩,⟨⟨(R u15 Z764 15),(R Z5399 u117 117),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1740,(R Z5861 u127 127),Z1740,Z1740⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6839 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4724 u60 60),(R Z7688 u28 28),(R Z4724 u60 60),(R Z4724 u60 60)⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5516 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7004,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4848 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4857 u60 60),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5525 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6166,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3031 57),(R Z7043 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z291,Z5029,Z291,Z291⟩,⟨Z1235,(R Z5645 u60 60),Z1235,Z1235⟩,⟨Z2136,Z6366,Z2136,Z2136⟩,⟨Z3521,Z7233,Z3521,Z3521⟩⟩,⟨⟨Z489,Z5287,Z489,Z489⟩,⟨Z1464,Z5763,Z1464,Z1464⟩,⟨(R (R Z2504 u80 80) u110 110),Z6634,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨(R Z4252 u127 127),(R (R Z7445 u28 28) u80 80),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨Z774,Z5405,Z774,Z774⟩,⟨Z1751,(R (R Z5868 u60 60) u127 127),Z1751,Z1751⟩,⟨(R u126 Z2812 126),(R Z6845 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4739,Z7705,Z4739,Z4739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5561 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1973,Z6208,Z1973,Z1973⟩,⟨(R u126 Z3204 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5052 u60 60) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5668 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6418,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3665,Z7269,Z3665,Z3665⟩⟩,⟨⟨Z574,(R (R Z5309 u117 117) u127 127),Z574,Z574⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5781 u60 60),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6740,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4392 u93 93),(R Z7469 u80 80),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩,⟨⟨Z864,(R Z5426 u93 93),Z864,Z864⟩,⟨(R (R Z1788 u3 3) u39 39),Z5984,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R Z2876 u127 127),Z6892,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4779,(R Z7754 u28 28),Z4779,Z4779⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4934,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u94 94),(R (R Z5584 u60 60) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,Z6268,Z2041,Z2041⟩,⟨Z3319,(R Z7132 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R Z5221 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z5696 u60 60),Z1372,Z1372⟩,⟨(R u108 Z2281 108),Z6472,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3992,Z7314,Z3992,Z3992⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5352,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5828 u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 Z2640 116),Z6773,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4490,(R Z7530 u28 28),Z4490,Z4490⟩⟩,⟨⟨(R u84 Z902 84),Z5454,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 Z1847 116),Z6040,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2921 116),Z6925,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z4803,Z7816,Z4803,Z4803⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4977 u60 60) u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5616 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2078,(R Z6322 u80 80),Z2078,Z2078⟩,⟨Z3415,Z7182,Z3415,Z3415⟩⟩,⟨⟨Z470,Z5252,Z470,Z470⟩,⟨Z1424,Z5714,Z1424,Z1424⟩,⟨Z2401,(R Z6542 u28 28),Z2401,Z2401⟩,⟨Z4092,(R Z7405 u80 80),Z4092,Z4092⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z5379,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1712,(R (R Z5848 u60 60) u117 117),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6808 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z4624,Z7613,Z4624,Z4624⟩⟩,⟨⟨(R u84 Z950 84),(R Z5498 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6076,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2954 121),(R Z6982 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5529 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7053 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z295,Z5033,Z295,Z295⟩,⟨(R u57 Z1245 57),(R Z5650 u60 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6374,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3547,(R Z7249 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z493,(R Z5291 u127 127),Z493,Z493⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5767 u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),Z6656,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R Z4308 u60 60),(R (R Z7450 u28 28) u80 80),(R Z4308 u60 60),(R Z4308 u60 60)⟩⟩,⟨⟨(R u1 Z814 1),Z5409,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R (R Z5872 u60 60) u127 127),Z1756,Z1756⟩,⟨(R u126 Z2818 126),Z6851,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4745,(R Z7734 u28 28),Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4889,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5567 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z6222,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7076 u80 80),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z364 71),Z5200,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,Z5681,Z1322,Z1322⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6428,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3694,Z7278,Z3694,Z3694⟩⟩,⟨⟨(R u108 Z582 108),(R Z5323 u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1606,(R (R Z5785 u117 117) u127 127),Z1606,Z1606⟩,⟨Z2596,Z6748,Z2596,Z2596⟩,⟨(R (R Z4416 u60 60) u93 93),(R Z7478 u80 80),(R (R Z4416 u60 60) u93 93),(R (R Z4416 u60 60) u93 93)⟩⟩,⟨⟨(R Z885 u20 20),Z5431,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u107 Z1802 107),Z5996,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z6902 u80 80),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨Z4787,(R Z7767 u28 28),Z4787,Z4787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4946,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),Z5592,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6292,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z3326,Z7140,Z3326,Z3326⟩⟩,⟨⟨Z444,(R (R Z5231 u93 93) u117 117),Z444,Z444⟩,⟨Z1381,(R Z5700 u60 60),Z1381,Z1381⟩,⟨Z2295,Z6484,Z2295,Z2295⟩,⟨Z4020,(R Z7353 u28 28),Z4020,Z4020⟩⟩,⟨⟨Z657,Z5360,Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5832 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),(R Z6782 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R Z4506 u60 60),Z7543,(R Z4506 u60 60),(R Z4506 u60 60)⟩⟩,⟨⟨(R u84 Z906 84),Z5468,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u116 Z1856 116),Z6048,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2939 57),(R Z6934 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4813 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4986,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,(R Z5630 u60 60),Z1212,Z1212⟩,⟨Z2082,(R Z6330 u80 80),Z2082,Z2082⟩,⟨Z3488,(R Z7194 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z477,(R Z5256 u60 60),Z477,Z477⟩,⟨(R u84 Z1428 84),(R Z5730 u60 60),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2432 107),(R Z6566 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R Z4114 u60 60),(R Z7414 u80 80),(R Z4114 u60 60),(R Z4114 u60 60)⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5392,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1723,Z5854,Z1723,Z1723⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6813,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨(R Z4666 u60 60),(R Z7646 u28 28),(R Z4666 u60 60),(R Z4666 u60 60)⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z5505 u117 117) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,Z6092,Z1902,Z1902⟩,⟨(R u121 Z2958 121),(R Z6994 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4867 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5539 u93 93),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1957,Z6188,Z1957,Z1957⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7059,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z5039,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),Z5658,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2187 u110 110),Z6384,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3635,(R Z7254 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u107 Z529 107),Z5300,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u15 Z1559 15),(R Z5772 u60 60),(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R u121 Z2542 121),Z6706,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4340,(R Z7455 u80 80),Z4340,Z4340⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5413 u60 60) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z5962,Z1760,Z1760⟩,⟨Z2827,Z6857,Z2827,Z2827⟩,⟨(R Z4749 u60 60),(R Z7742 u28 28),(R Z4749 u60 60),(R Z4749 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4896 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5576 u93 93) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),(R Z6236 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3302 126),Z7100,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z386 u80 80),Z5205,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1339 u94 94),Z5687,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6440,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3821,(R Z7295 u80 80),Z3821,Z3821⟩⟩,⟨⟨Z599,(R (R Z5338 u60 60) u93 93),Z599,Z599⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5817,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z6756,Z2613,Z2613⟩,⟨(R Z4468 u127 127),(R Z7502 u28 28),(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩,⟨⟨(R Z890 u20 20),(R Z5439 u117 117),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1814,Z6004,Z1814,Z1814⟩,⟨(R u116 Z2905 116),Z6910,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z4794,Z7775,Z4794,Z4794⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4950 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5597 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R Z6300 u80 80),Z2058,Z2058⟩,⟨Z3353,Z7153,Z3353,Z3353⟩⟩,⟨⟨Z455,Z5239,Z455,Z455⟩,⟨Z1389,(R (R Z5704 u117 117) u127 127),Z1389,Z1389⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6500,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z4038,(R Z7357 u28 28),Z4038,Z4038⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5369 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),(R Z5836 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z6786 u80 80),Z2665,Z2665⟩,⟨Z4528,(R Z7588 u28 28),Z4528,Z4528⟩⟩,⟨⟨Z910,Z5483,Z910,Z910⟩,⟨(R u116 Z1860 116),Z6056,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2946 57),(R Z6939 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5000 u60 60),Z267,Z267⟩,⟨(R u84 Z1220 84),(R Z5636 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),(R Z6346 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3495,(R Z7199 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z481,Z5269,Z481,Z481⟩,⟨Z1433,(R Z5742 u127 127),Z1433,Z1433⟩,⟨Z2463,Z6582,Z2463,Z2463⟩,⟨Z4210,(R Z7418 u80 80),Z4210,Z4210⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5396 u127 127),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1732,(R (R Z5858 u60 60) u117 117),Z1732,Z1732⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6831,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨(R Z4702 u60 60),Z7654,(R Z4702 u60 60),(R Z4702 u60 60)⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5511 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1921 u117 117),Z6118,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7000 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4845 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4879 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u93 93),(R Z5548 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1966,Z6200,Z1966,Z1966⟩,⟨(R u126 Z3195 126),Z7063,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5047 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z5662 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6404,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3649,Z7259,Z3649,Z3649⟩⟩,⟨⟨Z547,(R Z5305 u60 60),Z547,Z547⟩,⟨Z1566,(R Z5777 u60 60),Z1566,Z1566⟩,⟨Z2560,Z6732,Z2560,Z2560⟩,⟨(R Z4364 u60 60),(R Z7463 u80 80),(R Z4364 u60 60),(R Z4364 u60 60)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5417 u60 60) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,(R Z5970 u80 80),Z1764,Z1764⟩,⟨(R (R Z2872 u117 117) u127 127),Z6884,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4772,(R Z7748 u28 28),Z4772,Z4772⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4903 u60 60) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R (R Z5580 u93 93) u127 127),Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z6252,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3306 126),(R Z7128 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5209,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5692 u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6458,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3868,(R Z7300 u80 80),Z3868,Z3868⟩⟩,⟨⟨Z632,Z5347,Z632,Z632⟩,⟨Z1650,(R Z5824 u117 117),Z1650,Z1650⟩,⟨Z2630,Z6761,Z2630,Z2630⟩,⟨Z4482,(R Z7522 u28 28),Z4482,Z4482⟩⟩,⟨⟨Z895,Z5449,Z895,Z895⟩,⟨Z1825,Z6012,Z1825,Z1825⟩,⟨Z2912,Z6920,Z2912,Z2912⟩,⟨(R Z4798 u127 127),Z7790,(R Z4798 u127 127),(R Z4798 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4964 u60 60),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1175 71),Z5610,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2070,(R (R Z6310 u28 28) u80 80),Z2070,Z2070⟩,⟨Z3372,Z7176,Z3372,Z3372⟩⟩,⟨⟨Z462,(R Z5246 u127 127),Z462,Z462⟩,⟨Z1393,Z5709,Z1393,Z1393⟩,⟨(R Z2344 u110 110),Z6522,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z4056,(R (R Z7401 u28 28) u80 80),Z4056,Z4056⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5375,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5841 u60 60),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2697 116),(R Z6792 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4564,Z7597,Z4564,Z4564⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5492 u60 60),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6068,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2950 121),(R Z6949 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4828⟩⟩,⟨⟨⟨Z287,Z5016,Z287,Z287⟩,⟨(R u84 Z1225 84),(R Z5641 u60 60),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6354,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3505,(R Z7217 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z485,Z5274,Z485,Z485⟩,⟨(R u84 Z1438 84),(R Z5750 u60 60),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z6610,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z4236,(R Z7435 u80 80),Z4236,Z4236⟩⟩,⟨⟨(R u15 Z765 15),Z5400,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1743,(R (R Z5862 u60 60) u127 127),Z1743,Z1743⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6840 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4732 u60 60) u127 127),(R Z7691 u28 28),(R (R Z4732 u60 60) u127 127),(R (R Z4732 u60 60) u127 127)⟩⟩,⟨⟨(R u84 Z1008 84),(R (R Z5517 u93 93) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z6138,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7008,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29280 ok29280)
