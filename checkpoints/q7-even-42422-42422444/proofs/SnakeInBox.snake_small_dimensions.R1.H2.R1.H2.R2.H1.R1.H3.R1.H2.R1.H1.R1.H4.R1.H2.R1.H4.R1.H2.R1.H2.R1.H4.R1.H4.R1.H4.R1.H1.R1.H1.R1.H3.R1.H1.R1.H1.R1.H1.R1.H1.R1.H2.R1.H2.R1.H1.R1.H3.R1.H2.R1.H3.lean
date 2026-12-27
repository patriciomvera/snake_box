import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s30708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495596043) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 125357211287636) (lf 15369412773) (lf 15369412773)) (node (lf 7584096333) (lf 134700912672800) (lf 7584096333) (lf 7584096333)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913))) (node (node (lf 221195) (lf 9150485866255372320796) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 8486484170782192386124) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 138003608961118) (lf 122610245001371) (lf 122610245001371)) (lf 3342663)) (node (node (lf 10134659219) (lf 8412697176895033917484) (lf 10134659219) (lf 10134659219)) (node (lf 5033730115) (lf 9150666049822886068324) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567)) (lf 3424633)) (node (node (lf 1279039888305586188) (lf 1008905279691817012) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5973286921) (lf 134700241944596) (lf 5973286921) (lf 5973286921)) (node (lf 132507124990128) (lf 882806691967041556) (lf 132507124990128) (lf 132507124990128)) (lf 1008905279020367883))) (node (node (node (lf 1138823) (lf 125351439925259) (lf 1138823) (lf 1138823)) (node (lf 12416491657) (lf 1035953271506518116) (lf 12416491657) (lf 12416491657)) (node (lf 119860928987282) (lf 137999715991588) (lf 119860928987282) (lf 119860928987282)) (node (lf 3424537) (lf 1071957878195994672) (lf 3424537) (lf 3424537))) (node (node (lf 112710479093893) (lf 1008892085552283676) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 1008926169741606996) (lf 106114751766673) (lf 106114751766673)) (node (lf 123160269373598) (lf 138001997692998) (lf 123160269373598) (lf 123160269373598)) (lf 3359063)) (node (node (lf 5704687637) (lf 981886985428484148) (lf 5704687637) (lf 5704687637)) (node (lf 55531042054213) (lf 1130488177992351752) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 792716007184924684) (lf 62129454243913) (lf 62129454243913)) (lf 3408255)) (node (node (lf 999887088878043286) (lf 119859653853274) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 99739700883462732043010058) (lf 1103503964429336596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 882795696984981540) (lf 2023635) (lf 2023635)) (lf 125356808634379))) (node (node (node (lf 1409392645) (lf 6641602571436743295004) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 1008916274136907848) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8120901717) (lf 1130500274902138922) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 7969885260326791331908) (lf 3211559) (lf 3211559))) (node (node (lf 1302667) (lf 810742498040643628) (lf 1302667) (lf 1302667)) (node (lf 837768498751226002) (lf 1117019159478976596) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6913040483) (lf 5460866824533992112136) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 5972860937) (lf 7527172400960118521908) (lf 5972860937) (lf 5972860937)) (node (lf 1026932878448541828) (lf 1103492968507588616) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177933) (lf 828755799320117260) (lf 16175177933) (lf 16175177933)) (lf 1008892087498440732)) (node (node (lf 1008911880453062800) (lf 131953878499412) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5167947789) (lf 16443179158) (lf 5167947789) (lf 5167947789)) (node (lf 2007221) (lf 108861718331462) (lf 2007221) (lf 2007221)) (lf 126456723202150))) (node (node (node (lf 1105927) (lf 810733701947621404) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 8855464086054305038408) (lf 130303739125925) (lf 130303739125925)) (node (lf 15034163400) (lf 1130514568956166192) (lf 15034163400) (lf 15034163400)) (node (lf 3309873) (lf 8781623067663315697738) (lf 3309873) (lf 3309873))) (node (node (lf 3288473609) (lf 9150485875051465343020) (lf 3288473609) (lf 3288473609)) (node (lf 12953526453) (lf 1080983764853407834) (lf 12953526453) (lf 12953526453)) (node (lf 13134604255219359170596) (lf 882806691161735176) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3441003)) (node (node (lf 120407060603027) (lf 9150503893848021368884) (lf 120407060603027) (lf 120407060603027)) (node (lf 4899528773) (lf 1130493675819008012) (lf 4899528773) (lf 4899528773)) (node (lf 132507192058031) (lf 909804097522712588) (lf 132507192058031) (lf 132507192058031)) (lf 94565113888779)) (node (node (lf 8338730055520019054755) (lf 918844288031883336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 138001058578458) (lf 5302214727) (lf 5302214727)) (node (lf 909407) (lf 7453250305681208459296) (lf 909407) (lf 909407)) (lf 1035940071326973963)))) (node (node (node (node (lf 548869) (lf 119855827992666) (lf 548869) (lf 548869)) (node (lf 1324114368157466630) (lf 136352327729236) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12396716463577138528272) (lf 1103475378200330276) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 981870486714220572) (lf 1269899) (lf 1269899)) (node (lf 1369155862660481040) (lf 8412724216084984234060) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1126020317460381850) (lf 138004682702958) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490125)) (node (node (lf 10403111059) (lf 9150566939844758159404) (lf 10403111059) (lf 10403111059)) (node (lf 13624713411) (lf 137998105485324) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 6272559594774731063308) (lf 131407143297191) (lf 131407143297191)) (lf 3539321)) (node (node (lf 88521223348365) (lf 1026919678201331764) (lf 88521223348365) (lf 88521223348365)) (node (lf 110514274869385) (lf 1130493676355878932) (lf 110514274869385) (lf 110514274869385)) (node (lf 958547) (lf 7453367392674450538516) (lf 958547) (lf 958547)) (lf 98965107064884))) (node (node (node (lf 1204363) (lf 1117018059967332363) (lf 1204363) (lf 1204363)) (node (lf 101166211170440) (lf 1080990367291932774) (lf 101166211170440) (lf 101166211170440)) (node (lf 12544308436063486623764) (lf 134702523793446) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3277083) (lf 891820490707484740) (lf 3277083) (lf 3277083))) (node (node (lf 7526974222789667537028) (lf 8855464061865049227292) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174817457) (lf 1080983764853276756) (lf 16174817457) (lf 16174817457)) (node (lf 1843297) (lf 1130525565817438282) (lf 1843297) (lf 1843297)) (lf 3490135)) (node (node (lf 810733704834072708) (lf 1080966177230815284) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97926681115941660810297348) (lf 1130493675550572552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 6125012663782550487052) (lf 66527500738633) (lf 66527500738633)) (lf 123154362793995)) (node (node (lf 1297089471455658000) (lf 131954281758832) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 113813212455107) (lf 1103512760522489876) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056371) (lf 792727002972291114) (lf 2056371) (lf 2056371)) (lf 12483387498))) (node (node (node (lf 4630814725) (lf 8412490002516081475612) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1117002666804412488) (lf 1417261) (lf 1417261)) (node (lf 729161) (lf 1130512369530224682) (lf 729161) (lf 729161)) (node (lf 3162411) (lf 909834883848290372) (lf 3162411) (lf 3162411))) (node (node (lf 1433735) (lf 918836590108311596) (lf 1433735) (lf 1433735)) (node (lf 1387172460461703188) (lf 8412724223781565628506) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7181492323) (lf 8781316786604770230280) (lf 7181492323) (lf 7181492323)) (lf 3506533)) (node (node (lf 153937533730824) (lf 8412616116499787612212) (lf 153937533730824) (lf 153937533730824)) (node (lf 6912860231) (lf 1103503963624030216) (lf 6912860231) (lf 6912860231)) (node (lf 15906480301) (lf 8191120057635816423436) (lf 15906480301) (lf 15906480301)) (lf 85769020735499)) (node (node (lf 2886000675) (lf 119859250544730) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871693) (lf 138001998069830) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988130267224) (lf 118757322981464) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 136352327729159))) (node (node (node (lf 1122439) (lf 918836589034569756) (lf 1122439) (lf 1122439)) (node (lf 130304007577741) (lf 9150620998433449492552) (lf 130304007577741) (lf 130304007577741)) (node (lf 136354476007624) (lf 134701986414640) (lf 136354476007624) (lf 136354476007624)) (lf 3424565)) (node (node (lf 401425) (lf 8412634126500250615852) (lf 401425) (lf 401425)) (node (lf 136352328261812) (lf 1026943867457142880) (lf 136352328261812) (lf 136352328261812)) (node (lf 1099008066820260036) (lf 7305793433487435923464) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3285391)) (node (node (lf 120409073868947) (lf 1035926877187506228) (lf 120409073868947) (lf 120409073868947)) (node (lf 5973286983) (lf 1103478675124649996) (lf 5973286983) (lf 5973286983)) (node (lf 131957436039342) (lf 101165137297428) (lf 131957436039342) (lf 131957436039342)) (lf 1116987273641295883)) (node (node (lf 55528894341157) (lf 1026930679088971848) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731143) (lf 1130514567479771162) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 7453250307880231714852) (lf 3195139) (lf 3195139)) (lf 1117004865827602443)))) (node (node (node (node (lf 548883) (lf 1035951068658057312) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 119859653197914) (lf 11879637157) (lf 11879637157)) (node (lf 1728595) (lf 138001058660388) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 7305703380186586021930) (lf 3326221) (lf 3326221))) (node (node (lf 42333143932933) (lf 85769021194268) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702701) (lf 8486529206778466173004) (lf 11879702701) (lf 11879702701)) (node (lf 6510338139) (lf 1103500669115629636) (lf 6510338139) (lf 6510338139)) (lf 3244369)) (node (node (lf 14161240211) (lf 1026915280154820652) (lf 14161240211) (lf 14161240211)) (node (lf 14161600707) (lf 138002266234954) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 7305577262904345001996) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391869)) (node (node (lf 86321998758028) (lf 8855473082258443518004) (lf 86321998758028) (lf 86321998758028)) (node (lf 110514207752328) (lf 134702523645972) (lf 110514207752328) (lf 110514207752328)) (node (lf 1666395640378834994) (lf 8191327227616722354196) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 1116991672695062580))) (node (node (node (lf 1597587) (lf 1080990361923141643) (lf 1597587) (lf 1597587)) (node (lf 1342096881098178570) (lf 1117024661869101168) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 6376071251) (lf 1130514568285077542) (lf 6376071251) (lf 6376071251)) (node (lf 3522845) (lf 999907981276201030) (lf 3522845) (lf 3522845))) (node (node (lf 139275) (lf 1080949679992946716) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 123152416637012) (lf 1466419) (lf 1466419)) (node (lf 1585320401457315872) (lf 999917872384557144) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440987)) (node (node (lf 810733704834072708) (lf 105565196550196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125907840344261) (lf 1130496974085505032) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076801099) (lf 8781343810401557757964) (lf 61030076801099) (lf 61030076801099)) (lf 810733704162213916)) (node (node (lf 106113677893777) (lf 1117002671233892424) (lf 106113677893777) (lf 106113677893777)) (node (lf 8043708269824413548682) (lf 137999447932960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224480056518695862450) (lf 108864000409670) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136351925231736))) (node (node (node (lf 13221568645) (lf 837768497206820892) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 8855419050058031251528) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510288981) (lf 138000118644778) (lf 6510288981) (lf 6510288981)) (node (lf 3375405) (lf 999906876395864132) (lf 3375405) (lf 3375405))) (node (node (lf 1695919) (lf 105564659679276) (lf 1695919) (lf 1695919)) (node (lf 101716973740181) (lf 9150593986731289870426) (lf 101716973740181) (lf 101716973740181)) (node (lf 15369789635) (lf 972859992011636744) (lf 15369789635) (lf 15369789635)) (lf 3424615)) (node (node (lf 1270030489893355530) (lf 9150485879449511854132) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 127007486189767) (lf 1103512759717183496) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211051) (lf 7453277316283856453644) (lf 7584211051) (lf 7584211051)) (lf 102266124468235)) (node (node (lf 11476967587) (lf 123157785428064) (lf 11476967587) (lf 11476967587)) (node (lf 129756131049612) (lf 16442900584) (lf 129756131049612) (lf 129756131049612)) (node (lf 136905708437688) (lf 828753601236353050) (lf 136905708437688) (lf 136905708437688)) (lf 1008916276754251848))) (node (node (node (lf 1122313) (lf 102265051234332) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907596) (lf 981896874993287244) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 50033349713947) (lf 134703329247300) (lf 50033349713947) (lf 50033349713947)) (lf 3408183)) (node (node (lf 10805715081) (lf 9150503889449974857772) (lf 10805715081) (lf 10805715081)) (node (lf 1126002723126591642) (lf 1080987063388291168) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892455) (lf 882780300735184904) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 8043618171440365453450) (lf 8265123228703135580212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933166964745) (lf 1103490769752735756) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211049) (lf 7969714097152671875092) (lf 7584211049) (lf 7584211049)) (lf 900818886352863243)) (node (node (lf 11611185315) (lf 981896881838440524) (lf 11611185315) (lf 11611185315)) (node (lf 16040714443) (lf 1130493677161185312) (lf 16040714443) (lf 16040714443)) (node (lf 3350935) (lf 792723701350400036) (lf 3350935) (lf 3350935)) (lf 123151745449995)))) (node (node (node (node (lf 1138821) (lf 1117015861950873696) (lf 1138821) (lf 1138821)) (node (lf 11879637129) (lf 1035951072483262560) (lf 11879637129) (lf 11879637129)) (node (lf 6107586627) (lf 1130514568150859812) (lf 6107586627) (lf 6107586627)) (node (lf 3260687) (lf 8191264189316566958122) (lf 3260687) (lf 3260687))) (node (node (lf 81000834017446539126980612) (lf 981870487788011548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607919) (lf 8855473095452583051340) (lf 132504104607919) (lf 132504104607919)) (node (lf 123710025195727) (lf 1130514570432561222) (lf 123710025195727) (lf 123710025195727)) (lf 3424597)) (node (node (lf 29139004465171) (lf 9150666019036560490540) (lf 29139004465171) (lf 29139004465171)) (node (lf 1613893) (lf 1103463281693196296) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 666609717644263436) (lf 62129454243941) (lf 62129454243941)) (lf 3506557)) (node (node (lf 14966595743) (lf 9150666023434607001652) (lf 14966595743) (lf 14966595743)) (node (lf 50032947060803) (lf 1130512368053829652) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007251) (lf 999887088273571872) (lf 2007251) (lf 2007251)) (lf 112162669420620))) (node (node (node (lf 872488965) (lf 131948912394251) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 918844282260521032) (lf 102816082665643) (lf 102816082665643)) (node (lf 188022394601542) (lf 137999850209318) (lf 188022394601542) (lf 188022394601542)) (node (lf 3178789) (lf 999917876880851032) (lf 3178789) (lf 3178789))) (node (node (lf 1187975) (lf 810742496564248620) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 125351439925332) (lf 12148170915) (lf 12148170915)) (node (lf 15101313184) (lf 1103512765488545886) (lf 15101313184) (lf 15101313184)) (lf 3408225)) (node (node (lf 10134634630) (lf 1035933479491911732) (lf 10134634630) (lf 10134634630)) (node (lf 1026932878649893058) (lf 138001058430984) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1630363545429098538) (lf 7453223273088327909388) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85770967351324)) (node (node (lf 864779649745649808) (lf 1117004870257147980) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 981897982089117834) (lf 137999850586150) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958549) (lf 130854232965230) (lf 958549) (lf 958549)) (lf 12886007892))) (node (node (node (lf 11074183301) (lf 8043591149838238384156) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510409228) (lf 8855446071655795523656) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526963769417) (lf 1103489672657010736) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 8781623065464292442182) (lf 3178801) (lf 3178801))) (node (node (lf 2214731789) (lf 7527172396562072010796) (lf 2214731789) (lf 2214731789)) (node (lf 1098977826827436180) (lf 9150612001129799385178) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1035953273856082082) (lf 7231817306008113594376) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3309929)) (node (node (lf 87421711769747) (lf 8412634130898297126964) (lf 87421711769747) (lf 87421711769747)) (node (lf 1035937878814244998) (lf 1130488178260787212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960551) (lf 7969876222341210996748) (lf 7449960551) (lf 7449960551)) (lf 918828891312324652)) (node (node (lf 12013854883) (lf 1080990366889279590) (lf 12013854883) (lf 12013854883)) (node (lf 647243) (lf 1130493676758532122) (lf 647243) (lf 647243)) (node (lf 3113076) (lf 972878684917268506) (lf 3113076) (lf 3113076)) (lf 1117002667811340360))) (node (node (node (lf 13490069641) (lf 1008911880117026844) (lf 13490069641) (lf 13490069641)) (node (lf 11879702695) (lf 112157300260940) (lf 11879702695) (lf 11879702695)) (node (lf 1558295504352788506) (lf 138002266783818) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227973)) (node (node (lf 1204243) (lf 1035922479140995116) (lf 1204243) (lf 1204243)) (node (lf 12953452704) (lf 8855473108646722584676) (lf 12953452704) (lf 12953452704)) (node (lf 61029808365607) (lf 8191327221019652587528) (lf 61029808365607) (lf 61029808365607)) (lf 3506547)) (node (node (lf 18143888236557) (lf 8855419039062914973748) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899512329) (lf 1130525561656688652) (lf 4899512329) (lf 4899512329)) (node (lf 1657386792662138928) (lf 8191093040436098662420) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 98961684070411)) (node (node (lf 12148121765) (lf 112163071803468) (lf 12148121765) (lf 12148121765)) (node (lf 1071978770998051014) (lf 1130511269347491872) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795)) (lf 9060565076))))) (node (node (node (node (node (lf 90117) (lf 1008926172358901850) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 126456722931796) (lf 15369281669) (lf 15369281669)) (node (lf 7584096329) (lf 137999447556128) (lf 7584096329) (lf 7584096329)) (node (lf 3260681) (lf 972878685722574886) (lf 3260681) (lf 3260681))) (node (node (lf 352267) (lf 8265060165114212745244) (lf 352267) (lf 352267)) (node (lf 1071953480082866342) (lf 981896876067078220) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1126021967331868874) (lf 16443179112) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162443)) (node (node (lf 10403094675) (lf 8486484153190006341676) (lf 10403094675) (lf 10403094675)) (node (lf 5033746499) (lf 1117019159479009382) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 5903624713299868942348) (lf 127008828350631) (lf 127008828350631)) (lf 3449251)) (node (node (lf 88521223397525) (lf 8855446060660679245876) (lf 88521223397525) (lf 88521223397525)) (node (lf 7047028745) (lf 137998776827924) (lf 7047028745) (lf 7047028745)) (node (lf 16175186096) (lf 891813891221798932) (lf 16175186096) (lf 16175186096)) (lf 1008905281906409524))) (node (node (node (lf 1204359) (lf 1080989263955099748) (lf 1204359) (lf 1204359)) (node (lf 12416589961) (lf 125357211336804) (lf 12416589961) (lf 12416589961)) (node (lf 48933972369429) (lf 1130534359360454692) (lf 48933972369429) (lf 48933972369429)) (node (lf 3522841) (lf 882802290967740464) (lf 3522841) (lf 3522841))) (node (node (lf 112711552835717) (lf 8855446047466539712540) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607917) (lf 1026940568519524436) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008928926708908190) (lf 1103512763877933126) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408215)) (node (node (lf 46732801187861) (lf 1008908583192756276) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042086981) (lf 1103469878763061256) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 882787999732498444) (lf 66527500755017) (lf 66527500755017)) (lf 3441023)) (node (node (lf 1318945) (lf 125357211992164) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 1130525562193559572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 101166211055654) (lf 2023603) (lf 2023603)) (lf 12483117063))) (node (node (node (lf 2483134469) (lf 7527046286976412385308) (lf 2483134469) (lf 2483134469)) (node (lf 837765199746654346) (lf 1026930672914825288) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 729173) (lf 138001058709546) (lf 729173) (lf 729173)) (node (lf 3227943) (lf 8191246189211708604484) (lf 3227943) (lf 3227943))) (node (node (lf 1433739) (lf 9150395803058917769260) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 131948912394324) (lf 1482805) (lf 1482805)) (node (lf 7181475939) (lf 6272523563778688778248) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 5972959241) (lf 900818887158333492) (lf 5972959241) (lf 5972959241)) (node (lf 1026932878649892996) (lf 1130514566271811592) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175177901) (lf 7231889365801174908940) (lf 16175177901) (lf 16175177901)) (lf 1026906486007955484)) (node (node (lf 1335331) (lf 136351925076052) (lf 1335331) (lf 1335331)) (node (lf 1495237412451287052) (lf 16845832342) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130791) (lf 1071965573032558662) (lf 16712130791) (lf 16712130791)) (lf 12885770251))) (node (node (node (lf 73735) (lf 8855247889082935050268) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 9150611991234194735176) (lf 130303739125901) (lf 130303739125901)) (node (lf 16644833497) (lf 1103500667773452336) (lf 16644833497) (lf 16644833497)) (node (lf 3326257) (lf 999917871512141912) (lf 3326257) (lf 3326257))) (node (node (lf 139273) (lf 918828887621337132) (lf 139273) (lf 139273)) (node (lf 136902151184565) (lf 1117012562409242714) (lf 136902151184565) (lf 136902151184565)) (node (lf 13134604253569890156580) (lf 891813890416492552) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457387)) (node (node (lf 120409073885339) (lf 981883680853753908) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933166964805) (lf 1130494775330652172) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957436235982) (lf 8781559983183671934988) (lf 131957436235982) (lf 131957436235982)) (lf 94567328989228)) (node (node (lf 1351717) (lf 109964048367688) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1130511268944838682) (lf 6375989323) (lf 6375989323)) (node (lf 25636487262) (lf 999900283084193824) (lf 25636487262) (lf 25636487262)) (lf 112157300195339)))) (node (node (node (node (lf 286731) (lf 1117012563415990362) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 1008926176184107098) (lf 15503515811) (lf 15503515811)) (node (lf 12396716473472877428752) (lf 1130496975964553252) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3195149) (lf 7305793449980110340134) (lf 3195149) (lf 3195149))) (node (node (lf 1400971) (lf 1008892084881096732) (lf 1400971) (lf 1400971)) (node (lf 1369155862660481040) (lf 1008918473831350348) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9224371956382669815962) (lf 1103490773510832196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3539277)) (node (node (lf 12013723795) (lf 1008900881645305900) (lf 12013723795) (lf 12013723795)) (node (lf 14161584323) (lf 137999716098084) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 6493920523659648335884) (lf 135805189808295) (lf 135805189808295)) (lf 3187075)) (node (node (lf 720662262378037388) (lf 8855464075059188760628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119310502125705) (lf 1103473178103300116) (lf 119310502125705) (lf 119310502125705)) (node (lf 811091) (lf 8191237155624174780436) (lf 811091) (lf 811091)) (lf 98963160465419))) (node (node (node (lf 1335435) (lf 126452897759334) (lf 1335435) (lf 1335435)) (node (lf 101166882275464) (lf 1117019164310962278) (lf 101166882275464) (lf 101166882275464)) (node (lf 102762974708232082422267924) (lf 138001058676774) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3440925) (lf 972885284000301124) (lf 3440925) (lf 3440925))) (node (node (lf 7527046280383705464964) (lf 9150611967044938924060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 1117012562409111636) (lf 16174686353) (lf 16174686353)) (node (lf 6510338137) (lf 134703731245130) (lf 6510338137) (lf 6510338137)) (lf 3539287)) (node (node (lf 85771907383428) (lf 1116994974249844788) (lf 85771907383428) (lf 85771907383428)) (node (lf 112713432342723) (lf 1103473177297993736) (lf 112713432342723) (lf 112713432342723)) (node (lf 66528037642313) (lf 6272586616372495335436) (lf 66528037642313) (lf 66528037642313)) (lf 125353386082315)) (node (node (lf 106113677910173) (lf 136352328269944) (lf 106113677910173) (lf 106113677910173)) (node (lf 120410416455883) (lf 1130534358286712852) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 101166882144304) (lf 1859795) (lf 1859795)) (lf 131953878499339))) (node (node (node (lf 9463472261) (lf 8486276978811053899804) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 8265123239698251857992) (lf 26941055131685) (lf 26941055131685)) (node (lf 991321) (lf 1130514568553513002) (lf 991321) (lf 991321)) (node (lf 3195179) (lf 8191327254005001420868) (lf 3195179) (lf 3195179))) (node (node (lf 1695879) (lf 981886984891613228) (lf 1695879) (lf 1695879)) (node (lf 11363716796102272647188) (lf 8486511200076538052698) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7181459523) (lf 101165137199112) (lf 7181459523) (lf 7181459523)) (lf 3539301)) (node (node (lf 1261056276323008520) (lf 8486403092794760036404) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 98531217785703672605851654) (lf 1130525561388253192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080994217999302828) (lf 765688909446594572) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1116978478555529244)) (node (node (lf 3422904355) (lf 1080983769819512922) (lf 3422904355) (lf 3422904355)) (node (lf 130305886822541) (lf 138002266505290) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716307144808) (lf 1071975468637208664) (lf 206716307144808) (lf 206716307144808)) (lf 136352327852152))) (node (node (node (lf 1237127) (lf 981886983817871388) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 1080973869248757832) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794139) (lf 138000521297968) (lf 1794139) (lf 1794139)) (lf 3473717)) (node (node (lf 9731940489) (lf 8486421102795223040044) (lf 9731940489) (lf 9731940489)) (node (lf 137451504287914) (lf 8855464099248444571744) (lf 137451504287914) (lf 137451504287914)) (node (lf 1099008066820260004) (lf 7453367386077380771848) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408241)) (node (node (lf 6862900449933387776138) (lf 98963160727604) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7047028807) (lf 1130500272888872972) (lf 7047028807) (lf 7047028807)) (node (lf 1080995317645164718) (lf 972859992816943124) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 102266662117428)) (node (node (lf 55528894275589) (lf 1080973874617516104) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449862223) (lf 1130525562596212762) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 8191120070829955956772) (lf 3252619) (lf 3252619)) (lf 119852807913483)))) (node (node (node (node (lf 548899) (lf 123154362876000) (lf 548899) (lf 548899)) (node (lf 12416508069) (lf 1080983770222166106) (lf 12416508069) (lf 12416508069)) (node (lf 696403) (lf 1103489671851704356) (lf 696403) (lf 696403)) (node (lf 3162383) (lf 792726999885283370) (lf 3162383) (lf 3162383))) (node (node (lf 42334217805837) (lf 1080949679992766492) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 1026932872340865100) (lf 106114751783085) (lf 106114751783085)) (node (lf 794719) (lf 1130525565414785092) (lf 794719) (lf 794719)) (lf 3342673)) (node (node (lf 7748434236364146507923) (lf 9150611975841031946284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235342531) (lf 138003608412254) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 7453151215494289850380) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3416479)) (node (node (lf 87971467526284) (lf 9150620987438333214772) (lf 87971467526284) (lf 87971467526284)) (node (lf 118760746303624) (lf 138001058529300) (lf 118760746303624) (lf 118760746303624)) (node (lf 2023669) (lf 84672462520346) (lf 2023669) (lf 2023669)) (lf 1116991671687872523))) (node (node (node (lf 1597603) (lf 1117019160485757030) (lf 1597603) (lf 1597603)) (node (lf 10994736873683535806474) (lf 918844280784126024) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6376071239) (lf 1103500667102363686) (lf 6376071239) (lf 6376071239)) (node (lf 3178785) (lf 108864000032838) (lf 3178785) (lf 3178785))) (node (node (lf 647179) (lf 1116978477548781596) (lf 647179) (lf 647179)) (node (lf 434227) (lf 1080987063388209236) (lf 434227) (lf 434227)) (node (lf 123710025179297) (lf 134704670769240) (lf 123710025179297) (lf 123710025179297)) (lf 3473755)) (node (node (lf 98966516703364) (lf 981890283963367476) (lf 98966516703364) (lf 98966516703364)) (node (lf 112713432342661) (lf 1103478674856214536) (lf 112713432342661) (lf 112713432342661)) (node (lf 61030076604459) (lf 6272613637970259607564) (lf 61030076604459) (lf 61030076604459)) (lf 102265050595339)) (node (node (lf 123705863938193) (lf 981896881435787340) (lf 123705863938193) (lf 123705863938193)) (node (lf 927853687049044106) (lf 134701181485092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007157) (lf 118759605059672) (lf 2007157) (lf 2007157)) (lf 109964048785480))) (node (node (node (lf 10000375941) (lf 864790094971043868) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458404) (lf 9150566955237920948296) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 66526426865737) (lf 1130534359763107882) (lf 66526426865737) (lf 66526426865737)) (node (lf 3457325) (lf 1071964470836527172) (lf 3457325) (lf 3457325))) (node (node (lf 7600842271574581133446) (lf 981890283426496556) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101716973625493) (lf 8486529214475047567450) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369789603) (lf 999881589775908872) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 10404368996933625331722) (lf 918833285667848244) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 127007486173379) (lf 1130534357481406472) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856929871) (lf 792710507210866700) (lf 62129856929871) (lf 62129856929871)) (lf 105564659351563)) (node (node (lf 12013838499) (lf 125356808683620) (lf 12013838499) (lf 12013838499)) (node (lf 1062962225558880396) (lf 16845553768) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905573990584) (lf 7231889373497756303386) (lf 136905573990584) (lf 136905573990584)) (lf 1026930672914726923))) (node (node (node (lf 9740205138888510980100) (lf 1080966175620202524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 1008918473160163404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558297154224275530) (lf 134703463465030) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 11879456905) (lf 981879282807242796) (lf 11879456905) (lf 11879456905)) (node (lf 106115288670369) (lf 1117015860944126048) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 7969885227341442498568) (lf 61029942616135) (lf 61029942616135)) (lf 3391859)) (node (node (lf 8043618172539877081226) (lf 8412697181293080428596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57729259986953) (lf 1130512367516958732) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856913457) (lf 6272631656766815633428) (lf 62129856913457) (lf 62129856913457)) (lf 918833285130780679)) (node (node (lf 12148056227) (lf 1008918479602712652) (lf 12148056227) (lf 12148056227)) (node (lf 14966972615) (lf 1130494776672829472) (lf 14966972615) (lf 14966972615)) (node (lf 3416479) (lf 101166076461092) (lf 3416479) (lf 3416479)) (lf 125353386082388)))) (node (node (node (node (lf 1204357) (lf 1117015860944044043) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 123158188081248) (lf 12416508041) (lf 12416508041)) (node (lf 6107586579) (lf 1103500666968145956) (lf 6107586579) (lf 6107586579)) (node (lf 3293455) (lf 909820590197129258) (lf 3293455) (lf 3293455))) (node (node (lf 95118293082253) (lf 9150566931048665137180) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 9150621000632472748108) (lf 12953460909) (lf 12953460909)) (node (lf 123710025195679) (lf 1103500669249847366) (lf 123710025195679) (lf 123710025195679)) (lf 3473749)) (node (node (lf 46732801122323) (lf 105565599989812) (lf 46732801122323) (lf 46732801122323)) (node (lf 55530505150531) (lf 1130484879457419272) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500755045) (lf 8781316788803793485836) (lf 66527500755045) (lf 66527500755045)) (lf 3539325)) (node (node (lf 10671579287) (lf 109964049203272) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 1130514567077117972) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 87970997403680) (lf 2007219) (lf 2007219)) (lf 12483387476))) (node (node (node (lf 1409359877) (lf 136347495776267) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 8855355999663247949896) (lf 102815948431523) (lf 102815948431523)) (node (lf 1777753) (lf 1103512761730449446) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 118759604682840) (lf 3195173) (lf 3195173))) (node (node (lf 1302673) (lf 8043591158634331406380) (lf 1302673) (lf 1302673)) (node (lf 12148170899) (lf 1080989262411497556) (lf 12148170899) (lf 12148170899)) (node (lf 123709958062240) (lf 1130534363252768862) (lf 123709958062240) (lf 123709958062240)) (lf 3440993)) (node (node (lf 10604437638) (lf 105565196730420) (lf 10604437638) (lf 10604437638)) (node (lf 918844288368394372) (lf 1103489669972656136) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1630363545428901930) (lf 738667311682322444) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85767544340491)) (node (node (lf 1008894837821505680) (lf 123157785346132) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1679437) (lf 138000119021610) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 909834886935298116) (lf 958517) (lf 958517)) (lf 123158188318816))) (node (node (node (lf 13221666949) (lf 8264952078723155656732) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 9150593976835685220424) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120967257) (lf 1103490772168654896) (lf 8120967257) (lf 8120967257)) (node (lf 3211569) (lf 8781650087062056714310) (lf 3211569) (lf 3211569))) (node (node (lf 3288473613) (lf 900814489111822380) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296204436) (lf 1035947768177016922) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1876069) (lf 693629116385280008) (lf 1876069) (lf 1876069)) (lf 3342697)) (node (node (lf 102815008792731) (lf 8486421107193269551156) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035941177416278150) (lf 1103469879031496716) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076833871) (lf 882782499758440460) (lf 61030076833871) (lf 61030076833871)) (lf 94563637493771)) (node (node (lf 15235080355) (lf 131953878499434) (lf 15235080355) (lf 15235080355)) (node (lf 647239) (lf 1130494776270176282) (lf 647239) (lf 647239)) (node (lf 2056429) (lf 882790196339834906) (lf 2056429) (lf 2056429)) (lf 981896878281670732))) (node (node (node (lf 900799099506311300) (lf 1035933477881298972) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 1080976068271833164) (lf 16040468655) (lf 16040468655)) (node (lf 12765570287405265141786) (lf 134704671424600) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162439)) (node (node (lf 1812111379) (lf 94565114216492) (lf 1812111379) (lf 1812111379)) (node (lf 106115221553312) (lf 9150621013826612281444) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808136231) (lf 972852293282758664) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 18143888187405) (lf 9150566944242804670516) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 134699570495500) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192107185) (lf 828753600833699860) (lf 132507192107185) (lf 132507192107185)) (lf 98965375320116)) (node (node (lf 11611185285) (lf 1117004870659801164) (lf 11611185285) (lf 11611185285)) (node (lf 5302231113) (lf 1130512368859136032) (lf 5302231113) (lf 5302231113)) (node (lf 3383707) (lf 828759099599880230) (lf 3383707) (lf 3383707)) (lf 7114227723))))) (node (node (node (node (node (lf 155653) (lf 1008926169741606923) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 12885770324) (lf 125906229436549) (lf 125906229436549)) (node (lf 7584096273) (lf 1130534359092019232) (lf 7584096273) (lf 7584096273)) (node (lf 3293449) (lf 999900283486847014) (lf 3293449) (lf 3293449))) (node (node (lf 614411) (lf 8412634117704157593628) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 8855419052257054507084) (lf 1450033) (lf 1450033)) (node (lf 1126021967331868826) (lf 16845832296) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3195211)) (node (node (lf 12013707411) (lf 981879283881033772) (lf 12013707411) (lf 12013707411)) (node (lf 5570617411) (lf 9150666050922397696102) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941383) (lf 6051198665889813790732) (lf 135805726941383) (lf 135805726941383)) (lf 3473785)) (node (node (lf 88521223397517) (lf 9150593965840568942644) (lf 88521223397517) (lf 88521223397517)) (node (lf 57730333745161) (lf 1103469879568367636) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175169712) (lf 101165002719252) (lf 16175169712) (lf 16175169712)) (lf 1026919680147488820))) (node (node (node (lf 1335431) (lf 1080989262411497483) (lf 1335431) (lf 1335431)) (node (lf 101166882275492) (lf 1117018064799334500) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933972254741) (lf 1130496976098770982) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195163) (lf 972874283515314224) (lf 3195163) (lf 3195163))) (node (node (lf 112711552966797) (lf 9150593952646429409308) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833297) (lf 1035947767908483156) (lf 132503030833297) (lf 132503030833297)) (node (lf 123160269275294) (lf 1130534361642156102) (lf 123160269275294) (lf 123160269275294)) (lf 3424599)) (node (node (lf 99516339626131) (lf 1026922981702271028) (lf 99516339626131) (lf 99516339626131)) (node (lf 55531042021381) (lf 1130491476527284232) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642341) (lf 909809597496770572) (lf 66528037642341) (lf 66528037642341)) (lf 3473791)) (node (node (lf 6509830173) (lf 126456723619942) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385855918090) (lf 134700107366420) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056419) (lf 972868789044183078) (lf 2056419) (lf 2056419)) (lf 12483354730))) (node (node (node (lf 4630618117) (lf 774704903452196892) (lf 4630618117) (lf 4630618117)) (node (lf 837764100167843978) (lf 109958277005384) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8120967257) (lf 1103489672254357546) (lf 8120967257) (lf 8120967257)) (node (lf 3309863) (lf 891820485338775620) (lf 3309863) (lf 3309863))) (node (node (lf 1695883) (lf 105565599924268) (lf 1695883) (lf 1695883)) (node (lf 29140480991253) (lf 136347495776340) (lf 29140480991253) (lf 29140480991253)) (node (lf 6778806339) (lf 7453115184498247565320) (lf 6778806339) (lf 6778806339)) (lf 3424613)) (node (node (lf 153937533730836) (lf 8043681235024925491252) (lf 153937533730836) (lf 153937533730836)) (node (lf 1630279) (lf 1103500665089097736) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 7305676342096147333132) (lf 15906676941) (lf 15906676941)) (lf 1026906483658555403)) (node (node (lf 2617548835) (lf 1008926175781453914) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871749) (lf 134703328968772) (lf 130305886871749) (lf 130305886871749)) (node (lf 16645021926) (lf 999910178017755210) (lf 16645021926) (lf 16645021926)) (lf 131954281152519))) (node (node (node (lf 319495) (lf 9150395794262824747036) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1035937872572366920) (lf 97318390243469) (lf 97318390243469)) (node (lf 16644776136) (lf 1103503966308384816) (lf 16644776136) (lf 16644776136)) (node (lf 3375413) (lf 8781650096957661364312) (lf 3375413) (lf 3375413))) (node (node (lf 3288604689) (lf 8043699245025388494892) (lf 3288604689) (lf 3288604689)) (node (lf 16711622837) (lf 9150666044325327929434) (lf 16711622837) (lf 16711622837)) (node (lf 125909316706469) (lf 972878683709308936) (lf 125909316706469) (lf 125909316706469)) (lf 3506539)) (node (node (lf 102815008776339) (lf 1008905279020630068) (lf 102815008776339) (lf 102815008776339)) (node (lf 57729259987013) (lf 1103475376589717516) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436235950) (lf 738672812193251348) (lf 131957436235950) (lf 131957436235950)) (lf 1080958476085461003)) (node (node (lf 29140078338083) (lf 981894682815184968) (lf 29140078338083) (lf 29140078338083)) (node (lf 7449731147) (lf 1130512368456482842) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 828753601907441700) (lf 3162371) (lf 3162371)) (lf 1080976068271767563)))) (node (node (node (node (lf 548875) (lf 1117012562409111563) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 1026940574693621850) (lf 15503581351) (lf 15503581351)) (node (lf 12396716473472877395984) (lf 1103478676735262756) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 3244301) (lf 882796793409601574) (lf 3244301) (lf 3244301))) (node (node (lf 1663115) (lf 1026906483659014172) (lf 1663115) (lf 1663115)) (node (lf 167133284016144) (lf 8855446073854818779212) (lf 167133284016144) (lf 167133284016144)) (node (lf 1826911) (lf 1130512371275055172) (lf 1826911) (lf 1826911)) (lf 3178833)) (node (node (lf 14161207443) (lf 9150593961442522431532) (lf 14161207443) (lf 14161207443)) (node (lf 15235326147) (lf 138000521404464) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 828743704692031500) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3219847)) (node (node (lf 87971467575444) (lf 9150611980239078457396) (lf 87971467575444) (lf 87971467575444)) (node (lf 119310502109321) (lf 1130494775867523092) (lf 119310502109321) (lf 119310502109321)) (node (lf 811059) (lf 882786897804951572) (lf 811059) (lf 811059)) (lf 98965375500340))) (node (node (node (lf 1597579) (lf 126450951569419) (lf 1597579) (lf 1597579)) (node (lf 101166882259080) (lf 131954281152618) (lf 101166882259080) (lf 101166882259080)) (node (lf 12544308434414017740820) (lf 1103490771497566246) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3473693) (lf 107764488405060) (lf 3473693) (lf 3473693))) (node (node (lf 7527046286980976582794) (lf 1035913683316555804) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132504104607889) (lf 1026943867054456916) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510338081) (lf 138002266128458) (lf 6510338081) (lf 6510338081)) (lf 3359067)) (node (node (lf 98966516703378) (lf 900825490670551092) (lf 98966516703378) (lf 98966516703378)) (node (lf 125907571876035) (lf 1130494775062216712) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282160193960349040712) (lf 7305604284502109274124) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 9060565003)) (node (node (lf 123705863954589) (lf 981894682412531784) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410282221763) (lf 137999045279770) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 972874286602321968) (lf 1859763) (lf 1859763)) (lf 131953878720624))) (node (node (node (lf 10000343173) (lf 774704904928591900) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 8486484168583169130568) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287332425) (lf 1130525563669954602) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 972885278631592004) (lf 3244331) (lf 3244331))) (node (node (lf 1433759) (lf 102266124976172) (lf 1433759) (lf 1433759)) (node (lf 1387172460461588500) (lf 1008926170412744794) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181459491) (lf 882787999464062984) (lf 7181459491) (lf 7181459491)) (lf 3359079)) (node (node (lf 1269787) (lf 900818888634728500) (lf 1269787) (lf 1269787)) (node (lf 113812943986883) (lf 134699302060040) (lf 113812943986883) (lf 113812943986883)) (node (lf 1957999) (lf 8781415867995595816972) (lf 1957999) (lf 1957999)) (lf 1116978477548142603)) (node (node (lf 6644129827) (lf 1117012566838542426) (lf 6644129827) (lf 6644129827)) (node (lf 129756131049668) (lf 134704671146072) (lf 129756131049668) (lf 129756131049668)) (node (lf 206716307144792) (lf 130851950936168) (lf 206716307144792) (lf 206716307144792)) (lf 136352327729163))) (node (node (node (lf 1368199) (lf 1008908581582143516) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 1117002666804592712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232909905947) (lf 1103512762401538096) (lf 52232909905947) (lf 52232909905947)) (lf 3506485)) (node (node (lf 10805715085) (lf 918828889097732140) (lf 10805715085) (lf 10805715085)) (node (lf 137451504287898) (lf 9150612004428334268512) (lf 137451504287898) (lf 137451504287898)) (node (lf 1099004218327990436) (lf 7969876220142187741192) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457393)) (node (node (lf 8043492070650799079562) (lf 1080962874132299828) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4899528713) (lf 1103489670241091596) (lf 4899528713) (lf 4899528713)) (node (lf 131407076245678) (lf 82473305047060) (lf 131407076245678) (lf 131407076245678)) (lf 105565196967988)) (node (node (lf 10773132750418740527108) (lf 1117002671636545608) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893198023) (lf 137999044902938) (lf 13893198023) (lf 13893198023)) (node (lf 3260675) (lf 765702103586127908) (lf 3260675) (lf 3260675)) (lf 123151745449991)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123152416636939) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 1117012567241195610) (lf 11208532105) (lf 11208532105)) (node (lf 6107603027) (lf 1103490771363348516) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 972878685991010346) (lf 3211535) (lf 3211535))) (node (node (lf 80999653353768227677749252) (lf 1116978477548601372) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460911) (lf 8855464088253328293964) (lf 12953460911) (lf 12953460911)) (node (lf 778331) (lf 134703328591940) (lf 778331) (lf 778331)) (lf 3375445)) (node (node (lf 1220629) (lf 9150620983040286703660) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 1103458883646619656) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 7969660049559096819724) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441021)) (node (node (lf 10805829787) (lf 1080962874132480052) (lf 10805829787) (lf 10805829787)) (node (lf 118760746287240) (lf 1103489670777962516) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056437) (lf 101165808402464) (lf 2056437) (lf 2056437)) (lf 12886425611))) (node (node (node (lf 7158066364012550996100) (lf 1117019159478976523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966025822218) (lf 8043699260418551283784) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 1540282755513466950) (lf 1130525563401519142) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3244321) (lf 1071965575314260038) (lf 3244321) (lf 3244321))) (node (node (lf 1216014781417340934) (lf 9150666010240467468316) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 3557187603) (lf 1117015860944044116) (lf 3557187603) (lf 3557187603)) (node (lf 15101313240) (lf 134705073422430) (lf 15101313240) (lf 15101313240)) (lf 3490139)) (node (node (lf 86871553228934) (lf 1008911881727639604) (lf 86871553228934) (lf 86871553228934)) (node (lf 125907571875973) (lf 1130500272620437512) (lf 125907571875973) (lf 125907571875973)) (node (lf 58830516477995) (lf 6272631652368769122316) (lf 58830516477995) (lf 58830516477995)) (lf 102265051504668)) (node (node (lf 123708011454621) (lf 1035940076964331596) (lf 123708011454621) (lf 123708011454621)) (node (lf 981897982156300426) (lf 137999716368420) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 991349) (lf 122058139943006) (lf 991349) (lf 991349)) (lf 112163072041036))) (node (node (node (lf 11074117765) (lf 7527082315773431414812) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458380) (lf 8486511190180933402696) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5973385289) (lf 134702523875376) (lf 5973385289) (lf 5973385289)) (node (lf 3506477) (lf 8191327255104513048646) (lf 3506477) (lf 3506477))) (node (node (lf 1187857) (lf 105564659859500) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319140) (lf 1026940568922259546) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15504007363) (lf 82472499740680) (lf 15504007363) (lf 15504007363)) (lf 3178857)) (node (node (lf 1270064574820999178) (lf 8043699249423435006004) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 927851487757353094) (lf 134700241879052) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584211047) (lf 972878683977744396) (lf 7584211047) (lf 7584211047)) (lf 900814488306286603)) (node (node (lf 15235063971) (lf 1080989267377651812) (lf 15235063971) (lf 15235063971)) (node (lf 129756131000460) (lf 138004682424430) (lf 129756131000460) (lf 129756131000460)) (node (lf 2056411) (lf 7305676349792728727578) (lf 2056411) (lf 2056411)) (lf 109960223342664))) (node (node (node (lf 9731907717) (lf 105563585937436) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693858444) (lf 1026932871938080844) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558297154224275482) (lf 138001998348358) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 11879587985) (lf 1008900880974118956) (lf 11879587985) (lf 11879587985)) (node (lf 12953518256) (lf 9150666047623862812768) (lf 12953518256) (lf 12953518256)) (node (lf 61029942616103) (lf 891787499989942280) (lf 61029942616103) (lf 61029942616103)) (lf 3424627)) (node (node (lf 1286173) (lf 8486484157588052852788) (lf 1286173) (lf 1286173)) (node (lf 5973286981) (lf 1130514566540247052) (lf 5973286981) (lf 5973286981)) (node (lf 7584210993) (lf 6493992585651732906004) (lf 7584210993) (lf 7584210993)) (lf 918833285130780683)) (node (node (lf 15369281699) (lf 1026932878112227404) (lf 15369281699) (lf 15369281699)) (node (lf 16040714439) (lf 1130496975696117792) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 882795693897973796) (lf 3449251) (lf 3449251)) (lf 125351037141003)))) (node (node (node (node (lf 1335429) (lf 1035953267681312868) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 1080987068757049440) (lf 12416589989) (lf 12416589989)) (node (lf 14698569923) (lf 1130525563267301412) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 8191327239711350259754) (lf 3326223) (lf 3326223))) (node (node (lf 112711552868493) (lf 8412724189696705167388) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 1117004865827848268) (lf 11879686289) (lf 11879686289)) (node (lf 123160269373646) (lf 1130525565549002822) (lf 123160269373646) (lf 123160269373646)) (lf 3490133)) (node (node (lf 3557007381) (lf 918836590645182516) (lf 3557007381) (lf 3557007381)) (node (lf 46734412161093) (lf 134700241846280) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 738672811656380428) (lf 57731273498697) (lf 57731273498697)) (lf 3359103)) (node (node (lf 14966579355) (lf 112163072458828) (lf 14966579355) (lf 14966579355)) (node (lf 58829979639883) (lf 1103500665894404116) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 765702106673135652) (lf 2056439) (lf 2056439)) (lf 119859250815066))) (node (node (node (lf 2483101701) (lf 1117024658043895920) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649251) (lf 9150503904843137646664) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510288981) (lf 1130534359494672422) (lf 6510288981) (lf 6510288981)) (node (lf 3227941) (lf 1071975470918910040) (lf 3227941) (lf 3227941))) (node (node (lf 1433745) (lf 8412526040109193527340) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 1117018059967332436) (lf 12550824099) (lf 12550824099)) (node (lf 15101264032) (lf 134706147213416) (lf 15101264032) (lf 15101264032)) (lf 3490145)) (node (node (lf 2214764553) (lf 1080969475765698612) (lf 2214764553) (lf 2214764553)) (node (lf 8412634141899923931268) (lf 1103490769484300296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630361895557480490) (lf 828753600296828940) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85771235786780)) (node (node (lf 1008911880453079196) (lf 125356808634452) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5167996997) (lf 134701986791472) (lf 5167996997) (lf 5167996997)) (node (lf 2040053) (lf 107762206703684) (lf 2040053) (lf 2040053)) (lf 125357211574372))) (node (node (node (lf 13221798021) (lf 8412526031313100505116) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 8486529204579442917448) (lf 97318390292621) (lf 97318390292621)) (node (lf 136904298930377) (lf 1130512369932877872) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244337) (lf 1071965570348154950) (lf 3244337) (lf 3244337))) (node (node (lf 139277) (lf 8043681230626878980140) (lf 139277) (lf 139277)) (node (lf 417831) (lf 8855473103149164445786) (lf 417831) (lf 417831)) (node (lf 57731139018789) (lf 828753600028393480) (lf 57731139018789) (lf 57731139018789)) (lf 3359083)) (node (node (lf 120407194837147) (lf 918833287144243252) (lf 120407194837147) (lf 120407194837147)) (node (lf 1035941177349128326) (lf 1130491476795719692) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960527) (lf 7453376395475658784780) (lf 7449960527) (lf 7449960527)) (lf 1008900880973791243)) (node (node (lf 12013887651) (lf 136351925076074) (lf 12013887651) (lf 12013887651)) (node (lf 778319) (lf 1130496975293464602) (lf 778319) (lf 778319)) (node (lf 2007277) (lf 6272631663363885400096) (lf 2007277) (lf 2007277)) (lf 1008918475777507404))) (node (node (node (lf 1138699) (lf 1080969474155085852) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 1117004865827668044) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066955) (lf 138003206307928) (lf 122610245066955) (lf 122610245066955)) (lf 3227975)) (node (node (lf 3422773267) (lf 1080958476085788716) (lf 3422773267) (lf 3422773267)) (node (lf 1597507) (lf 1080989262411546724) (lf 1597507) (lf 1597507)) (node (lf 13208364209916567371846) (lf 999873891047030792) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3375481)) (node (node (lf 1279039888305635340) (lf 8412724202890844700724) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729259970569) (lf 137998105378828) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175186156) (lf 6494019607249497178132) (lf 16175186156) (lf 16175186156)) (lf 981883680853491723)) (node (node (lf 15369347237) (lf 119859653066836) (lf 15369347237) (lf 15369347237)) (node (lf 6510190665) (lf 1130514567882424352) (lf 6510190665) (lf 6510190665)) (node (lf 3178761) (lf 882806693175001126) (lf 3178761) (lf 3178761)) (lf 131948912214027))))) (node (node (node (node (node (lf 286725) (lf 1035947767908483083) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 131954281152596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12396644405983100600336) (lf 1130494776941264932) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3326217) (lf 101166210678822) (lf 3326217) (lf 3326217))) (node (node (lf 1155211) (lf 918820093004709916) (lf 1155211) (lf 1155211)) (node (lf 167129056116752) (lf 9150566957436944203852) (lf 167129056116752) (lf 167129056116752)) (node (lf 1126021967331803290) (lf 134706147819630) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3457357)) (node (node (lf 14161191059) (lf 8855419034664868462636) (lf 14161191059) (lf 14161191059)) (node (lf 13356277955) (lf 1117024657037197418) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 6124985642184786214924) (lf 135805726941351) (lf 135805726941351)) (lf 3506553)) (node (node (lf 86322065875085) (lf 8486529193584326639668) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 1103472078591655956) (lf 119310502125765) (lf 119310502125765)) (node (lf 958563) (lf 1071957876316946452) (lf 958563) (lf 958563)) (lf 1026919677798285323))) (node (node (node (lf 1597575) (lf 1117018060974129252) (lf 1597575) (lf 1597575)) (node (lf 96768164659336) (lf 126456722964582) (lf 96768164659336) (lf 96768164659336)) (node (lf 12544308436063486623812) (lf 1130500274633703462) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244315) (lf 8781623053369664536624) (lf 3244315) (lf 3244315))) (node (node (lf 6346382602072256233604) (lf 1026906484061798428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 119853881704532) (lf 12953460881) (lf 12953460881)) (node (lf 122610177917086) (lf 999910175803162698) (lf 122610177917086) (lf 122610177917086)) (lf 3473751)) (node (node (lf 99516339626117) (lf 102266661847092) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926090784102505085681668) (lf 1103472077786349576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 972859992280072204) (lf 62129454227529) (lf 62129454227529)) (lf 3506559)) (node (node (lf 6509830161) (lf 12886425706) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 137998642249748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056403) (lf 91269532287014) (lf 2056403) (lf 2056403)) (lf 12483117067))) (node (node (node (lf 4630683653) (lf 8264916049926136627228) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 1080973869248577608) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 794713) (lf 1103490771766001706) (lf 794713) (lf 794713)) (node (lf 3326247) (lf 7969903274725300846660) (lf 3326247) (lf 3326247))) (node (node (lf 1302663) (lf 900822191598796844) (lf 1302663) (lf 1302663)) (node (lf 1387172460461703204) (lf 1117024657037197396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6778806307) (lf 8191020976244990836744) (lf 6778806307) (lf 6778806307)) (lf 3457381)) (node (node (lf 153937533632520) (lf 8265042163909842763828) (lf 153937533632520) (lf 153937533632520)) (node (lf 6912811079) (lf 1130522262853320712) (lf 6912811079) (lf 6912811079)) (node (lf 15906676909) (lf 7453250294686092181516) (lf 15906676909) (lf 15906676909)) (lf 85770967531548)) (node (node (lf 2885984291) (lf 1035947773545726042) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 134703463186502) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 999917874599149656) (lf 2039929) (lf 2039929)) (lf 131954281341040))) (node (node (node (lf 581639) (lf 105565599793180) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 8855473093253559795784) (lf 130304007577765) (lf 130304007577765)) (node (lf 136354476007624) (lf 1130525564072607792) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391797) (lf 1071975465952804952) (lf 3391797) (lf 3391797))) (node (node (lf 270353) (lf 8265060173910305767468) (lf 270353) (lf 270353)) (node (lf 16711688377) (lf 8486529217773582450784) (lf 16711688377) (lf 16711688377)) (node (lf 130307497435301) (lf 101164197412872) (lf 130307497435301) (lf 130307497435301)) (lf 3539307)) (node (node (lf 120409073901723) (lf 1026919677798547508) (lf 120409073901723) (lf 120409073901723)) (node (lf 40136939708425) (lf 1130496974353940492) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317645164718) (lf 747680011448008724) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116987274648551468)) (node (node (lf 29140078338053) (lf 1008916280579457096) (lf 29140078338053) (lf 29140078338053)) (node (lf 6375989319) (lf 1103492969715548186) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 7305676355290286866468) (lf 3187075) (lf 3187075)) (lf 1117004866834595916)))) (node (node (node (node (lf 286739) (lf 1026943867054456843) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 1035947773948379226) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716473472743178256) (lf 134702523777060) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 3293453) (lf 8781623047872106397734) (lf 3293453) (lf 3293453))) (node (node (lf 1155085) (lf 1035913683047972892) (lf 1155085) (lf 1155085)) (node (lf 1369155862660481040) (lf 9150593979034708475980) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6510338139) (lf 1130514570298343492) (lf 6510338139) (lf 6510338139)) (lf 3211601)) (node (node (lf 12013756563) (lf 8486529189186280128556) (lf 12013756563) (lf 12013756563)) (node (lf 13624729795) (lf 138001997799494) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 7231790286609372577804) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375485)) (node (node (lf 87971467575436) (lf 1035926877456089140) (lf 87971467575436) (lf 87971467575436)) (node (lf 118760746303684) (lf 1103478675661520916) (lf 118760746303684) (lf 118760746303684)) (node (lf 679987) (lf 891794097059708948) (lf 679987) (lf 679987)) (lf 1080962874132037643))) (node (node (node (lf 1335443) (lf 1080990363466727526) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 136352327729258) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486509076) (lf 1130512369261789222) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3490077) (lf 972886383511928902) (lf 3490077) (lf 3490077))) (node (node (lf 7527046286980775231620) (lf 8855473069064303984668) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8855301943827497320592) (lf 1035951066443415636) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288929) (lf 1130534361910591562) (lf 6510288929) (lf 6510288929)) (lf 3391835)) (node (node (lf 98966046916740) (lf 918839889180065844) (lf 98966046916740) (lf 98966046916740)) (node (lf 125907840311491) (lf 1103475376321282056) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196226605860044872) (lf 7453178237092054122508) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 810733703893778460)) (node (node (lf 123708011454623) (lf 109963645894728) (lf 123708011454623) (lf 123708011454623)) (node (lf 120410416439491) (lf 134700913049632) (lf 120410416439491) (lf 120410416439491)) (node (lf 1728691) (lf 107764488781892) (lf 1728691) (lf 1728691)) (lf 136351925075979))) (node (node (node (lf 11074084997) (lf 9150359765465805717532) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 981894677043822664) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769429) (lf 134701583761450) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 8781623064364780814404) (lf 3309867) (lf 3309867))) (node (node (lf 1695903) (lf 918839888643194924) (lf 1695903) (lf 1695903)) (node (lf 101716973740197) (lf 8855446081551400173658) (lf 101716973740197) (lf 101716973740197)) (node (lf 15504023779) (lf 891795198718820360) (lf 15504023779) (lf 15504023779)) (lf 3408231)) (node (node (lf 50029725442067) (lf 8855337974269622157364) (lf 50029725442067) (lf 50029725442067)) (node (lf 127007083520195) (lf 137997836943368) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929895) (lf 7305703363693911605260) (lf 62129856929895) (lf 62129856929895)) (lf 810742494416699403)) (node (node (lf 11208532131) (lf 1026943872825852000) (lf 11208532131) (lf 11208532131)) (node (lf 112713499443340) (lf 138003608682590) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905708437720) (lf 6272631660065350516762) (lf 136905708437720) (lf 136905708437720)) (lf 109960223162440))) (node (node (node (lf 1630343) (lf 1026922980091658268) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 9150666034429723279432) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232909840411) (lf 1130534360165761072) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)) (node (node (lf 11879456909) (lf 8855355984270085161004) (lf 11879456909) (lf 11879456909)) (node (lf 137451504222362) (lf 9150621011627589025888) (lf 137451504222362) (lf 137451504222362)) (node (lf 1099008066820014244) (lf 8191237149027105013768) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3482023)) (node (node (lf 8043618172539944263818) (lf 1116991671688134708) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 57730333745223) (lf 1130511268005314572) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974385) (lf 828750302298767380) (lf 1974385) (lf 1974385)) (lf 900818890580885556)) (node (node (lf 10773348923200854310916) (lf 112163071623244) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966972619) (lf 1130534358689366042) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163)) (lf 123154362794068)))) (node (node (node (node (lf 1106053) (lf 1117015860944044039) (lf 1106053) (lf 1106053)) (node (lf 12416589991) (lf 1026943873228505184) (lf 12416589991) (lf 12416589991)) (node (lf 745555) (lf 1130512369127571492) (lf 745555) (lf 745555)) (node (lf 3244303) (lf 7453367404769078444074) (lf 3244303) (lf 3244303))) (node (node (lf 81000833945388945089052676) (lf 8412697168098940895260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 9150611993433217990732) (lf 16174686383) (lf 16174686383)) (node (lf 778319) (lf 1130534361507938372) (lf 778319) (lf 778319)) (lf 3391829)) (node (node (lf 3556941843) (lf 1116987273641803820) (lf 3556941843) (lf 3556941843)) (node (lf 15235375299) (lf 1130480481410842632) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473789)) (node (node (lf 10805829783) (lf 1116991671688314932) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 1103490770289606676) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 972865490509299744) (lf 2007267) (lf 2007267)) (lf 12886425739))) (node (node (node (lf 1089541) (lf 131950455947370) (lf 1089541) (lf 1089541)) (node (lf 1342130965958639626) (lf 8265060189303468556360) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 188022797303890) (lf 134701315325990) (lf 188022797303890) (lf 188022797303890)) (node (lf 3277089) (lf 972888582535184458) (lf 3277089) (lf 3277089))) (node (node (lf 1187979) (lf 7527082324569524437036) (lf 1187979) (lf 1187979)) (node (lf 12550840499) (lf 1035953265466703956) (lf 12550840499) (lf 12550840499)) (node (lf 123709958062240) (lf 138003608305758) (lf 123709958062240) (lf 123709958062240)) (lf 3318163)) (node (node (lf 86871553228934) (lf 1026926280237154356) (lf 86871553228934) (lf 86871553228934)) (node (lf 125907840311429) (lf 134702523547656) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 7305649320498383061004) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 900805696441352220)) (node (node (lf 123708011454609) (lf 112162669150284) (lf 123708011454609) (lf 123708011454609)) (node (lf 981896882577490058) (lf 134701315702822) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958565) (lf 12349259880) (lf 958565) (lf 958565)) (lf 12885590023))) (node (node (node (lf 13221601413) (lf 810733700471226396) (lf 13221601413) (lf 13221601413)) (node (lf 1351104630041640972) (lf 1008916274808094792) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8120901717) (lf 138001058758704) (lf 8120901717) (lf 8120901717)) (node (lf 3522861) (lf 972886378143219782) (lf 3522861) (lf 3522861))) (node (node (lf 1140957193) (lf 1116998272247857196) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319124) (lf 8855464095949909688410) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15504007331) (lf 6272586614173472079880) (lf 15504007331) (lf 15504007331)) (lf 3228009)) (node (node (lf 1270064574753816586) (lf 8265060178308352278580) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8486430125394151096454) (lf 137998776762380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 7453367388276404027404) (lf 7584211023) (lf 7584211023)) (lf 918828891043889196)) (node (node (lf 11476983971) (lf 126456320311398) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1130491477735243802) (lf 1695823) (lf 1695823)) (node (lf 2056379) (lf 7453250302382673575962) (lf 2056379) (lf 2056379)) (lf 109958276907019))) (node (node (node (lf 13490004101) (lf 981890282352754716) (lf 13490004101) (lf 13490004101)) (node (lf 11879702699) (lf 1035940071327039564) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224209946) (lf 134703731900490) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178821)) (node (node (lf 792721505079361672) (lf 1026915279752036396) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953518240) (lf 1035953265735155812) (lf 12953518240) (lf 12953518240)) (node (lf 57731273252903) (lf 909801898499457032) (lf 57731273252903) (lf 57731273252903)) (lf 3473779)) (node (node (lf 18143888236565) (lf 981883681927544884) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047028805) (lf 1103503963892465676) (lf 7047028805) (lf 7047028805)) (node (lf 7584161841) (lf 7305649324896429572116) (lf 7584161841) (lf 7584161841)) (lf 98965106884660)) (node (node (lf 125906229436579) (lf 1035940077366984780) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040845519) (lf 1130500274231050272) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 891802893152731172) (lf 3482023) (lf 3482023)) (lf 126450682986507)))) (node (node (node (node (lf 1597573) (lf 1035953265466703883) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 1117015865776078944) (lf 11879620745) (lf 11879620745)) (node (lf 14698569875) (lf 134701181108260) (lf 14698569875) (lf 14698569875)) (node (lf 3408153) (lf 972878686393663536) (lf 3408153) (lf 3408153))) (node (node (lf 95118293049477) (lf 8486511165991677591580) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 9150666036628746534988) (lf 16174686381) (lf 16174686381)) (node (lf 1008928926708908190) (lf 134703462809670) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539285)) (node (node (lf 5704491029) (lf 102266661666868) (lf 5704491029) (lf 5704491029)) (node (lf 55530505183301) (lf 137998776729608) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 765694409420652556) (lf 66528037642343) (lf 66528037642343)) (lf 3383707)) (node (node (lf 14966579351) (lf 12886425684) (lf 14966579351) (lf 14966579351)) (node (lf 58829979607107) (lf 1130522263658627092) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 792723704437407780) (lf 2023651) (lf 2023651)) (lf 123157785698400))) (node (node (node (lf 4630585349) (lf 1117024657037197323) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 981894675970031688) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973385289) (lf 1103478677137915946) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 130854232637544) (lf 3162407) (lf 3162407))) (node (node (lf 1695889) (lf 8486313016404165951532) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 1080990361923141716) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 138004682096744) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 5972959253) (lf 1116998272784728116) (lf 5972959253) (lf 5972959253)) (node (lf 1026930679425286276) (lf 1130512367248523272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177957) (lf 7453232280287582666764) (lf 16175177957) (lf 16175177957)) (lf 981870486713761803)) (node (node (lf 1008911880453079184) (lf 12483117140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5167996941) (lf 138000521674800) (lf 5167996941) (lf 5167996941)) (node (lf 2007269) (lf 972886381230227526) (lf 2007269) (lf 2007269)) (lf 125357211287563))) (node (node (node (lf 7231862348606289805445) (lf 8486313007608072929308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1026930673317609544) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354476007624) (lf 1103492971191943216) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260721) (lf 8191327257303536304202) (lf 3260721) (lf 3260721))) (node (node (lf 2214731785) (lf 900814490588217388) (lf 2214731785) (lf 2214731785)) (node (lf 20804157478) (lf 9150621008329054142554) (lf 20804157478) (lf 20804157478)) (node (lf 13134604255219359170628) (lf 7453250292487068925960) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3391851)) (node (node (lf 102814874558611) (lf 8855355988668131672116) (lf 102814874558611) (lf 102814874558611)) (node (lf 1646665) (lf 1103472078054785036) (lf 1646665) (lf 1646665)) (node (lf 132507192058063) (lf 8191264172823892541452) (lf 132507192058063) (lf 132507192058063)) (lf 1026915279751708683)) (node (node (lf 15235113123) (lf 1117024661466447984) (lf 15235113123) (lf 15235113123)) (node (lf 909391) (lf 1130500273828397082) (lf 909391) (lf 909391)) (node (lf 16779215084) (lf 828753601639006240) (lf 16779215084) (lf 16779215084)) (lf 1026932871938015243))) (node (node (node (lf 106507) (lf 8855337961075482624028) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 8265123241897275113548) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066907) (lf 134705074077790) (lf 122610245066907) (lf 122610245066907)) (lf 3293511)) (node (node (lf 5570256915) (lf 1116987273641623596) (lf 5570256915) (lf 5570256915)) (node (lf 4765294659) (lf 1117018059967381604) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 675621317361434636) (lf 131407143526599) (lf 131407143526599)) (lf 3408249)) (node (node (lf 1279038238836817932) (lf 8486511179185817124916) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7047159881) (lf 1130534357749841932) (lf 7047159881) (lf 7047159881)) (node (lf 132507124990128) (lf 7453250299084138692628) (lf 132507124990128) (lf 132507124990128)) (lf 1008905281637974068)) (node (node (lf 12148056197) (lf 123158187999316) (lf 12148056197) (lf 12148056197)) (node (lf 7583932489) (lf 1130525562998865952) (lf 7583932489) (lf 7583932489)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529)) (lf 136348502523988))))))
set_option maxRecDepth 524288 in
private def p30708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a44938ebf134d1e8e2eb87a3134e175c3d287a90baa27242ed82f7052a0aa4153819513b605bc79580d3036a27442488c8107de0f4420089b68f4716542d285db0bae087427589d3134e0b9c17082a913ba249c61089da858f1e8c1638f07177d0b1e7cd82491f3e175c3d485d5134e0b9c17082f913ba249c0ca85b5056605bc79581b5181627440f18e8d1dde0b1a7cdc5d705ea269a3d1cbe117be175c3d482490baa3e6c05e80cd01a21e8c5ec824b04a22f745ac824504fe00745f780a70bc22fac25189a71f4306d417c47a397be3e6c2eb87a90492084c1108b2101c23e845ed80d117be175c3d387a317ba0a0c0e482370c9a192c37d870d0c86196c7a784f11f4b0a342b785629f37175c3d387a90f4609241218bdd04963e6c5ec8b21042603845ed8bed039208dc326864b0df61c34321865b1e9e13c427a828d17de15bc2b24fa38b760b1a7cfc0890bae3e7a7d0c1d104893e7e1228243005e033477b4c2183d21494610445b88b63a3e74785d89f3b06547954f9b844608845ef824b17b13c1e0cd8f069f3302242ea85d70206061c0b84f2f81da3cba7cbcbdd0a662fa2748ce9116413e562ed83f71f2716142b44f918b4a16747c7c5130ad93e361f383e31f053e2e0758f609dfb02ec0608efc9ef715942b6856f07ae0a2a605cc0b1ef62d9a7c4c5d518963b046244f878df6190a605c251049a302a300c6fb0c013e162998c309f0730c47608c2e9f0303a405a4f7f81ca03845924a27944e15545144f7d8c963ce41444f7b84962d827bcc04d1d5d3dde61884fb19313dd6386860a9ee717545ed8be909f63b045f24e858b22176474286f09e27164478986c09ee33aa42704f6f80aa029a7b6c08300ca07247a782330c821c343254f6b80ca3d3a7b4c3f31e853d9e309870b0c113d9602b80aa9ec7036c12882889ec3021c02580a69e6b175c2a889d68cf7012c02681908bcf00e42f78073041217f400985e70cf60d2a340c3e507d2326230ec6810be302d42f8861c8bdf18fc32285e70bde17f433f8f349ebf185c05a45eb816a184c30b85e70bd617f433e8f359e6a01ca7aec0b50696185c7adc6fb0cf93d6612f82429eaf191435b867e9eab01940338c2e9ea708247a8c1c3048d3d3e0e482089e9b01ac09d4f4b805e091a7a4cf2b17ed3d1e2ea83e507d231847608c5c9e8b034c01481369e0f02247834f438baa129a7a0cec119393cfe5f28ec117d10a2e14580b49e7b02541438f3b8c163ce6386865a945328b42ac8a289e6f176c2bf428b8c360a2c330c5ef0cc13cd6004834a9e6714cc5e54f318102020c5ee4f2f810e062477e4b89810e05d40bb80a700a62e22314c6e90c513cb62eb81d7048d3c5678a863e9e57061478d4f298e1a1892793c3ef094d3c96385867a9e470f6c03380b50c26179c3468f21891e101a78fc0b51e3b189438686149e37175c2ea8f19811205ba77fceff02f2021c5bf4f17820204d278ac70b0bf93c4e38f86f09e2303442534ea3811a3a8a787c5ef0c893c3626185370bf717ec36e4f0b8e421b7e38986de9e13191405a85ef0c353c1e2eb85d5021205ca782c287016a3c0e32c870b0c253c062ea80e9050e19642f38613016a0f641ed86ec9dff05d40bb817917562dfc77ec053014d3bee2ea83e707c61bb66528ec1195d17de2fb86ec9df3080475f4ef78bae175477ac08902e5076e1f984a683b307640ed85b08ba316f417385d08b9b10a434e85cd0bf317e43834ef380f20e42778c1a509613a2e37f85f38be61c447454eef8dfe199e38986669ddb0d1c21a4eeb81a2129238ec71d0bf717ec387c70f0bb13ba677186b89dcf16f42e846998b7217d634c85f50e2b1c542ec4ee5882e11d2753c2c90cd3176475386689dc717cc38885d89dc3104c76646f58dea1642315c62b1dbf1c0c34c4edd8d2a1ab638f86ac9db71ab438f86fc8b9f16f42e74ed9836a12f276bc5910d621c0c37a4ed58d2a1a8638f86a09da7175c17682ef057a0902768c62b055b1c0c3344299855a0a6406944d9805e00c426c4ecf83be09fc1204ecd888e10da765c5a50b2e177a764c27d04813b1e19380150cee1c2c2f24ec58b7210fc20984269d87006c018833a83a7074c0e882f09d270c3c7494ec1811a0fb418783b89d7f170417082d49d7b3acc1b58cf29d77001c000820905123ae631f8eb78e161962178c5d705e13ad605f80cf03753ace1bf836919e93ac603783549d5f01a4078807a9d5b0adc16a4eab818a032c01a4ea98bb21b14753c7030e2907560e981d50b613a9603783ed06a93a8e1f783b89d4301bc2e785c306b93a7e2be858504f60fdc069449f8332127a205c3d908153a760788069071a01ea0e0c101025506f60e080bb0379174e22e85d29d3716f42e94e9981ea0aba74bc70b0d193a5613d856a9d2702341f683b09d232d0c2378b4a8943170410084ee893b1284067849c83ef08140fb80349d1f1c442f986ff0b993a3622d85cc9d1716d42ec4e89873611cc743c5d90d5a3a1638f870e9d070e6c29d4e818b6a172c27086ff0d871c4c3614e7f8b4e166473ec5490bbd39ee1cd84789cf31bf473bc71f0e3939d62da844b0b9939ce088816c9ce311142208ab29cdf16d42e645538aa602d2736c1d704fa083a735c48f082e11ca2e4c5b50b9139a61ff8403151d) (ReplayFast.packedGroup 6 0x308406780cd0ad2154c7da855118a6092c7e64f8d8bc23e327f8c60f03460be42eb89a88d031a0465283e1195d3fbe30980b49f1b31347a8c19f17751c4e00380728c1f176c2c245538c1e065c7a88bf301be23345ed808100c6154c61a8f8d016a184c385868d019e033438985690ade30e47ccc4ad070610327a8c0cf019a1c4c2b684f10c1e065c2a988cd00c63e645f58bff0102037c7a88fed819e03342b685d50b4a16742898ec107b232a27a8c0b50c2e1bec32180cd0182175c30d8f4f1ea13e6606780cd0e2615b4278860f032e233406080630baa175c7cc8bd701be3cfc7f382470066070c1dc861b010a2fa27f3cf3117ba3f960e4861a9e7f17541f183e71e7d3e6606780cd0e2615b4278860f032e018c2ea80811fce3f94071861b07c60f9c7cc4fe5819a03042eb81c303923f927f3c081019e0334389856d09e2030403185a50b3a175c06f8513068a3f9c0e1800f0392091c7c483e308de02d430a870d0c4a055a7f3c3dd0c353c0e05a8f0305193f5e1b6840c9f970a7c121471381c6183c0cb8553119a033406080630bae1c4c61e8bef180a32ec77d8081016a184c38585fd0c723f2c62982470486070c0e88249184600f430d807303de147465f4fcb919a2fbc04080631df602d430a870d0c96189406780bb018217540e4823104923bfc0aa846f195e3b041da83b9194a0eec1848c9706ce3c8a389c0e30aa617542f08c350e260f941f48f419e8232a2389c713189a07244668beb0102033c06080630baa02d430a86170e1a1bec325867d046e14cc6548ec10772327417e830909f63f1e7e58c928e2723345f58081019e033406380c100c617542eb82470066070c0e883b9183a32a401e83e50c3602d427884fb0c26327438585fd0e253c2616e8e848c8b17542eb86449d7314cc4e4464597fa14cc23789c88c373c24104460f8aa62f3c7e38bb90c1e23345d68081019e03340318eb917aa15b427882090c8a1adc30d80e301693ae62a985e1179d156e5ea85d50b4a16742eb823713ae192c28b870d1d8218545e583e50169154e0cf8bb90c1e23345d6808103322ec406f80cf019a018c2ea8553041213c42ad856d177e2f5427d8bc91d822f2c1f280b50c261854385870d0c12192c7eb8bbb0a6608da2adc60f119a2eb40408bb101be018c14282f918423ae45ea855b1fcd183e06680c10bae070c0e482471775154e031819f119a2eb40cc8bb101be020406780cd0c8a18fc35b870b0c3619643078bbf05f20a34610856f0aa615a45ea460f833e06645d880df119a2eb40408bb900c6191435b861b016a190c37d864d0c1e033c06685d50b4a16747eb8bbb039208dc2ae8bd50ada144c7608fec9faf23340cf8bad010206645d880df019a03042eb82431f7609247eb8b569fdb0f645e54feb8bc2314a7f4c5d507ca0fa47cc4fe780c6038405a86130c2e1c2c37d86590c860a34104856f0a9e13c45134eb9819e03342b6856909e215bc1048eb905193f961238bf48e270d5c1af80728de71c4c37985909fc707247f0c24904613f7e2ea85d713413f762f08c349fb7180432e4355860e0d527ecc4a909393f5e01c817901293f562b68c6e9fa7033c06683e107ca327465d8fd18a1215b27e7c53319513e362ea8f8c9f9b308c1098c889f970d9c1a54fc9895a10327a8cf5118993e6e1f58efa9f332ff47608bfa919b065478380630bae2ec406f8f9905f22efc3ca8f07033a2f3c7e380cd016a184c3858659051a15bc4664f999e0e06745e78fc7032a2ec406f80cf019a030403185d50bae3f2405a86130e1618247cc8b5700723e6c5c1810302e205d404b83bb076a0efc5e54f999e0e06545d88f99027a2e0a7e4c08300fe2eec7dd8b569f8f17541f183e717963f167608bc89f8704047df4fc184f615b27d8c1d11f613efe035819f026d3ef61dc8c608cf31bec33c4fbb810e175c12e82429f733d9c05a4fb78e1a185405a4f1d816a3c740a84e97816a103474b86129f6b022c75b4fb3865a07da7d8c5d70116096c1224faf882e3eb624784749f57020c11845cb8b6a172a7d4c277048d3ade2eb8eb69f4f0f7405a4f9b827a2ec27b7c6930ce61842327c64f0d6e183a132c08701de09947b74eb783ae09f412349d3823a048444848cd9e0e033c0ce85690f4b2f3c2f08bd48f47172c388c5d90dfe1c4c38845cd8b6a105422b85cc8bf317e434e47018e421abe38986ae8d2f1c0c38046498d521afc39342c78e261a5a0b7c2c70f4605bc32447638bb63e4a0b7c7630baa16942ce85db0bae233461082f505f20b9c0ca817302de3cac01781b504e209d4123821303fa034413f850f094617542eb89c913ba27444e989d70922146c65b4649858e23343d18bdf0bb6308417a87a517ba3cc47d3826f17b608840e48b21046603843248eb7050d1e963d187a504fe2fbc5ef85db0bae1604796c57513b51e963d182c71e5a2f6c61087a51f360be2796c7631e5a3e9e2ed88cd04de084c5f048cd8bae23323d2c2c70f461d8c61082f505ce1e923b1c5db0116021c13887629f37065c5d64f6d97de3bbe2f08bea8f4b1e8c16385db0bae23343d289dd175a04d4017824717ba09bc7b681fd17da146c4e94c218bae269a3d1c2c70bae233414d89a6858f0b1c2ca85a90b4a176c2eb87a317c208745ec84eb13a6)) (q (ReplayFast.packedGroup 6 0x2e22132c0e304c9154e7e98cae84cb154c46680cf019a17542ca826517ca3b047e88ffc84cb165446685531f6a3cc406780cd00c609942ab819703323e6c05a86150e1a1894325868517923f442ea8bc91d8231d47cc8bd48aaf099446685531f6a3cc403185d50c8a067c7c6855717563b040aa86250e1a185477e80b48aaf3e3413285950baa175c2ab89c90aba2d722abcf511f1a154c2ca8645033e09942ab88cd1f6a3cc405d80630baa02d430a870d0c4a192c3428eff16de3b047cccbcb073e0e9a7a8cf510c893e3606680cf0aa619147e88baa8c8b19142a985570b2a3e6c13288cd1f6a3cc403180b50c2a1c3432586251e62055405d8c751dfe17542eb8b6f13923b042f08fce9dff301477f824902ae003c1184c759fd63132322c5530b2a3e6c4668fb51e62018c2f88f8c84cb16542ab88cd0aa63ed479880630baa09940cc8b611f3602d430a870d0c96191463a8ec11f323f347e9c5e119513f36299846f08e208dc5898fcc9f8f2f3c2378bca9f3332ec23786ec98eb085c63a4645919a154c7da8f31019a033c2ca826500c606647cd80b50c261c2c34680c10baa15a47e8856f194232741c1846f0812191464c42658aa6033c06685d51f32067c1328bab1d823f4477ecbd507ca2f2a5d5c19f1f8d09961328f99033e165446685531f6a3cc406780cd00c6175405a86150e1a18943258bc91d823f447a88151001e08dc5cccf3317a909967cc819f04ca3f4c2ca83df16bb0f6437642659f32067c7e981750b2a155c46685531f6a3cc405d80c100c6175405a86150e1a189432586851fc22dbc7608265180a2ff41cf8533074608d41dd8093049202b45ae426582ea067c2ab88cd0aa63ed4798817702f22e0c5ab826517552dbe0ba8bfb02ee05e45cc8b7304ca3bf45b78c169fc3154c7da8bba9fa716542a980cf019a3f445e44fc78b2a2f227ccc5530b2a3e6c7da8b61119a3cc403185d5016a3f1c30986150e161c3434686250c963e340a8800f046e3e6464e8cbb1d823f3a7ccc5951f313e6e06780cd0baa3f847cd8c9d1fa63fc27f0cfd107ba32727e3c1750aa63ed42ca8b61119a3cc403185d5016a184c30a870b0e1a1a343258f8d1f32327465d8bff1d8205dc0bc8ca917462de42998efd049208d27ccc46f0bc21bb62ea86ec9f1b16542a980cf019a15a47e8856f193a2fec7cc8ca096c33e242378c4c8b2b3fcc7e388cd0aa63ed47988063016a2d842ca819703321e92642c0cf017603042ea85db014e02b400f805707720f325fcc06317e302d45c4c6130e1617f40394b619f8e233406780c10baa3ff41dc8ff506122f8a2cac5531f6a3f1c2ca8f8d18a516562ca88cd0aa63ed47988ff300c602d430a870d0c9618942ab8151001e08c41248b608c8b0eec1da45958b2a12e40cf8645176205dc5c146458b2a12e40cf85531f6a23347988ff300c602d430a870d0c96155c5c4864502ea2eaa2cac5d5093a16525d5cbbb16ae2ed477e8b6f838e3f82322c17917ea2fc40e3824f046116562ab8fc7119a2e240ba81a10c8a05dc0bc8595175617845d145958aae154c2ca85a902022dbc094821705a92dbe2a98fb51fe62334798805b00a63fdc5b746458aa63ed47e38ff3119a3cc406780c10baa30145fa8bff1fee19145fc830907712e26108855296c32d841b9821719092d8646685531f6a3cc47f98063016a185438686250c261c2c2fe8557017608440398005007200f40a88bf117122d827fbc0631fed3ffe031803700e53ff62a98fb5119a3fee0b78f9717dd0e9e29983a69ff317846574f518aa63ed47a84ff7816a3fd6309870b0bfa018c01f836700e53fce7e383e907ce32ec0cf8bd49f8f0f6c06780cd0ad215bc2b684f10aa623347da8f310182018c2ea8fc706da02d42f8861708121bec1dd867d076a0d2c1818cac9f8f033c066856d09e223342a98fb50182018c2ea83731f8e3fcc1a582fd06060ee45e5819717f93fce798861c9f8f018c06785531f6a233479880cd0ada13c41b985f10ad215bc7f9840d0952187403185d506960c0c24e8fc69fe7018c06785531f6a233479880cd06e617c42b4856f1f9117c62f886929fab12b474b4fbd8e161a347ec840c961b180434845578aae033c06685db161a3d1c7c98c6e961b154c7da8557188223345ef8b0d1e62033c06680630baa175c05a86150e1a192c7de8c5d1d8231847e88c6f0a66272411b84711f9b07340e58e84873f00440098157073e08da7dec8cd0aa63ed4798855700c602d430b86fb0cfa033c06085d518d60dcc7e6834b05fa0c0c7de4fcd819e033427884f31fa9155e06780cd0bb63e4c2ab4efb86e617ae03185ea8aaf154c7da8557119a3cc403185d71df63fcc05a8fcd0c2e2fd417c86fb134e19f42998ff49fe70f947f94fcd8332155c2a98fb51df623347988063016a184c38586590bc2313464082131fee307277dc8cd0aa63ed47988063180a314c0cc8cbb1df602d4309870b0cb23f347fbc24b050d3fd67f980cf0182018c2ea85e10ab23f1c0cc8bfd1d820ee45fd82fd06120d2c1b38bf89f8f033c06080630baa32a476083b9193a0bf41848fc69fe717547f483eb07d206647a04ff19d8232a22abc60f0aa6033c066856903460be47f88ff31f6a233479880631e0223342a98fb51e62018c2ab8f049fe7) (ReplayFast.packedGroup 6 0x15bc206838319412c260318b5c87470fcc1fb8ca4846b18e40408063016a185438686250c961a1460b81cb06da020403180b50c2e1bec33e86130e1617f40e68b1118390736031800900e5072e04085d708e20e7c29983a3046e1ea411a83bb001e071c0e681cb049205440ba80931d0a2c245858055015d3c867bb8fe4982f053c2ed8f21182e3d0c65783f71eb30a047c94c178c72020403180b50c2e1bec3218c1718623d3c27b8cac9e43020403180b50c261c2c346814f04ca175479082791e8632bc1fb8569094615bc2548fd69e8718e40408063016a1854386864b0c261c2c34685fd029e09942ea85d706da2e341dd839b077e3ffc3d48235094e092405f83f701562dfa790c345029e16942ce8c17195e0fdc788c27b1f1d305e31c808100c602d430a870d0c96184c385868d029e09942ea8b8d073608dc25381c907ee30f25c6c5d506da3f642034639829e18e42ea82651e4d18e60a782651f763fc47ac814f0102099403185d5016a185c37d867d0c723ed46258b8d1fe9301e1328f42971b3ed47908c188c733d640a782650baa3fcc5c68639119b076c64c4639829e020446684710c71233613285d503b630ba31cc063016a09942ea8f11011609942ea85d70486091c12481c303a2076c30b86fb0c86184c385863900c62c3c60b803d03da082415988cc971b022c0408063016a185c37d864304ca175c1a28b8d18623ddc10481c3048e2f2c064813a971b020403180b504ca17541818ffd1e22022c30a870d0bd2184c38586390102018c2eb8243048e092400e802f03860744603803d002a07b407d82c3025e2e327fec08b00c609942ea85d709f6129c06882471fef070c30d4ff38102018c05a86170df619f413285d5189630947f98ff583b631227f9c4fb18313d660a78fbb04ca3d647f8cf690d013d66629808104ca018c2ea80b50c261c2c2fe8f5903b632927acc36d0116099403185d50bae01cc01c803d094e2dfc61180d11eb13fae629808b04ca175c13b8247004a00bc7f0c13517a93f3e2ed8fcd84fe3e4a7a9c0630bae30bc624808b04fe3d4a7ddc5d504ca11b22f5c5d508db0fdc253414f88da12540a78eb70bd53e6e27d861a9d6f038c0408eb69f33176c2eb85750b023e362ac89da9d6f17547608f8d197632741f48063016a184c38586170df619f430a870d0c961a3475b8c1d09e632da75bc08d0baa0bf400983b7046e0eec2a884088bd711b424a8cbb0baa053c7608c9d07d202340408c4d1d6e30d427d80e31f1a175476085eb19393e362ea8ec106da32720a7c0e3029d275e27989d69e1330d465d85a50b3a175c64e8517192713ec4eb4b1384ee3eea0a7c495195211b424a8cbb07ca020403180b50c2a1c34325814f1f6a3f34626414f88da125465d83e50102018c05a86150e1a192c61a814f189a14cc0e48236829f125461a846d19760f940408063016a11c40a78c6707330e642b98cb689f314c4742439981162c4c2eb828b049209140e1861b09f23c220a7c08b0c2a1c342f486130e16182424a808100c6175c13b8fbb0486091c5bc8249038600e464980950732053c00a4f658aee32fa7a8c0ef07a93c8e27b8cbe9e4313cc6284c9380720262588c4f31959233627c8e8488db175423688cd011a3b041f883b9193a0c24649803f06ce2c425f8c6010c992c46040806301c60f6c5f848cd88da32a42388b130102018c07183d9119a0a0413f8c35189a072405a86150e1a192c11b85351e11233623688cd162231342368eff195130661ec80630606306277fc56d09e20f64071808100c602d430a86170e1a1bec312864b0cfa190c1cf8c1d193a3f447a78c34983b018c60cc36d06952c462b482650bb6175c0458243048e009406982a50b0923362368ca908da0fd464e836d060602fc06283d901c602040318557189a02d430986150c2e1c2c38686fb0d1a192c33e834b09e215942b7840907760e6c1de83bf046a324c5bc82491ec9155e03185d7048e07442ab8c1c8c8b038406b8b6a8b2b03841f384f71df511b62ca828101a2030c236846f010217544668b111d820ed41dc83bb0612306427885630ade020403180e307ba191405a8c8d0c260de43858efd8d1a102260cc08100c6038c1ee86451fca30ba588c063162230c407183dd039202d430d86150e1a192c11b84c91e1123362ca827f08de23322cac2650baa176c2ca808d07e20ed41dc8027183116562ca8fc68e270934462459580d609942ea85db0b2a1c4c04683f1076a0ee460cc0d3061230641ea471388de020403180e307ba02d430986170e161bec34686430e2615a42b6856f09e22dbc64c8fd11e9e30c25b7c3dd01c60db4247840c8e27020423780e300c60f7405a86150e1a192c31286130e161a342fe806b04ca031405f83f519320db4389823116de054407c81368e27018c3894b6f82ea176c1248b6f014e02b402b83cc96df0f745ba80931e41165623780810b2a2e24466c8cd1f1116562eb8c4b07ba022c75b82470b2a070c5b74c1981de1d8a5d5c0ef0b092e262eb808b04fe091c01985d507e20ee25b7c063193230c41fa80e307ba15b45aec4f10c3523361f3846f01021754466859580c6175c625808b04fe038c2ca48cd811a0fc41da83bb0c8b0204071836d1e451656123836d03a230642abc0b5007a))) (q (q (ReplayFast.packedGroup 6 0x18264e285e1073f1bb4629839f0c12272c1ff83a0874f16942ce8ca50a2e0e9a07ec0a9002219f462e8c6f01fa301c58740fd81520fcc58740118cfa02a40a7808100c617542eb80111f6a26b41f883f501f9004605485db0b0a0204031867d16e602d430a870d0d0a1894309870b0bfa2df40a785d50bae158c30481571396004400783ff16120e847c14b7d8102018c06883f5016a184c30b870b0df619643218b7d09e215942b7828c96fb30bc0318f4f1ea52dce05480810bb631741fa8fcf119a310461381c9161216142b143a78aea0e9a588cc6f161f178463349ad8bb63d62304c14f0102018c30443a78baa2b842ac8adc839b13c407fc5850ac902a613281cd01520f5c1ed83df07b21bb44668c17193102a605481cd0102018c07f80b50c261c2c34683a7135a3ed40a782650baa2c2e25389c58baa175c64e8c4d19763b0475c8ca8935b23345888c9c874f020403180ff016a184c385868d161e02a40e6827900da053c13285d50bae233458584ad138a2fea07fc0a90102018c07f89ad016a18543868685039a3ed413285d5094e053c0408cbb189a3adc1d38ca8935b0db41a281cd04f23ed4603814f00e217542eb8c4d1dfe26b465440ff81fe2c3e05481cd04f201b40a782650baa175c4e2848d0bc23f5a3edc3bf0fb503fe0e68279015215b427880fe938b03d43ce80d281ff020403180ff016926b63ce89ad076a0ee43d2c32b07210e9e18183a68a6b17542eb8493138902a629a808100c602d433e814f0baa176c2eb80a9139215442be89ca8cfb020403180b50c2a1c3431286130e1617f41b6814f0c13055c00280728a6b07347da814f0102018c2ea85d707e20fd430480fd961e312464c89c9016a14d430a870d0c4a03f40ab46098102018c05a860906da0fdc0e682790c2603fc38584f10d1a15942b7840d09263202304c217039903fe30b86fb0cfa185438686251e6a307207ec0ff01fa3a122abc70d0d0907362ab8265039a0f5c1ed83df07b218e437641cd8aae09942ea81cd094d0e96045827701a50e8e04683b4839b155c0a7808100c60fcc1fb83ef016a184c30a870b0e1a1a3434281cd185e30c461e83031fe22e320e6c08100c602d430a870d0d0a192c309870b0c120fbc1f980d1018a053c2eb81cd06da0e8c64c8c8d074a0e84299800916e507360408063016a185438686850c96184c38585fd0b3a0fdc2d283f30a2e0fbc065814f0f4a326464681cd07411e960408063016a18543868625029e09942ea85d702ae271c07c84fb1fc1155e3d2855716bb17541ee83d91e81155e2ab87a516fa3ddc7f285d51d82020403180b50c2a1c34342814f1ea22d747c78ff50102053c30a870d0c4a055c07c806f04ca3f825aec35f00de020403182fd00262d741ab4f518baa3b0430a870d0d0a18940a780811fc63f640aa81751fea09947eb8f5119113f662ea8ec11f1f18543868685029e02047f98fea9ea303d47ec4b7d8102018c2ea823504f615a42b6806f1d8215bc2788f5116fa30d461c8383016a3e3c3094b7d829e020413280630baa175c05a86150e1a1a147fe8383195a0e841df8b7d0f3a03bc0694ffd80c602d4309870b0bfa01cc003861a9ea3020403180111ea230d461c83831ffa02d27ffc5d70116090c15280d29ffb053c04082650c261854385870d0d1a18942068fc902a612a45f9817501ea06ea7a8c0130102018c30d455787ae1e940a7808100c617547a880b50c2a1c343428f771d8202a42ab8ff31feb0e9c7e94ff38bc232a462683a116260efc5bc45578f4a018c0a78f5107ae020405a8f771fca155c1af86170df6190c06582fd00260d64278820881531854386864b0c4a02043768feb073e02a27f2cc350bc230f22abc5d51d82185438686851fc602a42f083d701a203140a780810aad02a630a870d0d0a18941eb80bf018a053c04086ed07420eec1de83bf02aa325c5bf817500ae02a22abc55719520e9c6264fe38c261c2c2fe81cc9fb30bcc0dc4f77993a17846524f5187ae034406280810bae0fc41fa8c99185e02d430986150e161c3430486250c961a1464683a100120e7c5b9cc491626090c5b982490131323605f80c501020eec1de83bf191a2dcc589805718923f8c05547a5868a3d4411a83db0102099403185d5016a3ddc04683b9004e00c409b87a49eef185c37d867d0c2a1c34342834507b6053c0408fd9183a3f947bb84fb07423fc61d383bf184a2c4c5b14fe58c2e1bec33e83db1fb23074791cf2318793f6618185529faf12e40a785d50bae32ec7e8cc051f2b12b44e24f8f8e161a34249840c9ea30f6c0408063016a0f6c13286150c2e1c3437d86250cfa3cd460e8f43019604ea7a1cbd309ee2ee279ac14f010200440ab4f278baa3c4604683b893b326dc2aa89da936f175c79a89d8851715d414549b58bb6023c1df83d10bae26dc2ac89b4829f038c0a74ca180da09e406942358b4a167478841cb8c4a192c34281ca829f17540a782651e4e08d260bc08d0baa0ee41848027076a176c13c8f5101a508d60a782650baa08d41eb84a6919b0a047e846398b4a167413d856d1ed2144a11ac639029e020413280630baa02d430a870d0c4a192c3428235182e072c4664c17846a053c13285d50746129a588c5d504ca128c25482811f2a2c2e13c8fd10ad2) (ReplayFast.packedGroup 6 0x2f6c5ee803f06ce038403985fd0e1618fc33e8f4e81530ed405480ff0bce3c1c5e580a9076a03fc2f3861d07b23e7c31c8f07177e0214322479984923c122f3c01117de2dbc5ef8be917ca02141f280e10022018c05a86130e1619645d680e10116175c2f3802f048a09242ba82888bcf0994037813681ff02a407f8fb50bcd1876008816f1e0e18222f3c5e716dd18263cc8bd48b2b3184620853318dd03fe1da80a901fe17542eb808904ca05cc0178f070b2a129c05483b501fe3c1c5dc80a9076a03fc783861d0c720d143408609177e3e7c322c24916e518760428bca8c1303fc31c83450d02018c30e8c7516fa020c79045958bae03443ed40ff868a1a040088bef17d22f6c27d808500222f7c0708efb17d902a61da80ff135a03fc13285d5094e0ed407f80a91e0e2ee41da80ff0b2a02a40448f0704ca18e42ea85d702e6008c3b1827f00622eec5e4835d179607240418b0907c62f3a054c01104ca17545f48bdb094e00447e78bdd039202145ef80e117d63cfc054459581fe0ed44d680ff0b2a3c1c1da86390c1209fc30e8bca8c73099406f80e11e92191230ec30307c202147838063016a185438685e9161e2ee42ea85d7011209940b9810301f23c1c03181c9002a00ec5c1459581fe0ed40088be9135a0ed40088bdf04ca1754253801117b602145f5859517d918261a28f9081ff0ed41fa86091e0e2f241da80d10c123c1c07f84f1139503fe2ed80fe8c13004407183f507ae02fc06880c500c62f7c5f48be5010a187430483bb077a0efc2788be316b2015c05582491ef5179e7838b7d17963c1c008879902dd0ed62f382650baa129c1da85e7002209942ea8639011a0ee40188ef71ed918e61da85e7002205bc13286851e0e18e413b8c751e662df67838bd48c7317542eb863896df00447fd47db848e2dba1d3c5e1074d179e2f383b501a2031413285d50bae1f6c7838173005e091c7e28b6f802205bc5cc8bba8fb7038c1eb80d1018a00440b780630baa175c5f28bef1d823e5c5f48fb11626090c0428bd916b2092405a803d077e3d9c04c45e78b3a0ed42f380fd019617542eb80c504ca05cc01785a5068a0344286820e81fb175c06880c50baa09940b9802f048e3c1c3ed83ef01f91e662998bba81fb00440b789cb0f3203f427d8bd49397038c1eb860917951f6e78383450bae034406285d504ca05cc017824700620db407183d700c60fe41db83bb179e2eec04180b50c261c2c3468493080d1e6662984fb1849179e008816f17de179c7da87988bcf00445f7836d01c60f5c0b78bdb09f6179c3cccf9707de3bba2f3c01100c62c4c2f38b588d0b00447b643b58d0a0ed400887db139609ec3cc8568939709ec3428569076a099411a806f05323f7a3edc5d50bb60224043808d16b20f443ed8be88f3309941558ca08d0b1a141fa8c488d0b00441f88b7d0d0a0f5c06580c501c609ec13285d50bae1e640b9802f041e13c4304479980220f5c05f80c501c609ec30e860907760ef41df84f117c62d642b28057053e02aa342c01107e22df41eb86851e0e038c7a186088d0b00441eb80e317b6182433ec4f717d918e60448f1b02e6008c0818b8d01a50ed60718bfb002209942ea85d7076a18e44668be501123c6c0b98ca102062e3231cc0e317f600440b785d50bb6175c11a8ec10c7202240438be907a20e6c3cc46398baa038c5fd82351d8201bc1da827b0ad215b4278868501060994031863901a62d7407a80b50c261c2c346867d1862272c656467d8ade038c008816f0736102c2048383196e12b460143b584f6038c5fd85690ade1a14041801100c617541ed836d180e02d433e86130e161a345b7840917d632a41dd808907692fee1fa83f107ae09ec5fd8c498022305e5f28f0717912fee008867d16fb2fa47838bca8d0b1a147da8b7c971b03bc07a819296fb00445ee8b0f9e0e2eea585cf250bf91a16071827b04ca1a1411a856d0ad201bc1a284f11ffe3e246128c51010a0f644e5c3831ff91a16071827b018a0fc41fa868513960f5c13d867c8d0b004413285d50bae2f943428c489397004413285d50bae2fa462586859e9605ca33ec01102de0e6c30ec08506da018c30480b509e2184c2b2870b0ade3bf2304c063010a187460c401181c600421d3c5d51e810e7e7a38c6e829f0f5c7e740fd9f0a30f2054c063016a184c385865916123e92008c01107b60f7c1ec8b5d1f761bb2008c0110cfa053c13285d50c1203f47da80a90bc22c2a054c01101fa3ed40408063029e19f405485db0b0202d430a870d0d0a192c31286130e1617f42ea85d7073d03f600880fd0152176c2c0814f0baa175c4e58b0f011600440408063016a184c38585fd029e19f405485db0b0203f41d3806f0c121bb45be807306be0de41aa8c9696fb020403180b50c2a1c343428625029e00dc004800500720e840a98b7d16fe0eec0ba8249015d2c3e2ea860904ca129c587460981fa2e340408063016a185438686850c961894309870b0bfa3ed405485db0022160433e814f0baa175c5fd83f30c112fee2ea85d7194a272e2ba89ca971b03f40a7867d002202a42ed8581074e0fcc06880c50bae2c3c121824916fb02045b9c0631e092c3e0408063016a185438686850c961894309870b0bfa02a42ed80110b0219f40a785d50bae)) (q (ReplayFast.packedGroup 6 0x268424a8ca88a6b186405a43b98bb6175c138818f077214d47ef846f0e262de229ac5d50bae2fdc5b58c6702f211bc43543b98baa2d9c5fa8c4d02f211bc43b4235802217542eb8e911341068605485db034208d41dc853507ee1bb42d3826f044230aa376cc27184a176c2eb827107a22d8c1df824d119114d629a8c34877308d405485d50bae0be44d0846f08da30d211ac0a9034208d42f583b88d030f647c045a78096021c07880690b4a16742ed80ab079a01ec1c485850a26158a1dcc0650772169c0e4853507b21bb229ac3b90096021c07885db08de1a04110826f01560f3474e84b50a691bb6078808118ce03a405a86150e1a1894325823104923d84797817517461a1607d81508b4f012c04380f100d202042ed8c41189a03a41f1846f016a1a0430982210e1601ec137868d06be02ac62883bb0aee10221dcc5db04e20f441dc85a70bb609c42ea85d716d62de423788cb18160884340c2f51fbd169e2ea85d7077e23244d9824d08de319a1dcc5d50bae2d9c626846f161d08d605481a10baa0be411a846d02ab03ac0328081076a07242ad86150e1a1894325823104923d841dc81751f8e05522adc3d9016a03a40738bf6877303ac0348f611e2e06321dac4b90baa2fd4626835588de09962568a0a846b02a417c85d50bb60f440c7846d0baa175c340846f134106860408011165a2cc459a806501d20f640e480b50c2a1c34312864b04620924126824b162e2ca4043805503423cbc0768b1b014e03ec0ba81508343175423683a68153175c05480c1019a06845f48bdb010a019411a8ffb17de3ec4589824307ca2f645ac82490ab508d65ed806517d2021406780cd0182175c2b684f107b208d4589824716b2070c132423597d20f6406680cf0ada13c411a8bdb00222c8405d80c7018216a42d285a7077203740738b5917ae012c1aa819707690ee60328fe6876b062403d821f02260d3c0f0803486ab033c066879d0ad1099606e861a834306840088b43044631e20d0c0a904ca06840cc8b13031e0ed42ed83d1077109961da835504c9154e29989a684cb16942ce85db0bae15f42878bbb0aa62f520d0c3b506aa09941a280a903422df44e243b58152067c0cb8355171a088c17b83b48c7311bc376435584ca020405480cf019a15a42b78639186232b40328bcb068a033c0638197033e2ff430e8ca916ba02d4309870b0d1a3f241af837706aa323a31cc6390d091e7614f8c848d0b00445848b1e8773175c5d883b916ad18e605480cf019a15a406085d71f9602a40cf819704ca0d140408685074e1e7461a81c90c711e760cb846f1fbe088c17b463980ca067c0cb80cd019e15b42788fed0c722ffa342c4b90baa175c5fa8b611f2a3132340c5d716f22ffc1dcc179077e21a21d3c4b9002217542eb8e9116963e545924265815209945e580cf046a32bc0cf8fd284cb02a406782350d023d5404080cd0182175c13283a703322f541dc8b13048e070c5dc8bc917622d5c27d80d90c350ee62ce85a50a2e175c4e38c2f184a30e429989d6874f099405480cf046a033406085d70d0a31d45b9824284cb02a40678235032e067c5c6822305ee076e1328fde815302a400883b8815302a40ed8b13136a0d147b4879d16de0e9c65749b58152076c3ce8bcb162616742d2851717aa26d45ab4b739f8e2dca3cec5d703b6022c13b879d048d2e360088b530bc22d2a5becb1316dd2dce14d8fde96df176c1e885d50bae3f1c5ab8b0f877e26ca3cec02f004a04d22adc043077e03741fccfb90131076e7988f4d01523fec3ce855b0baa0fe465785e103b632a21fcc5d50bae0fe4587860913912c3e2ea84a71f8d2c261118bc287f30d141f983f9138b3f1c4e28fdf0bc20bcc644455b9e9a2f2c3ce80a91ff63d34798855b0b3a169428b85d7138e30f42998c2b05e6269a4e3c5d717922f543048c928ab717542eb89c7139214cc2ad8c3c938f1a047aa855b187a271c5f9455b9eaa07245e48bb117aa182427d80e70ab51e767a68bba81533d345d68f4d015201bc1fa8f6904f6276407980d30baa175c7e3879c815302a45848fc71fbe0bcc5e14b0989723f1c29a8bce93b3004458f49cb852a034a3edc29701a51a1634285330bc23c22342c59d0b4a145c6528cbb08de1a12376c4b90dd9154e29989d887f30fe41a2855309720f5c3ed8c3519762ffc4e28065138f039c7db81ca8fb711bc376c5d50bae17847e846858baa175c2f08f23138d191628985648c73039c30d461d81ce2ff22f3c01101ce2c921dccb2104462f821dac0111fbe3a441118c7904cb11bc640417388de3f7a07fc231001e07240ab8c3108de30d207ec3f7135902a61fb823480230ed405480fd00da3ed407f85d51d8202341cb801104ca175c2f386ed17ca05cc01883b907de0e9a2f3c5d5011a099403185d70bce18740b9863900620ee41db83d707762efc5ea8645016a19f60418bba8c8b184c385868d06da18fe2ba84088c3b00445d645e784ca3c1c2f38f27006204da07fc3f1135903f62ea80a91d82004460b83b5015203fc2ea808d04ca175c30e8173006203f41dc461d81fe0e5c008806317de2f7c5ed8f7307d203842f38f2706122f8c1b38ffd0bde002c10445e787de1a1207fc5d51d820044132806307e22e24793803106123bdc5f18bdf17ca) (q (ReplayFast.packedGroup 6 0x70e2eb8fa882e7004459c40ff801e02d4111800f1e0e2f0a07ec065177102d678389d8801f004400780b51642086c5f040b5816a003c7da85db01fe07340b9821b042a09bc63c81c30b0a03f40ed85db0b0a06642ce85a51ed214346448f99136d076e2eb8c6b0b2a31bc2b889da838717542eb8c57190211bc465824b182105ce0e680ff001e3ed400881c303b605cc1098b3882e7004459a85d50bb6175c594826f02e504d60cb813483b7004407e8e908387004459a8b430bb62d4c2c081c2839b003c7da80111662086c62140ff801e086407f4155832e034a0a7c033068103fe0088217167102d605a82f9001e176c2eb80ff134e186407e8155195d03fe05a82f9001e3ed42ed85d701fe07340ed821504de053c1cf8c23049623120edc2f91f6a3cc42ed8c4118a62fd41f280e50afe31442b987c51e05073600780b505f203fc4d683f70436076a07fcfb5046a03f40e640b5801e004411b80b5001e08640088b5300223ed4598821705ee0e7a05ac00f04f203fc1fb85690ade02a47da8f310baa099430e8c99195a019c1ed836b016a3ef43094265801e09e407f83f70ada13c40548fb51e62086400885e7167e2d3c1ec806706060dac7ae423784322d0a07fc00f04320e9a054c3f51199003e054800f17d22f7c04280ff04ca0f64074823717c22fbc5ed806500222c841108bd917da071427a861a84cb003c5f48085015209945ed435589e203342b2426597be01945f586850c261c2c32c80e904ca0a3207fc00f17b601945f4808501522f7c0b785d705f22f5c072835501fe3fec5f7808b07ca02d4309870b0cb23c1414682490a9e3fdc12240ff97b605bc07f839d1fbd03fe04280ff01ca019478143558152003c17c8bdb17be2f5c0728be9010a01945f58f3f016a184c385868d17d62f5c0728be902de175425c84ad14160e6c20582658aee2fb211bc1990bd5068613f856c81ff0fdc2ea856f0ad20334253400f810202a407f800f18623184657806507be03a42ba80b50c261c2c32c828d18c1003e05480ff001e08dc0cc81a107320d542ed85810b4a16742878264873f175c2a94399810231bc61e806507b203a405a86130e161a34074801116a603c403481b9037e32fc33d84a90aee01ec1af840c8343176c2c080810b4a167417a81a106aa143c2ba85d71f1a26da1aac5db0b0216942ce8c270a1e0d5463541cb88e23a120e1c0110bae2cc42998f2c834317540cc801116a631bc61e80f104420f640748c230342072c5bf824904963d8462981b50386128a11bc0a9001e03fc11b8fdd046e16942ce85db0afe143c2f08cb706ab13d44db423797aa065c0088b5300d204ea0d0cc2301b609440e541738496232a007c0ff001e05cc7fc8ca9033e2f2a0b9c00f019a030405482f901fe175c0b9819f0342090c5d882491fbe02045df80e518420e741da8bb883970ed461e41a185f218246104173815203fc0d081731621068605482f901fe06842ea85d71342269c23785331975003e05480ff001e32bc17c85db0bae269c0aac5510b0226a2007c0a905f203fc04085d5001e05540b981cb17e6301411b84a68517137457c423780ca3fa404585d701a2090c124823181d20a2a0e5c5d50396129c61e85a50b3a176c1f985810a2e09920e5c0e5010217540e583e5094e019404585d701a21e6412141cb8102175425381c380ca022c2eb80d1048609247804173815203fc0e181731fc9070e60285e117fd05ce17c85d502e6070c50885511e6e284a0e1c0e50bc211c41f2806501020e620b9c1731975055604085d5184e0e7c63785e118ce0554253415780ca08220aac06517ee022c2eb80d107e6091c62e81c301ce3e6a007c0a905f203fc04085a50b3a176c141814f02aa07340348231010e03ac06983d707e616047aa851706aa1a0430a870d0c4a192c11b800f0392055c0e58c3c846f175c11b85331eca26a21aacc5304cb15d45144231815203fc17c814f0bb6175c138818f04ca0fec05480ff05f2053c0c782651fbe05542ea84a70392019404083d704621c3430a855a8463020432581cb046209345bf42658bae2fd45b3817910cd073600885d716a6154c5984155815203fc17c83b9046a055431c8c34829f175c2ca89a681ff02a42ed85d701fe022c13f8243048e00940e88275029e03b40e685db015203fc13f80cf1f25073606983f50b4a16742ed85850c89053e07f85d704fe022c1218249015202040e68c3118c22ff403280e5029e3c120e6c0a901fe09fc0e680cf0ec507362ed808b04fe175c121824703a209d40e1802504920204008814f039a0fdc06980eb0b4e2cd20e6c2f90102175413285a701d6034c1fa84b91eaa07345f9835518690736040855b0c2e1bec32185db039a08222d3c011165a3dfc1dac0651e0909962ea8bf718ce11bc25c826481ff03fc06780cd076a15a21fdc71316c50ed6054860e834302a417c83b481ff02a404080110bb606845a18c31189601940e486ed07f603fc1fb85a704de088463c40ff986201946308081195203fc38686150d0b03a47d340ff80222d0c07880810c4a192c07f82491ec23cbc0ba868517350fee6258c6100222d0c2ed85d704e22dd412680db0462192c3868615016a0f441ed88c919320fec1e088c70712323a376c5d505f211b430cc5d50bae) (ReplayFast.packedGroup 6 0x18e45df85de8fef1f84403843b010202143fb8413092a2c44418c6b10d0a10da416c63917751f862ea8bf5106a16f441687e110612c5e31c8b34905b0214041882d177618e461187f68fc3021403f85df0a7e2c5c2a0881f0dca1f8431d8bea984f0c3c1ab4c258c6205fa611c5b90bd930762dc8c178bea10a2608c4df0d061b82605c5b90bea3b12603c5f5085d3016165858d09c50d0e29f858486730ce400f8342980716942ef4bff80ae0f1c5fec30906752fee1598bf78cde3e8a5fac5f30fed2d8624884b08be717cc37f8b6097e73a1c58846bd8d7a0f0a5f8c2b705e12fb616386c309be162c2134beb8fee0c8c1e14be388260b1c2134bbf810a020c29f8bbf10612f860b1819097bf1c3c30c853a97b30aa42bf4bd7889e39ba5eac20105b52f4e2f686390a792f3e30c865097972c443fb4bc9887612d25e1c441174610a25dfc82d1777154429d4bb9836a0bda5dac16309092ec62698034975b124423b4ba38c861c1c7374b9b810202145888b99882a2e363588b839dbe10a25bfc2a905f52df626984d100692de60d981ad01a52dce21d8e6e96df1a5c73a4b6b824605fa5b1c65704ad2d862208e6e96bb11047474b5984020b525abc41708f12d4e2df85de969f18c42ec4b4b8e2217225a3c1d104812d0e2db8608967f0b842384b39810a020c5894b358b6e17b2598c5c9165b1a5c3704b29888a2c962da8e8e96430a6c17a4b1f83460bda58dc6971cdd2c5e04280830a7e207c4168b13898614f2588c41508f12c3e032867f1eb63c3c7af800b02ad2c2604380ed01a528a618383871d6117ae31b85ea93b70e8c788830907a92766181837313af0d2c5858072938f00fc070837d00e527166b184fb1ab9156e0cd810902d50f4e2a483d288ff11fc2ad49b7817e02f42b449b5820606540c1816a8da7092c0e386d29367164c2ef49ad807a01ca4d4c031020a041c0b784ff89fe14142d8431386260c442d849a781063c72466cf1502ad232e186833a91931a243588472918f3a7c25a487787ba19d20aac06b02a921ae06681b890d3130427147c58a82177a3cec12b0266041416a4799895e101a3b1c15700260d2a38fc3f302dd1c6e1f9835a8e330fcc75847178782025a389c4f71ac11c3609e8de08e170c1c7584703860e0cea37dc5bd0bbd1be601782068def04940f980348deb19a47d146f1860e05ba327c64f01291bbe25985ce83ab075410346ed8c0201ca374c3f5060e0d5a371c5c10b7a0ba236ec5e90cc91b6e26e8d608db313dc35b8f6a8daf13dc17f834a8da73df411946d18d1a101a366c02f02160b5c10346c786621514362cecb09d11afe183833e8c9b2fc4039430d861a0c2c2d8426b84d6177a31ec1ed0c7a193235ac0db0086094435a46bd8c76182235bcf5706951ad603f8f3c87f301fc1fc461b80ca186a2f7c0670bdd1aa61ee8fc88d4b16f4750469d87b63072349c3811d65174e2de85d280e7018c03944e38b6e138a0a8c08102a1026603f80988467020c11941538102054a1a5c0670695025603f8094874302141d0409780fe025a165c5bb05950b262dd82c8859b16ec166442b8b7210aa217c5b9085d10b62dc842c885316e421444278b72109a26fc5b709bd13862db84e08d131c0c37a46878e061b42342c7030d49188638186208d071c0c36246818df61b5a31ec6fb0c7919d63858fee8bcb1c2c2f246738e161a0a337c6750cdd195e33a86568c6319d431846238cea188a329c6bf0d79192e35f86b48c8b1afc35446438d7e1a7231dc6bf0d1118be35f862e8c731bbc37146378dde1b4a312c6ef0d0d187637786c68bd31c7c2f446198e3e1b7230bc71f0d99185633986da8c2719cc349460f8d6e1b62306c6e90c6d179e38685e68c171c3431d45d98e361762304c7190bb117b638b85d88b231be42c845eb8dee16422f4c6f10b2100562f680148bcf17a400a45e58bca00522d3c08b1d9d16560458ec8876302341d840af810e02ba055c087015513ae2df84ea85b3170416c43b3811a0eca1dbc08d076d083e036820e848f022c123423f811608fa120c08b0481090e0458242848b022c12242ed8bae0bb2242c5d50909121e2ea84868913175424444838baa120a1abc06f06ad01ee034807a814f021c05340ad810e02b209bc06b026d13a62df84e889df16fc27744ed8b7e13b216bc5c105ad0b6e2e082da85ab170416a42ef8bae0bba175c5d705d5156e0448e7282db02240b6416b811205aa0b8c08902e1122e2ea848a86b301bc1ac435b80de0d6a0e1c08b0385154e2e185ce88e31704756440b861e3a921fdc0511d390f960368e6c802300445a943b980222d1a1dac01116850e9e0088b30873f15142ef439d832e0e660358f1686bb020407d817702a10996080813980d604e211bc6ef0ca504d60358134846b0394143413b80d6065c09d42099e72192a0edce871cd505be037835c81ff066425240b59d6a1292007c00f1e0e2f0c07f800f1e0e02d45e540fd80fe036c1288043012902d678385db010a02d410d822102de06547958f1b04ea05d40c18f9f01fa2ee45df8bd3176a2d5c5c18c0b038a036c02080950c1a182c37d870d0c7a190c32d81ef04121464144416f85f23c1c07e8085029a05bc7ef839d1e0e2ec45df8bb501ca3c14124824b1f3e2eea0e6c0310681))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c2a2878b0eea400c37086390d2e1c9420087810aee15d480284b5087611742e48792a00b12342f15003966a1e3c7ffc08501062eea59ac78b0a7e1e1c59c86e50c76021403f85410eea3ffc1e14b178f162c5c59c474f80fe020c59a878f0a8614fc3a7878b0f0e2ce4373865704a92cd604280830f162eec37386570c7201fc04182550e9e151c59a8786a003170c2e84fff86461de27fdc6eb0af12cb65968e6e9ff316b42894ff7856e0bb27fac3f104fe159a2f7c9d70bdd3fce1918c5c9fe3149c290852b15f53fbe1b68e4494cb15542a88a649f73133c2864ebd9f723af2349cfb90d2633ea7dcc36d1f71298628c85270a4a29a252eca6314c229720e0c04d03813fb626b80348b2b113c642430186020ef41d0456583ae16520e7c1cf041d158e2b180d10ac93a5e07485771d2d3fae02b80a69fd3110c223844b15693f9e22084450fdd3f961598e849fc713ec0ab4fe1882a109a7efc4851e2139e62f18e791cdd3f76240816c9a7f01fc0428d3e9fb70f2c2ef4e4586f239127ecc21d09d53f5e1be8c8a81b305ec06c80969fa7094404c4fd18a7e3cfa7e7c2c708553f2e2aa84fc9f93032c0138fc79e4e003a7e2c60b0cb53ef60f2861a9f77150c2ef4e578046005c2e0812e9c8b0e0c7224e41804e005c19f854506750e7e2df839e99e733cc720837d1cad3ee61c083831cad3ede26784ea9f63199c16645158a2a167c2884fab8a9202941ea4fa9838a186a669c0cb004e334a7d3c30307413e963b3879103d2209a72ac6ff1b33199c7d14cd38a820eca3e8ccd3199e031c72a80b9037e1f4421d806f00d236643d9813d07221ee418c84131e5e10aa6ccc0cb018e01ac6cc49d78026001c4eb4d99894a3662669c06b00d2031c06584a519a5333e7d2806f00d601a466a836b199d3e96037806b07060db46e04f958a7e13a27c9c5470bbd395603582e71f2a36d23e8c7d11f263e54037806919f333e41b68e549f273e647c982e70f653e6e20984268fa31f447ccc06f00d20e4a7cbcfdb05111f4622384490fa13e5606580c709493e4e06580c700d612946da4f919b2a04f46b44f8f802e00942a28549040d3e360b1818c9f13199c1644f859daa109a7c1c06f00da3e0626785129eff104c7bf8ed51d993dfe09088068bdf17bc0ab4f7d838a055a7bdc4070ddb1bb43484f77809603ac03d4f7387ea0d5a7b6c0cf017e06fa7b4c30907613d9e0768185014d3d9602d83409ec309e412e81d704813d760db84b89eb32c244ed4f5796f212e27aac6390d653d4e7a9811d024222327a9c85d023e259a7a8cf510e5e048439c4f51823e04743bb4f4580d63d12315c0930c553d3e2eb85de980b0c84602842b0b16163c2718e8d0591301634d869f0c3a19bc6024f4b86423d2626184de9e8f0c7c29484de9e8712447a1858b0a6e3c2c2f14f4389222fac79b4f41831e063402980aa9e7f133c2744f3d89d613a402e8bfc9e731544608c4c3182214da79bc49108e53c8e2a88c5d09861b0430c8536992f0cb419a80348c570604315842c839b006c0e64bf785ea0a142bc44e189861384365cbf70d950fe601c83f88f5b199c16547a983f20b6a061cf230e6a325c3d680c501861ea42b485511b713cd62da8f3388b23a3a798c5591b713cbe34a86a1086d3cb608f8e909e5713247424f238e6a3c8615482f49e3b04542144f1b811a02242434d23877e0ef46914f178b863b9a774cee909613c5629287a29e131644781c643084d3c0629f85de9dff0e6c7354efd8d423b3277dc2a90b093bbe38786ad1f5d3b3e2228e6e9d9739bc63c86fe9d9315047594709859219bc3848e6e9d1b1874335479f85660474164479b85660b223b5c0870112064239ac2e70f620b843b582b30f3e1cd408e82c90cda190c748879a8f3f1dac15985b5010e022465781b50f3e3a3437f86670e7b1cf41644eb98032021c01480891d6f04bc0c84c25984a1762759c08d010e0f42756c4c309c13a962da8ea1889e3a3a74fc39b0a6d3a76228877b882a10a239ec11503211cc6398811f023a1dea398c73102421cf2748c413088610a2739c443023e10dc76a84289cdb16ec0c881151d4d32fe1cd853c99770b2465bc66f0d3d32be0438089031d32b620b8e7a995317b430e84de994b00e44ecc3e113b1328620a8c9d9d0e11d264cc5c10bbd325e01480c1026d324e2fb85ec991f105460b4c8d8bea109a642c5b51695320602b80aa98f316ec7714c7583ba077c2d843c5878a177a637c0f518d706640694c6787ea0d6a12dc27704b6074411f4c61809e01ea533c5290a4a299a530c51f0a46146c5304c5d8986138a62bc3bf077a343a629cb2d0a7131462bc85f70e09313638084748da715d429986d2989301640974c43961a1022620c30700ae0f2c0558547068130f60e3824f1f55082614382091f5508ce0e3824b046530e61f484f3069530d62ba828c9863066c0848136984f0fb46134c2f8a722fd611782ea97d7192c3938bcb8aa2178a134c26901de02aa5dfc0a5032520d673b85e2903f13042704807882610f421446178c2e1b02329c6530e4d1fde1738e9a8fc307e416a4133820605aa096c133003604b223dc7e108f62d0c40f47e18fc2201c04080850c962f2a23dcbf5106a1fdc3f088070b7a020404285cf0b3a105c24a847b0d66) (ReplayFast.packedGroup 6 0x1d6c00f83b680fb150c2a0804f07460ecc3ad801f015d013e3af86e70155002e02a820680071d243a78771077616ec32a826b0006002c25f807f010602146a387710a8e09844128d3916721b9431d86db0785002e135807f010a000c0418d470016357c2a185651a7e013c058808500fe157c1fa8d6108f613dc6ae404f84d6000c005804f00fe09ac04180850006351c2a185650a7e1d3c05e824103a234e415588cc809f021403f8d5f00fe02140278d5d0a86020c6a3874f00fa34e4059c1d1048209fc13b858280fb01bc03f808500fa02c62f08d62809f01fc04180851a8e150c2b28d3f0a7e1d3c058800d01660d141218d3903a20904103827f009e27146628b0f0d39090e1a28d3f010a01fc1218cc500d201f44e2851508f501f629f8543010201fc0428d2f0106351c03e857b04fe034c0ca8752848702c4059808500fe0db438985ee80071d3c3a486550ee20eec2dd8761097e1d3c3a4876104d61dc41dd807f010614fc00180bf0ebe0ecc019801f06120c3c1038d431a8a34d41b08ef30e19000e3a7874900161d841358771077601fc04185fb04861aa41f883ed1a8a01fc0418d4d0f0202c4006800300fe020c1b680730bfa3c9461c8d4a8d5309ac041807f01021d3c3b883bb00161d243b085fb048634ac669865500fa0e8c0ae80d3052e271a121c08100fe159435480d107e20fb412082430066077c1db8163090a34a46988d2d0b421f8a354c3a3076600cc18a8bb5048917ee2fd874f04d61d24005807f010635243b883bb0eaa007c35483b28eab09ac03f80830e9e1d2400587611a921dc41dd87550d530fc41f68d450d521e066618d410ebb088c2c146a98162000c1b686a900e51d5603f80830a7e0ecc01980310612081c6a18d351a9604a426e8f531a111c363e981e90ea91aa605880b300fe020c3038613081a1aa42548eb51a651b9e00e801f0d17090406883b28bf71d3c3a487610aca19543b883bb0d16034413f83b3061e17ea345c5650ee20eec120803307660fc41f685fb810a020c28a847b0bf61446264853c84d71d3c3a4800b0caa1dc41dd85bb0d1609ac25f870d01da12e4077865504d6021403f80830a7e144470c8de1095a1d74373880e8a2302f42b2824103a214423b2c58b08f11c3632a826b0ee20eec0558053009602b4040808501061d946eb8cdf1afe06143864765877602ac00e8565048209dc1dd80ab00960154113426b8ee217742ed808500fe020c2a3854304d6098c4128de916721b9431d83c309ba386a345c74f0e92002c32a877107761d9405f80eb07460ecc019801f06120c3c3df875f015e1d6c3d5874f0ee20eec057853f040e1a2a3b2c77107761d8464080ad0156007400f804b00aa0edc1d980d107da09043ad868b0f551d6e0b18751890a16bc178468b8ee20204041853f0d161d446e78deb030a12e46ee84ad101e0c8c3f8475187221d443e9831d0fe91d460f4875a8d170204042807f01060f0c6e9868b02c6195c3a847618f7e19563b8808500fe020c32a475f817a02fc12080330765002e3a4874f0ee2021403f80830016195641c87610a7e20840f482570caa18ec7ff400b8e9e1d242dd807f01061d943fe800b0f02078c2ec8b630ebd1e0604080850106375c0ce807f1a8e14fc2dd87710f020eec03e8de9138e03bc1348e1b1902005c0258e1719be0de426e87d307220a5c1f980d2938f020c04285bb0b0615345ef400b8ffa1d3c3a487650b761e042b2800b017a09040e882ab0a2314fc042807f0a2234e4466c75301e2089a288c0eb044d002e3a785bb0e921e042b287fd0eca14fc005808500fe2d3c69f85111aa2335c0e8820704823584027805d04fe33146ab8d63138e13d44664511810201fc0428d2f033a159469f857b04ee35846b1824109ea00940ef847b074a0fcc2884cd780fe02140408d2f033a01f411380690b061e861fb827f01a51d4e17c87a10ea52d3e2b28771077602ac00e804b00aa090413b82268ffb1d3c3a485bb0ee21e041dd80b1001a000c0598081010a01fc04183ef07660e8c019801f06120c5c18784810ffa34ac6e98dd5015603ac66b836100e617f4792834b09922f4a3fec08100fe15941228241017a09fc05582ed1a6234b469485a30fc713ec28b847a8ecb16ec3b88781077612fe3b2854b0bda021403f8083046e189431c8257078614f40f18319097e13b23ebc3f314511f0e76882c88f03151c2a1878110491d7e3b8808500fe1efc3b2853f0ebe2ce4372863b169d1efe3b8808500fe151c2a1882516721b9431d83c306461ff23b0c8390a861d823a4c74f0fc602043e187710b7601fc20088150fae12f40d181b50f7e1d227ffc3c306461fea5a7c3c30eb70c8c3ad47c38fc61f0a3dfcb4f02f91e860f487be8ea301fc04187a10ea22cd60f482568faf1f8c3b887fb07fe1f5c22e883b0bf32c5c2fc8e748fcb06d425c47e3810a020c3efcbbb0bf716ec2fd47718b76021404187710a7e15143f187e50eeb17ec5dd47718ee216ec3ef8541104a20842fd8ffe8dcf2ce40f48b630dcd1dc62dd8b350eea15243b84b35810601fc0f482570cae16ec2ec47758b761dd258bc1211d211dd63c087608ee31e043f1474f8e9e1dd42a28b168e9f1d3c3b88b3507fe1e3a3a7c74f162f2c5c3c347818bf62ce23a7cb350f1e)) (q (ReplayFast.packedGroup 6 0x226645485bb024620ac3f1844f17322b5a0bec5bb02fa2b0c437c86f158905f62dd89cf171a05f444c88b317de229a0bec5bb024635842278c8f02fa2b526b0cd4315c52e3657088b1160e335c20a844f1719357e3af82a5132e26244ca8977130225ac5f7c44f0a4a2fba454c5bb0fc622a26aec7e31315355e0a682ec9aa3133c6974d4d8e1e1ab46a4c49508e52e665cc8cd69a8f17d42164d439d0e335a696c4951a5935064c0899512d625dc4c7849119ae1c0469fc5550bc534e64b686db12c934d62de8f4e9a67118474d4d2f8b861432696c3471cb522c64588123158534ae2a88559157d34a614f858099bf3ec437f4bef8b9210545f74cd7882a3cda669c42706c210d2662c3f119870a7c2c146939d7a1a4a65cc41516223b742134c358246229a612c4151cde2fbe76d8f3697d3175c5f2cbdf0bbd2d6e2098b5a97bf166c1764b7787e21602099c15d02650e965d1842e82bb02341d680a517ba05740c88485083e0e9413a81d100b22dda1d2c277048e0074097415d97ba0eac1d6816102ba02945ef83a504e92f7e0468bde874b2f9414e83a497cb0094064824697bf07440fd8b7697bb058c2428bdb8b5e0bb25eac0cd037d0a963f182a517bd2f0e1908ec4826704cc73f8484974316e43048b898c862c5a5bbc247019200d25b1c45d09692d6e0918bc293a3074427549bd890a1664438c5d50bbd21be78a8ab8906f16ec5ae882b8fc61dd458047fd8b76048c60b47438d3e19bc3cd45b38a760a962a8898a826705ac099417d8a4a2d2a0b5c5b3054a1ff40be85d5072e08bc1d5816b0f561d0c2ef47f3916a048c56347438b7e16ec3f987e310de1d0c091862c8fe721c43a18123137d1d0e5d085e117510a962d983ab075a1754117808d072e177c15287ab0e8608ec0b489d08e8716fc00b87f302fa1d0a152c82b047605a41d6808d097220dc05c809d054a00d241bc167037120ae2ea85df0b660eac117808d072e3d743b8801702fa2d6c3d585bf0fe61d0e03685970b2601bc28b85bf0b7626f43a188371056048c2aa8ba896b70a8c25f4b2d8eea1d7e2da85b912dd05ae3af84b9032a05ac0178023048e0e9413e4af1832a034a2d9c397045e17542ef8af10b7e16cc3c0c781124d2bc61d583ad0baa08bc046839702d208ec2ef8af113a31dc401a809d09720f5407a89d095e316fc2de87850f121e443bb84c30a7a11045964aeb866e0f52152c2a507aa274602e8274905b1f8c2f6882d15d5273e5748af31e2a2bc21fcc5bb0fc61c545e98aad113a0ab42c689d0826704cc2ea83f916a6273a4e8c1230591273e1cb822f0fa627442dd87e3139d2d3e2dc812314cd1e062f686390f012c3e667876e94cf19a416649c783fa13ba4e2c7e30bda20b455d49c1889a113c53649bd8fc617b441688228e8f0c8462e47438e861f8c3a34925999e1f3a3f9c7770ff21fcc2dd87e290a3149c7a5413387f21d7c3fe813284fb09fc2bf41d783ae09f412347fd803a006c12380cd02d51d7e05e80bb048e00bc0b541338baa2d4c099417d820604c2099c3ab02fa0f541fc85d5011a0c6411783970bbe1d7c09987fd0ab70a7c2c24133826609dc1238025005e034c098819502422492099c55b04ea074412380cd026604845c0475f811a177c1cb885104ee09d42c2875f03c6259c4b58f2312d921462ad8247004a00bc0698131032a24943a08baf02f621423afc22f072e16143d5875e87f305f41d583ad0baa023412481690476177c1fc8771006a0f5402e89a9853a09d2492cba1095a2e123a0cb77095a2d6a1fcc017026201ac034806107762d547a88ba116320f7406e83f882fb0eac1d6808f04ba0f1c051809d02fa1d023e9c97d104a26023a0c08d029a175411783970492177c2d985bf0e821dc43e989bb029a1d04492812310d9249649280cd04fe09f40998ba917162e845c783eb00ca03a47824925848e034c01781d7032a04c45c58b8517422e3c03280e7119b0f7478247d392fa1f8c4c047718472059c06947418efe1d043df87ee82fb097412f808f0baa1dc43e984ef02f91ff64df862d8b761c3c30c8bbb138105f61cb899f029a08bc17c81a3032a05ac017824704fe16044df87fd02fa18b431c853d098626f2439c96712d620962db87e28fa708bc046839702d208ec01a87f90eee16ec3f184ef0fe51dc612f84ef011e1f4c3b8480f8852163c16447fd8bbe21cc2a8849319711f4e2dc814d045e0e5c3e987bf10e21f8c43747d38b720534117808d072e08e40b380d30fa61efc3a187e389862f4a3e9c7470f7f16e40918c248f5709fc2b447718baa1dc23c0c53d098624923afc5b90bbe16042de875e8ee309743b885df0b0216f42dc822f072e1d7e3c08e8f0ebd1e062dc844f0ebd1dc612e8fcc8ec3113422789508ebf26643ba89968eab104c795475381c63dea37bc1ff0ded1b3608086cc8e9303a461a471787ea26a2389c5ad05d91c360218fd28db715447a146a98a36299a32ac0dd0e2d17ee2098e72897f15042c2447f81ca0a32180c3d90601036602080d888f7146440f426b85c22f52130c0810baa02145f48ec117ca020c5ee8fb517b62e245f785a50b3a1f8a0b8c5d50bae05c40188f19019e3c440074243856e0baa058c19d08fd02be1e48263009d01f62a18541009e01f405f80ad0156) (ReplayFast.packedGroup 6 0x10ec7474d2d8a361e8a694c45d0b9d337e18c85bb1dc61bfc7658cdf0b960dec5224cdf9d9610ec1c7463d8c7a3c3253ac5b50c1218ec2ec866f0cae29d404983c31a5207a466f8f0c9a530c642da8ee30dfe3b2c2e5843b06f60e3c5214a75984a29d266fc2590a9a0a142c14c359286160c28a8219072122b60f48323186a22cc2dc86090e2a190c34184e30b16130421388ad191f10ec2a94c358b72182438a86430d06138c2c58441084d30960f48bfb85663e8a5f7c5a30ba12fa619185b90c121c543f1863b0d060f0c1278ff28f1f16e4476878f12212f260f48a66977f17b431c86e6965b078c7db4a91952e1fec5484a89888210a24e2c5b90bb219bc41c89c493a307a416649c582463a9416681e9151120e65e48eca904b172c16682c909ba2092373c4c90ab214da345c8211e1902462dc80910fc505f641c817c8c7b15345ec4091864616e430487150c761a0c1e18ff3012602440e3863d1879013e34586e7009e058c75b48a997f6176241cc55b0fea0ecc019827d84fa090235ec5b90d791a2e01780310d151af6460898912ba0c8c04986bc8fbf0acc3ef482b88a63a3a334c6090cd20b2432188258b1e10b2410c54d0af920564ac895b101f156478647fb8aa610ec40747f587e215f23efc1e31f451f4e20f816909091efe28d85ca8f4f10ec22284b515611e3e191878b8826351a3c3c5bb0ee3104c60b4745887a2bb23a0c3231f351cf62498ee88e670c3c1f683b28e5b058c4de472b83fa09ba316c2b307f3105c74242a589863a12099c13302f90a8e2618f7082fb3d3c0b5c59b05d505761518584826705740998897186904ce0ae816b026608bc1cb817d07f20a943fa88250ff50fe60be815d02d608bc1cb882b1aba1cf44e2417d82ba34a40b5415d82ba05ae0b583f9186a05f21fcc17d0baa04cc0b583970f4e08bc4e886fb07f21ccc1d6862c87f32cb43c743ad810201fc3df417d826605ac3d3808100fe08bc1cb817d0b761f8c3fa87bf0e8905f6412878682d7225c5f485d70df604cc117839702d61f7c3c58839104222a441d416b82fa05ac4398239097233140ca8f5882d705ac4de417d912e156c69a83ad045e0e5c0be43ad8bae2d4c4de816907560eb411d85d7026608bc04683970e5600d43b880a307aa017413a80f50bbe01fc3a0881507f21f4a395c72b104a1cb256bccdf1cdd27263298ef0937f0694774482d87e2160a3ecc5250a4e29b23eac5b50b6e26323d9ca290a291e0666787d88b0f333c3d94511999e1f52099c1330f0202946bf85890b663bd44168190854b0a94288822f072e30d42dc80a50b0e26fa416cc49025e09d400e8277048d16ce0178031048e03447884589819a033c5f745119bae2722152c5b9045e0e5c1528589105a309456b85b317761444647482d92ee2efc49d45898b120a940eb8ec1045e34b461a882c977f06d425b843b177d20b676083970b662b5c4bd882d0df6170c2d285169a5b26544bb89970df62d8c2ce85a5129a145c4c785551a590a9661a85b90b12075c760822f072e0a946a0482d92f225d44b985191059350628a8d409aff1e04099822f072e175c4158d7f1aba1cf45a989c58b7627122c3c58717a51cf62eb8b531aba20ac052822f072e26fc56b85bb0a7a161e2c685870e2a0534156873c937f16ec4df4dcf88261a225dfc415014a2efc0c78115029a10a476e8b109abb20ac2eb8d5d1b9e374c5a98ab89ba722a45614dcf8bae2d4c4158d5d1b9e20ac6ae85bb15aa3c545704873804e21ca6aec5d71ba6357437d8ac49abb175c6ae86fb145d375e20a85bb072e35326eac5bb03b5357620a85d7072e1bec3f28d5c9ba71bec5714dcf824217326bfc1331a521e026b1c14d1621357657984911e6e1ac43578edf0d7210f42588429034604545df4d299aba34a26afc29f04e9323e4c8889b191d16ce29e84c30b652b5e20a80a5072e1b843728edf0c962b5a416c82d1e7135761f88f1106123eaa69cc031003e04ba415c5d716a620aa647c415014a253c2298e6f0dfe0b1c3578429162204540a6819090e7032c788482b845e0e5c4398397045e16e44158415014a1c543878edf0d5a2b5e588814d03220454216882d86323eaa415c9770fc625ca3c0c133105a08bc1cb8781191e20ac61a85bb0fc61dd44ea49bf8fc61dd456b482b905a1e0469c83970b7620ac4df4d39826620b44e44c8f8b1215f23b2c6430d9116261f8827f17dd161e3b285870b1214f47aa84788ecb1c3c5e986ad0ec91e06099882d0f0230d60ef824701a23c4441bc317106d30963ba897893a3077c123827d84ee09f20efc1df13a11e06117839710e616e43c04bef848e00cc7884b9992c634e44b54b8d889e30925c1c2b11aad2cc6227845314ad273e28f85c8905b225c41648b18a56172244dc3311e7d226633382c7101d225e2eb8b5290df123c7744837861213a2416cd350ab604cc1178397105a1f7e41b87df0ebe0a9241bc86f0b7620dc4e2486f8ebe3572416c897113216ec437882d115230d444d48a98b763c5244dc5cd15a920b62dd882c91331d7c4cb8f151311225e4ca8ac315c222c42e68b06905b2b8c415c4151a9905f66af85bb02fa27142dd882d113220ac44d844f0db6225c5dd85251661226e36d889a905716ec091882b17a61c54227858b1705))) (q (q (ReplayFast.packedGroup 6 0x193c426488d8b7222340978191029a2fca448cecb15fd210e2dc8d41132d17362e6804f04ae150c03e853f0a820e8c06883b70066090400f82070062033c7608397108607ae0be8175025e06440a681eb0242163a0f5c5b917e607aa421c5cd009e095c2a1807d0a7e150442483a3096a10ec06883b70066090400f8031019e16e41cb86090c9605f40978191029a2c447658ad88b9b0e5c02782570a8615041d183b701a200cc120884900fa14fc06785cd0986007c01885b902fa210c20a812f03220bac0a682b11dae2c422e6c98d12e624dc3f28f530b99212602782570a820edc1d183f10a8603440198241003e00c406780bf00fa2dcc0be81bf025e064a420c5b91092210447c88be83d707ac47248158b46143212bcd3504ad1fd619183211471095e12b804f102a1fd2446c90512ee2b5457181e9096a10ec0908ad684af095c0278397111a10542dc8d4c904320842f1488d8b722b8c7508acc908310542dc84c90dce1b84420868884af34d440a8257009e1fd625c87f51e22276c00f8f4f1ece2f7a443c05d067d095e027809104ad2216393884490972efc4bf4849977e25d2422c5590bc51af618e853b889a0b1620a8c8c84af20540278397108a0b1420a85b90bf2095c35e42c5872e16e416289090d7a108e0f488a8858b16e442484c30a761c5476584230d061a2421282c518b921264128ac8908b21142dc88491a862612424c4150b722e344be825789862f4c3878e85045e1ab41588256908b16e44b88ea112f5210e4b9895517d222ea420c2b105d520962278eca902b013c09987e3998a0e8a2c7c5b903d21c546bb8d79055a3b7c165858f086610a23d3c24105d51d464848cd712191af62dc8aed1a862b6229dc5b90a75189621d83928533164c2cb850c84af358c178418185620bc20bec16d05dd024641b87f51e21013e048817d0a8214fc2a1804f03020a6453c889111f6024c55c81e90b7617b430482370c5e095c1178751029a274c0bf4299830205f42a18541009e024414c853f111a150c3c78844853318940c0817d0a86150402780910a7e1af414c878f83d21e2e15985bb0de90a662dd85410e6614fc2a1839711fe1f8c7868299045e153469785ad05d51af62dd88148c4b0604048817d0a8214fc3128733072e29d2312c5430a7e150431285bb072e3c342a68b7311a11896399839714ea23da0c0c17d0a86150402780911172254c42b80930a7e259c2db896b0a82254c39983970bda3c34312854d0ab20f0c4b48319063e30d2091c22f162502460be85410a7e150c1cb804f0122048c4538861109a22b444341238a8214fc2a185b903021af40918bc90c9f048c3c741818b722a4c4c489110126048c304862f0c8606040d188070f4d02461cb864f0f162fa40be853f0a86150402780910b72205638a82ad05663d4c16447fb8c1e19fa3c5c64f012205f42a18541009e1e2c29f85411afe22123c5c0910c9e05f42a0853f169e048c2dc83970bda182438a86390c860ab437389c51521193e04887fb102a1e2c1cb81eb864616e42f687e30c3a18947f983c303d630f406e864e8f171fec40a878b012119a62dc8668902b05f42a18541009e024441288428ff705f42a18541009e024440a853f109216e438a82ad0c12190c0918b5b0ff6244a40ac5b90a860e5c40a84c310821e2c42586e70dc20acc6e7478b8646048c2dc878a908316e42a08543101e23aa40ac5b90a7e150c5df890e812305f42a18541009e1ccc29f8397012220544208be9117a16e41cb8f0d0a9a2dce1548582917b1504497484192b221740498937108240044c648418b7217b438a86250d2e0f0c18c831d12922dcc1c74815902a2fa442048158b72150429f8814908316e429f8bbf130d02460be85430a82013c0be8543072e14fc2a08841117a024445b475b8926178a027c04f0eb523e64ad8be9130d1e9e25c8ae88f0b0acc2f4463d855616120bec89702f9156e27784eb066e2ec20bec5d70df605f214cc8f7101e23e20bec55b02fa0a646eb85bb075602341cb863d1bba1e9c3c28ac48f4f0e5c3d385bb0bb217b432b861d1ba537862228aac9bbb37745e78a049bbb16ec1d5808d072e3b2c3c2cabd0ffe1e145044dd38b7637740f48f0d18ba153418c8dd30b0537765e78a008c7b23dc47d863d11a1375e1cb817d05320eac046877712d6259c498875f0f09334e74682cc97132ab42948a408ee311343b8484f8afa3f042c247718c12191432184130926334a3a1c743100d1cb62dc87708533225c14c817d0ab6175c2f9872d1bae377442781e917121bec4594b89872e130c5c44c8d8b7232323c2cf4f0b323c34242854d0f09213e2eb86fb109d37762eb86fb10c9375e3968d351155374e1ea8285011e09626bfc1e90b721764337812105992f3e15484be97132e245e74d47856639547374bcf8986317418c83d50afa1614047854d050a14dc5e7825897131b0430c88210a6d2d3e0f48b4e8cdb2e24336429982fa0a64412c1230b721c54156879a8a771c5415686971dbe209214cc3ab011a14ec3c4893b1e9e16642428167053212fa29dcd470a75357613f82ea9a8f16e4345c3970d151e160b382990b0114ee1cb85b9075602343c289371e9e16642cd848502ce17b414c86390afe15345fa853a8fb70aac3ed4d41896a) (ReplayFast.packedGroup 6 0x2ad45628eff14f90106020811a88372ec4540411b908616ec5ae8aa0808328e402085f9023510663578ed0830308bc0c043c38a7e3eda194c49508e9046e42185bb06be05d426d87f10fda23d45588a730736182438a863b0c960ab415982c91f46079c0f280150b16106420d8bd30bca093c33b8329078500563448e7b099603ec00a40419472010408d876112c20ff44a8476180821d843af8e8e82371d844ab8947130a259408d8970808328e40204459899e274a08dc31d0235010622c8041104a295452983fd150d29562dd870f1cee18243258ed1099a1af466b8a6c899b16ec54e853d09220acc0e585310bc5010622c81750081046e5d18fe0808316ec304863b0c86192c52a8a8f14b6206c40b8e8d15a22bcc78082b3063a3a141cd83c31d0613342658041023600560a88629002929562dd870f0c32176433786090c963b2c2298b31146e292c1cd8b4b05662efc52c8fa314aa14fc59644598b763c5422c8a3f1e662aaa22cc5bb08b22b1461a8a7c88b316ec22c4f158b762ad45208e8f06fe1e8a66bc39b19ad355e6ab8ed09e070c741624f01951e3a345688e7b15e53bce0c6819101da02aa76ec4151cf53b6e00e803306753b5e028822688b33a3c22c8a33147e30d45224ed1882a3eb275ec20309dd3ade2748ea789a613446a44e17865e385a0e9c7130a8a13a4275832f03a6352270bcf831c2e13aa629cc530b952bae2a280a115d539fe73f89fe80430bb41778021057a3662746cad1082a2ad2741c42d15691d863b08951130a11344b747619d061d8422c89429d07251c22989649cff11644f14e7381822b4a72dc3ab079939562098c8c804302240108d62985f00bc2108c2e9c873504175423d804a078411e80d29c37124c7bf41df83be36666cc8d489c3302241764e1783ea3522439c873079937ae2da8c349baf375c6f4c4171d993776264854f0a71375e24789769bab0fbc2524dd38a261434106856895270e6c5494dcf92be25e461a89949b43112c6424d99819209026c5c2f7043a0be26bfc97112ae39ec4c04d7980d201bc1c84d778156064a6b1c2ed05de022c6a04d4d8112022c1774caf816e03040df8cae9a93350401a815f05d9350e15988a69a830af415f80349a6b06340c880ed037d34b62478e8893a7274c5fd4cdf84ee09022d3c2eb0b4e16c2662c5bf1e0131465838401153930f618483b2986b0e6c29e4c2f8b7e175c15e84d30b612fce1cd86da97bf084c7734bc988020ff45284bb1899215646174bad8aa2124c38ec71d0bc52e260d882f896e7355c23a4b6f85623e8a5adc53f0df52d2e2a8839b1d0614dc117858b05de053473d4afd8e2613a23bac39b17ea1dd257bcc510b95225e29f889695df144c2878ad787ea3ac2569c0cd1da5226e2a2889a957315443ad453d8e1e1ab42f68639175a3cdc0a6858b0a7a08bc1774a93882e12545f58472952312542f14479829a11e253ac4171a9129ae08a81a30319297e22c852b169528e62df85451e9d274e0f184ec938b133c2764911892634fa47cc4931de123de35886851d99239638785551cee1d6a45fc6850d6122f645e85250a56297a45ecafd0a5229aa2c6c5cb1d021bfc2c68d989177151427448ad8a863d3a453c5bb1d4d17362db85cc91233094484488d89222112426c07b0459205640a82ec908310ec59248398b460bb23e1c5411e9d05fe159811d0f8605fa271c4d303ea13aa12bc40b0a29076e2da8b6f0e2904ce3738aee80fb03947d4404f809e024412b85411a6a01f40ed8ab9026625ac562804f11f607a476085bb0e2a0ab43418fa30b1a337c27141338266095e02783b704ae20de29f883684af01f40ed825711f625ac3c78ab883b720e42a08d3503b520e602788391081212629f857c9083013c1d180d103b60edc18b83f11d8234bc03e808d072e3314769814d108216ec304864b16ae27f2420c96312d212543f141db83b62f3c0ed804f10730e8c1f88b7283b7013c04881da901f1114557468b8a7e20dc1db41db809e01f442081db14121a2c2dd8ec1072e0e8c1db83f10612203c50189ef098616ec2f6861d0b0614547a382190722278a345c5bb0a821a2a0edc1db00fa210441c8abc83b701f4420804f109216ec1cb884d1556076c55a484d911a0e5c760884d0b763c3438a854d0d2e375476585cb08762e242c1851504320e4a446c843154121362dd8d2d10862aba424c07d10822af45568843888a3b2a420c07d126104ce2a181328fc71b9c78588448c9f193c7a446c986423d2c327cf030d91163e2a0857c84af013c3f140918a7e02420f5c5410df505f61918cb8826316e4771407d809e3b0412b85430a7e15041d183b7019e0fc40198031003e0c5c1848207109204c45b18d2f025e04dc03e81eb02fa1fd46d081e9120a048424a8d8a82fb2b545498af714be0c740be41eb92ee26244c7894d0fea05f624a83471c8501f602782570262163c2a083b7003e00c41d1831707e23b04697854301a200cc120853f040e033c03e8397025e05f40c8814d03d616e4304870f0c96186458886e715a517367548f488b1f15041d183b71d820c5c1f88d2f0a8603440198241072e15042a1853f108104c612b804f0a8221242a183b70066007c29f8207006201f476083970b9a210c25a843b1122223409889d30b1e)) (q (ReplayFast.packedGroup 6 0xadc17682c3029a105429f84911da21ac432586971dbe1c9c422841b089a1af4213831906ee3f442e48a9a8837106c5eb8a3c883712441cd841b099e3cf421e849d08be397a20dcb8d14d10b0e15b82ed029a162c2dc82c308362a1c52f8a8488370adc176814d0b160ff4161cbc91469077e4a9896312d60e6c5cc41d38042106c1618aeb0a8a3acc439832f03be24d41618aeb0a8a175c5ad8eb310e60cbc0ef802103a6250c201896c83a70b0c57585450bae2d6c7598873065e077c18c802103a625e4201894483a714ec2dc80210ede17940e941df8a8a077c12142c3858600843b8895714e629fc15b85b9082a0bb4387814d092a1ab423a47718586106c4f782c30b72212c3b88a3490970b0c20d8021125e106c16189e1056e0bb424e8461029a11342488ed11cc61ac476f83771fc10b0e24e84610586212c5588aa11482125420b844919623a22425c84b14960c74605484b8b721054425831d087e3232425c9d314ad0b0e2eb884b05860ff4522839b0db62d6c52342c380420b0c15b82ed029a212c2c5c5b90b15212e20d83fd13c920e6093820505b10b0e1618947130225944b8831d073616e41628c8f10950b0e41c82c307fa250a161c3fd0586253241cc963128a16e43b8441b804228e420d8839128e255c4b28971063a10fc4c0839b1972053447a4839907225044aa88850806257a442c49112ba254c47a8a27029a256c4428ed0907320e41fe894d09220e6c36d87e3129e289c4a5483987fa251220dc2e31a650b0e1cd85b90a7900861618a390042058c5ee841b05d9145e00e802f025d106e0b185af057e12241f781e78766007c0978ef28043106c16181e70042145c41c85d711ea05342dd870f0d5a3ebc5ad8ac294d71ab476848398586079c01085170b761c3c38a8e770d5a3b7c47a814d162e3ebc24985d1108a170c5524821892620823c1c2e716fd106e16181e70042145c51c841b14f22a0c2dd870f0d5a3b440a6883914d5106e51c841b0b761c3c73b900115721e0a20dca3911ea14fc044814d02be106c79f8fb7144e170c02e832d1f0630bc01a4a278a7e170c7e8888d9f6e2cb4773441b8b761c3c30c888d17de106a446c5bb0c12192c771872114ed210e61a8aa88f072a144468a988eab058c5ed4713882e123c766445b87fa28fa010c45b0042058c5ee8713091a1f440e982ed0b5e0afc24483ef0766007c18487831de5008628b845b10862d2c01085c3144e1d524fbc31d19191d563aa8a13080227c23aac5bb0c12192c7718721150214f4248814d073629ac5e58a7a8043210c28b80210b761c3c30c8ee30e4227dc5078559099214e411782ef029a1d524fbc53d09220e6c42289f694ef14f42488ed10736211453b402195d600840448873065e15145ae85ad09d6078c3c54b5d8a8a2bac0ef82ea90e72bac2a288731d6d2d2e22d85d716b52cb602e84cf06760c1c10985128eab16ec304864b150227f41598755141d2bf62d18ee6950314f4768839b13dd210e28b845b108616ec304864b0b862814540814d142229ae2dd87151dbe105424885cf087610a45358ee8944f116c2e184cf0a8a2bac2748eb31c2d210e42185bb1dc61c845088491144d00862a28afd065e008256fca83158710045704a8d89261f42421c5bb0c12210c325814d150328147688a10910b192c4424a27944e178a52cc33509d92956090872c8f073124276451788b6145c3c188f597de0bb228bc5170f0616ec50d88431dc6182438787210c96186447a8bdd091a2f2c50e48f5908623d452a89f31696282a52ac8430b762b3c546841513a7125474448f594e62acc5a58aa090871c4c2dd853f05da13ac15881e30de920962aa857883a7151457e83371d66074a40bc121114d1e0e0b1814d0b76145c304864b0f062e845508cad14e51e0e2dd86090c962ac456684150651145e22d85d70a8a1bea22dca39002a1e0c0f3845b12c22614200899888b7079c3af845b0a2d1fb605f84a48a2f079c4b2875f16b9079e51c80150f062f7424681e70fda16ec0b187131dc61c846288761108a2c142f182ef05da15342b285af0b46145c39984888fdb16ec579876115e9079e00a8bdd091a28e43c181e71d4a16ec3f687f11dc61c845e58e711d951fc62008ac28fdb29e453d8bcb0e461a5c76741e78bf200542dd8a390f062ac455981e717b91e0e0b18bdd05da16bc24488370cef0fbc1d941e78aa2123438e4015802a1d7c0f3897b16ba258a0f3c01503ce25bc51c8961130a1d7c20a8d2d132d116618c82c483cf28e400a875f03ce1164266844f0cee16b424882c506323e546e787618aa21c7233bca39002a1d7c266863b8c12192c6ab45e5829a162e7438ed0899b30d44a944599d4225aa0f3cb5d12c904ce4c0877f12ae1e0c304870f0c9618646bf8b4b029a01044c1411b82423a72020c53f05da2bf415e82bf192d005651c8041002a2aac568843d002a2b8c5558413056616ec38a82ad191a3cac18c845915bd005608d8133087a00520f2c20b0a25005608d8133099a10542dd8715055a18243258175151e206c40b890d17f60acc0f381e5002a229a266c43d15e504ce08d85bb0c120b1418c870f0c3239dc32584cb02663b4477f84cc82672a3c1cd8b4b02663f4457a44cb858a2bcc54e83bd1ac1046e2dd86090c96) (q (ReplayFast.packedGroup 6 0x2b9a2f2c5e5099b048c0058015142d048e0058123121613343c78980899b0adc26688f68653053420b832891ef048c0058a1a90430e6c3ee46f98a4e0c8422a864e824704cc00586f90246208426185b7082e12547448fe512ad1be600581330246175c0f58821098616dc3878e77082e125474282b30df120862618971056616dc74284131541048e2f2800b024604cc26185b7104123d61cd8a749043282c31689348247002c09982b71042048c4ff4821801604cc15b8e190bae07ac50589ff143a105424a85510bc61c8416386af1d2211d408a814d1041048e22181228dbb1b745fd488587e61452439c2b30db9048e505812313e51c9e22483471b7d1be65e589828a630f2473642c98566048416441a790863a12005c0150bae002c37c813309261c9c2dd81a711ea2b520d3c5d7002a002c37c81330e4e16f47a785bb09263b8c38a8531000619c439082ad120221142f182b3088e15747748fa305be069c7de45318a7a3b8c39085e3039714c40e5472789261c9c4b947e39dc61a8c766400b80161f8c09985b70e2a0ab44428873092216dc47acee30d4637a2442c5b7098620ac2db8715055a3b8c390849317961ab4612890690e73094482484b85661a223f1c5b700161be409984931dc61a8c3f185b71dc61c844258845200225d2425c5b7109520ae0e5853c8fc7375c4bb47279312105c76686a30c8a1abc3938f3717960e6c4c581eb12b11be62f2800a8d5b0b9c790441b80b21be21dbc43d0e81002e09980150016106c24e8a2313ea28341cd8493186a329c3f183a31d260edc1f883171a5e288220dc00b083621cc41541cb8e1e1ab47d78b83039521ce2db8873110a30d446a48858b6e30d42ec870f127619bc35681e91f5e05345b782ec90e716dc4fc884b8986105c7778b831d09210e15882ec8b8f0e6c5f4441b9056105c20d85c6905704cc00589f10926111c4fe841306463e1476647f9892216e438e45a789222f2a005c7f9002a04cc005814d0926169c50647f98016053409985d703d61fe424985b71dc61c842d38bcb14211fe62498a130b4f105c2d3400b802a04cc17682b7057e1fe465782bd05de3b4c2b28277017a03340df818f00163ddc113482195a634d23fcccaf15a61fe240fc4c30a71204e0b18bb5091239cc6ea480b85ce0bda270c1e909c12026333861e9007058c17647f9883234d40df812f031202fc00f83331e220f3a3f8c43d1ca91f765888f550a6d1bd60f486f48eeb147440f477191be108c4a64761824207a460246db86422502091c39b06463f8465c869b029a18e409182f08d7b25cc4aa869786463952345c1e90a2117ce32286088b8f123c2d3c8f71f5d14ee35686c08a2316e47548ff2899709fc1204459863a391c1df8d58884f048465d4419831a063c0efc053025d074e2eb85a6802b0054099cbdd02c639cc25280c501a23b4a048c1631fed01060868138804322fc73540159472010401085c7002a0adc0e980910a220bb43f787dd1006204c0a68edd0d623f9c58d4091808200842e38015056e024477c8a0a8123010401080910be62ac2048c0410042171c00a82b70b6a02445398775156502462f98020808328e401085c7002a074c02080910a221fe4213880881232b7c21387f114f1010601085c7002a0adc41c8e1903a601042888025004e36641214041804201040488ea5080229c2048cea51551010601085c7002a109c24885b50ec2210c53d402180420244020898115e62b3415b8a1b05c612741768495186236d2020ca390122010456285b915c610f4265404183a60084020897710122a0c2888ac28083074c01081df0a7e2a34288896b0f1a01040a684190265077e010853b12ba10044ca4091804202440ef89710a762b420efca390122074c0ef8015150e202c200851115c9077e010853b12c625542dc840112f214fc77181338e422082048ca390122074c0998015151e206428882b7156a16e43ba8af48267074c010853b12ca16e420a8132812328e404881df002a0adc77c41df812200842f2849308b212740ef89530d1623d41cd8c311b89179615b84cd85c60b5c176818305ed024651c81d3012200542668a7d0ffe0e6c36d8511158d133604880150922074c2dc84150bca13342888e890fcd179604886db073627ea266c4150b723a2454f40918922008429d845912a6077c266839b0122127465344598b7217942d185ad0d2e373c2e78f950876116234bc4910ec117962dc863a8a770adc29d4511856e386441c8ea70a7e01047ca851109d514ee1728b588a23057c7d9445b840213b20e9ca3903a5109e2278b1b0d623b4420dc14d1fed0b0e18c83cc83a7074c00a82b70586106c55a8ab1154229cc2da839b0e1e1ab4176814d16ad106e16181d3084e106c5798a8b14ae2cc478144278b72292c4158ad08837074c00a82b70586106c2dc82ed029a109c4158a8e884f0e6c18e8fe91971106e2dc8a370e1e0bb4356814d1db90b0e0e982c3084e106c53c83fd1489109e22d8a708837106c1fe8f3514f9106e5198deb14910b0e0e98015056e0bb40a682c30a7e106c4e0842715060ff45274427882a109c5358694884f0adc41c8e19084e0c6427485111d4d106e20d81d30b7214ec22685e51d1e2a1a2f2c1d308360ff429dc5b91d42294a20dc1d3002a) (ReplayFast.packedGroup 6 0x7ac08d81e7030d0f26191864883cf166c3e182b70b6e079c21183c9084e130c27c84151fc913e6484868b150d109e48b8a9d15c60c8c27c418783d6046c0c343c992c2265c46185c712f5061e15b82b10016061c1e48ba1001606d415b8ac5084e2aac20b84950e1d109e15b82bf07f3058c20c43c98b6e25bc4cb84c30826164432282a58fca123421b4187856e0ac449f8a09054a061c2618a2e830f16dc1fc8186854b0adc15f85af0016058c5da849b026e0ba420c84b31b65061e20985a682370a9400585d70df6152c36e86830016168c2eb86fb054a152c69482b103ce0f240c3811b0fea109c7f04187854a175c37d854b0d060f240f382b70df2061a1e4c53d029a0adc15f83c90ddd14f600585a31a52079c29e863a8b9f168c2e74683854a002c2eb86fb0a961b7415b82a50d06257434b896a8d07002c15285a31a52079c15b82b10b6e130c3418187082a3c2419186da8ddf3b4c14b858304fe0bba0f3c2b7057e16bc0058163176a122424c81e68d070adc49843c9803204bc3b542a580160e84152800b0b4634a450282b7079113e66128cb71fc10f2620984f8854b002c15283a1836a202a152c59b00161f0c15b82b10d060f24152890b07421bba37cc415120d1bbe26185b712f225142098f1310a11a0e15b868311a227f449882538986105c129468380160f262eb86fb0b4616bc0b18bb509120f24377818e8a2324640f489988547149c2a882a289f316dc64683210ee107ae0f5851109f2200c341890089f316dc40184f91555144600585d70df6152c28886dd836a1e0a288c5b705da058c28884f915061a5c553411b954e046c72a451185da058c2888683030f130c4fe84130b6e3f940c3451185da058c0a685110a7b16dc20b8495193914464fe89f10a7a14420f5c00b03d61be40da88030dba12e439184a707ee15045ec472382b639ca36ec8030b6e1b7427c8ae28dbb1be434186dc8e1f130c2db8ac712de15442f1884b0e451b764018ae50aa2200c555841300161b74192c3250bc5048e2098123086e0534351818d058e3c7237cc5b7100613e450a46f585c60bda36ec48d0fc914f60f1853c87430e842ac85510d9e2b721d0cb630d96066425383f307ee0fbc1eb845d06be0eec25486dd1cc239640748303080e0e842ab868e8dbb11745b186cb033206cc25380d107ee0abc71346cf8b8634a2364c4950d7b105c09141eb83d61a0e2db84f88caf125420b8c4d0bc514f617282d483d7175c00581eb0cae06d440185d10b861b2c29e8a4f154e2b8456d83210a4e0d1c260855517da1b3c27e453d8d061af456e8a51082614f235ec6bd1206237420985190d911b2e22e84bc8d7b154400a82a30a4e0b9c2e98a4c8d071a0c47946b3817e129a341caa9002a400455246578bae07ac40186570b86284c50888d3002a283a32bc00b0bae200c0f58a131422234c2a882a30a4e173c22e89e48c9f123425c42538b6e094a324c321147918ee55388f314e228fc0f482b3063e0b0a08dc3230235169e2db8873112114f6190851d0c9d061e35e896282370c8451a40158a32153c151400b8236061c00a853d0016112c576455d9eaa39ea29ec11b030e00540058b2515d913e624a84f88a7713547f644f9882e18243258b7283cb135c0f2411b89f2112c08d44f991ee046a192c649086d0b0e3658c5c84a707a415986dc839707cc0ff8034834f0bb40c182d6830f2ca408dc00b002a046c5768abd15fe16e40c385af0562166c2d68ee30e42069c56c84150a7a13e43fc41a795fe058c5da8489091a21145e585e315f62c042a687c30e6620520c3c11b001600545768abd0b722bfc4018ad90a7a072c3fc411b8016046c48681870f1e261208dc187001620ac2db82531186245c261811b0b5e166c4098909082a212c35887230ea2169c1cd89190f8623c208dc00b034e2424176814d1da21ac476f811a834f058c4098411034d094e415818704a6166c15885af0b6e1bd400585b7132e130c409897b082a124434486b10e4611cc2d3839b13321f0c4b042539056061c00585b71006094c31d8ae284a7002c0ba853b05862fd40f485b70bda187462e832506421c3c30c85d90cae130c29c8b3504a615442ae80db0b17025c3088613081114ee00582ed029a162a152c5b7082a0a92161c5b7186a14440f4897a830f0adc2e0882b00160b0c579868301223a3459f81e305da05340c38af50f862a3c780853b1fe5061e15b82ed029a002c0488ad115e6130c40c8e190aa21be43ee8a5b072e0e6c17081f303fe2a3c16b8d49030e0cac1e746838016287c161c82b05860adc3418115100e1a5424984131df91a0e17082d68587002c4158a2f01220adc7fb8243029a08bc2618a1509223b444a586b10d6628c43418edf0c722c4c1cb839b13f615044ad82d903c60b0c62e495b822a3a724a5c55117963c2c29c482b80162ad42118ac5098616dc048882b1555251e7b7840688eb11d44a0c64b16850a8e2db8ee30e1e0a8c37586190af2092c40f458b8b1625ea485c413120f130c2db8fe4920b0aac2c144238b6e23fc211896e92031a5c54348f78b6e3a3a418c54b0bbd17961598590899b2e24069413386460c8451d4123906211d2005c1230016005455681330b72048c0058015099a2ba456484150bca25f41598f2b2002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175464c47bb80ba1f723d6c4410f8639ba3bfc4fb09ea38ca394c2ed0b360bbc0458f4f0a923b4a384c239001518fe074863e8af715ec2ef436381d20a2420486130cc50c9e17f8363084a0c9a313c6271a8d1ad60368069045118d607080728c672ca43e540c78c6a001c3198007151a031a31acb29000d189e0f1822687d30fa40e28626886b104c21a4633951a1e42063c0070926032c06384a50e121ffc0118017025e118c0908d9085bb1f4424980078faa118c003414981c6039c0a440618aaa370a003c7d5103201bc0358007089636fa003c813000e0b843dd40078faa2064225806900d6204440982dd0f46005c011812902ea33446cb80df199e1ca403081a90c6a18cc3008f870cea01cc1a4800685bb01ac06380b9037e06ec17082f30efe36b416e86b51ad604843f746b582ea068c08a8189028a349c30f86b50f59204e3ea881900d6112c6d9481180d601b43ea88190896118c6d247d580da01ac01180170faa1fbc40882e50efe04bc0908d66902301b40358da30fab1f5417387ba8fab01bc0358db71b6213dc40890010f751f0e5f186fe8f070a1417a470d80de01b428a47099fce1ffc21e881887a702941e946b78a8e271a06dc0db0e1919262dd87d48c5b175c3c1462789f61adc7f14007800e055a150c5b9180d0a4e150829301a5139608f8c16889b016c761812a87c7152437d433783fa3eda155c20d0a1d0a5e27484e3192d062e11c82ee82c30474384415184f631ba084c0cd019e15a2013c5bf0a7e009c100882a804f14fc0138109014a07f46af4109906e161c29f802702123b242c282ab08ca20b2084c027106e0cdc2348109004601a403580b9018e04bc0df89250f0211043d1410988d2009c41b83370a7e138c08484e90b5613440a88fe902c200d42e38e5b094a067c43941618112023424441518a7e009c0848469106e0f547bb8fe9093a0ba47158e3b19ca38e41be862c8213009c41b83370a7e138c08484cf09ca0ba40a880bd052e21320a8c2e9041e1924155822482130424013853f09c60cdc41b832f0316107c0b0848917fe03e40ba840b08d20ba42268dd91aaa38bc1ed808102a20374086c0671e3d042641b844d0f8614fc2718245021213ac0138337106e0cbc0c580f908d205d408684f1093a0ba46ec8e151c7205443138f871ed6380c10882151026387c6728e3700c603841f1410d8a7e138c0138337106e0cbc0c584690b7e043441b8890821b04340858850821320dc226853f09c6009c19b8837065e062c084889188d221ce1748db290a30ba42e28c7d0b61062e01a8205010f022404380b70182062a422c2970ac2160a1f1c3e3134d0cde29f83371d7920de29f8efa8f87009c2df87c2804f14fc2df802703fa20ae60184ea815703ac05546c5836a2dfa324c2e900f608a222fc44b0c91009e29f86c50a7e009c2c243438a0e16c2016c1b50325009e15583430a7e20ac10184e5043e084410e833b1e7a00b4013830708be10ec416c4bd035a231a22fcc8108ca38ec7178d5519ca38dc70183e106e613dc06b85ee86870d0c761853f112e16fc15482ab190220ac10184e503ea087c10e844d06763cf41608173060e0c342e284f108be355471d8e371c5e339406e8ca490570aa414b853f0b7e3edc27585a50b5a167c26988cb041e01441748228903f02f45ea420580b604ba0fbc20503ed20567c88cca8df31be400747dd811a1f72409c837105a3c42405ce4b0bc2393a2e3c1610b8d201e25284868cab011432a47f983a209123fac2b705ad1f7618480348f4735ac668813d1b2d1e0e019802f0baa3bd40678fc68ee312542498ad08d6702ec359475f8b761d7a0acc159031a065c0894751883e05843a8867709111d46241848507660584755470f882e104c55546f996ee0e8a0fbc1f70c76049416b46ef821a16c236ecfe114291b6e1b5838319c51a2e27585ad09a2134c16c8683824a00d231dc2b9057600d2316c49313cd113e249862c889b113c4f68a09089a287a227ce7f08a6113c4f3462d892a2a82082c105020e16c20c5c1bf0315173e04d818e8b8f107c2424243823610ec2e382428a6316dc3d1447587e60e4a151c4430d05094e2218ac68487046c21d800b048615043e184bd096a166c40182ed030a0f444ed83a91d45090e121844b0235090e08d824304a610ec00584b5091a1c8c15184a70c76031406884171da6053423a42a38bae058c17685af0562166c29e893f0a62177a129c2530236090c2e788fb0b6e0a8c21f88de8b9f130c2db85cf088622e431688f28b9f002c40185a31a52110c34542538486046c22182528547002c6948b630b4612341768803029a328450842538876173c36d8a05100627f4129896d0546250a36dca05001634a43658b630b46170c0d682ed1006061425383ef079e0bac18c822f126207a462e86c10c3234ac40f468b8892236a324c4430c911a0e2248a448c9311245244243823610ec00584bd056e002c0d684f905da0b640b1824301a2129c25a4243968e090a322c44311fd18ee2218aaa88e7105c1cd8495030e22fc23945c79db2002a2d3c6a3030d164628d8525132116360f4858c8a7b058c24444f983060bb2213c30706b1108e1158c61044907ae28e8b0483cf337c1754187892a061a08dc8f70235061e20b84368237) (ReplayFast.packedGroup 6 0x1b661fa80f1011609fc296c15519fd04de09b810b0ddd12ae1ee8fd4860701a407883fb033212cc68788130606344417f83db06c234643cb801307ee034c13f82811a121b64683430387161c6c800846685fb00f40a8c0e300e5004e0068d1507f6343c17f8d1b05fa15c4685821f0a5900363cb80f10e9201a41ed80670ff6003400983031a26279c1f8815109ee341c14080d30332345c2558e9713c90546078806907b610cc67f8d17032e3d140a882811a16341c074861a8ff71fec4f3cd1b05fa27923fdc0f10e920f6c3fd834b09ee10cc6838cff1a2e0a040cb83f71e891fee3cb80f10e9201a41ed867f1eb63c3c34889e713c2342c3fd89da93cf3d6c348874907b60fdc68b84ab13b6279668589e1844634324edc0e90aee10323fdc4ab1a2e0664069827f0502342468381c909ee055a3a4c36d06d20d846608d1507f6343a33bc24b051114b62798d0f11d60d9461c87fb0a590c561f783148cbf088468642fd8e920dac2ba80e907b619743318f5b0c2630e431f840d05fa0c0c24983bb1a2619dc68b42358cbe08d24e9c36106da33b24e3c4571bc1073e0e7822c93832704127824b1a41270668e824d1b3d26461e083bd1a251bb607186ed0eb1261e65e8c9f09f630da4bbc05d068122e602b85bf061222e23acc3bd0eb125d64ba84f509ee328a4bacc3b09e630b2451c0571145257e465836b07062cf24adc1671fed128e447812110bd030625180c101a5252e028807a928b0db41b08cf092870074019833e922f132474f490d921a08aa403c4131511071e046808b01120bc42d78488818b03a40e340c1818a03040468089100d24360fc82ae9217093c1268d74921316dc786490391ce030a480c2e51e2d23de1b98e4491e7151475947979a9a23a43cb48f18436144a477c5a31ff123b61258d0a91d7341426e8d0e91d33534061473581160224177873491cf022c0448bf091bf15041e8455b8a8a156a46ec03300620b02465c8cb1699236e12e8f8a899b13344b748d98b7a17044cc8121158d233e0788c60917f0db41bc88be919b17742c248bf917e327a465c36d193d16462c889870a3e262a266c32312c10a4e14984cc918f0a7c25f48bf992a017445148b9878e0d02452c3bf0ea5228e2df86be914316fc2de889e8ed7225409088648e6304542e0876b0e61227e55e8ac70a322b0244ec5bf113a147c2928ab6913b16fc55d851b157d225e0a8857c864f011c193454f8992153c28f8c52862b0c5423e8f109123041401a488b84760bc2275c1fd0a8e13aa0a8c3f702a113160ce82ec815716fc2ef83cb0a8e3202025c04b01550cde2a885388637151c19b400984a2004c00486411eea182c06d81ef098a0c6c65448838a8a13ba43cc103020e1212439c4431581035e06b807290db09fc123465f8352183432f48519996050c6d9484d87de3da2423c46b02d920de1718e9a905b0c0c1f0834a8413067c7a641c7838e092c104430d806600c4160830c90330134097481381e206fa323cf4d027202ec00d807a87db0fb4187816e8c2b13d47be86470c2a14b23ccc3690f31204618486768f7f14fc5ec478382423e22322c0e11f2e01ca196c32d116e191447887831d95053e02e814f040d1e0e322844b11e11d661ec84088eaf017410346458c8a0b9c467464591c63b9c2e188eb1d3610ec2cf832d116e104c32288e708ba236409085210a3a0d1c47788e9087214fc27486a306323f3a322c32d1c3622da196c32d11e2128447482e51dce3a6c2e1843b11d6147446c85d311ce238c2498413064a156447644a185ca080457e82d4865b0cb4475851b0a3e23a4477853f09420c643d688e2865b0cb4474852511de233c1d2c2e11e410cb63ab87590402133c27683c3063223bc29588d9066a0cb431d88e305b2045422b83a487630fbc1d845cb88961912298c8790b961e0c29887bf114a1ab445182e7113e155440c82850536211c40888830a8a2274450851910263fea408c3bb10320a6c2b782e70a963b9c74d85a30b3e13b417b886d07f60bac1f282288f7f14c444f85cb0f0621e43df88a30a3e36823dfc5430a7e211c44e88a10a36204440986ff0f7d14c62e588790a62150c29f8847113a2044790453190f2172c3c1853090271b0c75681e910b611c44364531914640044528531113a133c27683190f5a222a298c8a50a4a14c4452478390f2078c41b889d0f06227c80088a51026228c2928e8109862282409c5430552211c17a881185c21e3c42d47838f06228c2a182a9108e0bd417082e710b6229428d858c8f0713042aa847b0a321b0c74086eb114a15e417387828bd717ac27e47df8c6e1c922e5c8790b961bfc38286670bee204480082e7113e1f7c44e8efb114614642aa8bf68fbf0b9c77385a30b3e3be427587df10b5204643c88a51d16172e408884710263bec451884d114a172c4168525113e3edc44e484da0020b9c773889f0b46167c75f84eb10b622740f485191be5204e4098efb1145204e409889f03c6155441688a505ce20dc44e851908f61b0c3758bf6906f078c100878b10b520b628f85ca9027400473a88a490230a6c409889d10322044452481985ce0bd2408c5cb0a4a2042409c29b03fa09bc3f788a50b9613ac267889f0a3e20462c288a28fdf400417383e504491f5607488cc8f87)) (q (ReplayFast.packedGroup 6 0x22c44e785c9129a1e244c746cb932a179c20089808d4f179c2238980816b066405a45e78bce2184395848d0bf625aa2f3c6a703b6265c2f390011275179e4a6872b0bce26542b1898f0e36155429083471cb91a9e35381db0d96265a2f9c5f3086d20d61fb85688f5b170c2678fb717be2bba3c6c1310dd51e26292889b13111d962a48f4e8e5725ac25a843b0e5618ac430472b89721a9e0da893a8c8316fc7c9462b882613962dc84e48beb047c2fa8e908bcf19044a684490bce2574320894d12d6104c4fb45e78bce150431586fa8c8319042f3c5e7132d19fe19187410eca137a2f3c8410bce12d2320c5e716c518de0fa867e8c57175c49345e78bce15f431b8997091a1534315843b1cf118ae3c687890bce18aa31bc5e7091a1cac22e896b129a18dc2be854d106a1a545e18ec513120c647e846378e5625ac209845d129a10ec246898f068e3bb435186a7058e18dc320884917862622320c98f08ba25342f3854d0c82130428e84fc8e57154c2f3872a8c83262432088488e5715f4320c3f7109d18ae44b84bc8bcf123429f89890bce18ac4cb86cb129a12f421d896b08263cbc5e1462b8a82257429f898912d60c8c3d645e79276068c2a188c10a82257429f8989036a21844b583230826047c31542b58a8e0a6c395411987ca0baa07ec339067e015c1e8404380862c142ac8b06808715442aa8b02801307140328251008601fc32080091eea182c2f380fd03da0ad408c88a693cf16dc2dc8a428fbf130469f87df1f95225e44b85849383016c19f48099012270468f49e581ea06fa189c8dd062527860d285228abb0e6c2ae853691db04746a148eb87b61022009c5070026076416041338266291c18f8a7a91070a9c17d486b823a048443a48518662220a40ccd231b75203e02d8d39067d202604789c11b3a09446d447fb86263ac23cbc01d005e04aa3b1c0bd10d51d2601780331db6156c19f46ef824e049429d46ed85a6312236cc6cf0b863ddc7bc8ee705ca04b436bc8190206063a251c4a3023e04744b4405981da02b202ac05900aa06420d0c1a105d505b6081816c8d530aec09c4523823a0514404879a8697170477382cf0b6107ae1a58ff103d614a42918af883d73fc458084db1fe207aa33fcb7d09d919de0938150852f0a5c2718b7d192e3af20aec54302b9197e27685ad05b119662678a588c8f152413a46158c2a047c09088628c2b224c08e896c88af115c40745f1811a0fbc635435786ae354c69d824b1a9517be2498aca8ae7124c56745679b6635a40a08cca88ef0e6c5f584768a5b21446ca4161856605821f5c54900150f9e096881486af0d5c709824f1be10d5e128824d1bd90d560738876869729743548a6114dd00360068cfe82a30adc16c403f807e0de40a84343807e0de4376430387b60dac27b89db0d223d6c7c3876284f311ac35941c984f2083a0cfc0d1041d00360068f4c83370bb412341558a06142c2d840138a020d0a006c155198200341af819f002634420aac00d033e3444067838106f20552006c00d07ba0fac68b4013819e02ec0cd400d801a33040cf8d11019e02ec67f80130716066e758807d803e01ea009c07d1a29003600680811a02066c67f400d839200340098ffd1a0d072607180e707cd0036278819f1a220724660800d1a060c0c1c4838b1a1e3454257834b033e34441f680131a0e01944c885f1080d0c0e0cf8d11019e0d6a0e4c4f1033e344406781c906ae309c1838d131a1e021418141c989e207240cf8d11070e343c01f8bf9069702141a54303807e2fe20cfc0131a0e33fc0cb8d0301ce0c0c660836d07b617bc27d8d1b19fe065c68180e70336340404080131a0e01940cf8d17060633041b684ab0ade0d52181ccff0c8e0f6c67f819b1a0202040098d0700ca065c68180e71ebe3d6c0cf8d170a5a10cc68a407d860601f468d452d86be0e3468c86d71a1d11fe63a824687d7067c67f434b87da344a009c0131a0600340ca81991982340468b80811a1a085c1098d191a163414070803d07060d2a009c01319fe34340cd819f042e340468b8d191a1602041f5806307060f7474b43eb99fe067c2568d1687cf340c0068cc086970f745fc43038392330406780cd001a340c67f8d0d0336086c11182211a02341c6858d05010201940e280e50cea186c32c84f108fe15bc2b3407d832e340c68681431982066c6808081033e345c1f58d190436088c1108d071a16341427a807c8393345467f8143032e340a009c0131981055668a8a291a1d012607a8154806f0a041fa8566801b0034009c21b1a19003668c80f11a0e004c0068d1507f60124688838b0db23abc6308d09003e00dc68288eb03921852024c00d1a2a0c0c68b83fb1a1e004c6838d190f2e03c427b836505fe0f9c1a5867f1eb63c3c3488f6b1a1209fc67f815507e2344c4f08d0b01d215dc3ac400d8ae6004c68c879701e2003468883f50db2342429680131a0e346413d8d0b01d215dc32f81c91a1e34144758049049619dc7e281ee8c2b3dcc2788f6b0c82182c68681ef044623b2009c0130ae70fec68a80511a3203c403d8389001a3442009cd191a0e346c6878573002634541bd865f0c29004e68d85731a1e3464683801306ee1852009cd1901e231841c580131a2115ce68c857313c9185668288eb0c29) (ReplayFast.packedGroup 6 0x2e64f480b91b411cde0ed89b08a4730c47fb429d834a111c291429185220a74069472f81c62762386c1db14dd089611482250dff03cc03d46fd91ba1fea37bc79705b118ee153863a800f001c3d046ef800e265220fc007083d07ee00381fa8d6b001c44b46a1800e1f6a2f8c0070be11a6600387488d17001c7ab453b800e14ea341c0070ddd19b600387ba8527001c14940c1800e030231dc007139518de0038e42852f001c14b4633800e3522313c0070d15189600387dc83ef001c0fb45f9800e18ea0e5c0070395156e0038d408a3f001c6b144e5800e156a23cc007192d10ae0038c6e87a7001c58443c9800e2de21c0c0070ded034e00380d2806b001c01a42dd9f76046a152c39b121105865378a3d0802296a094c7650485032e05283d303220e5c23c40c98b821f12063c549014a09ca05cc9eb0a4a27b2037c39b182101b67288e4908de376a035c7550a7901a652483c914c501860038636804b06240964023800e049c341400780c2001c17380230192001a011c02300c2001c3198025199e1f3c20986f50f9e01840da84e50e6d009616e800680470184003801788761fda003c007002e362c0304017802e01840118025025e0b8435a402580c20094152829b0172005c0038d77000e01a403680251f923f6c0c94007800e018401281b508c63e62034c02500c2170403481b5018d01a60358069175e2e0409e8b1c80db35e4003c7811f9201bc03580690eda01b400384690ace395c2ef8e4107023a943e7406d804a1e043b68061036a10aa012c02500da032c39785f90e71032e73a86ff058e112c0b088070eed009600b802300da04a405c82a500c20a6c053806b0ece1d2c3c8811d001a024c3f380250f0221447d28d64804b0a94030829b1f92005c01282071f1e2d4a036c2a500c20aa4037806d05c2189413582d711de147c41e88270d32032a28fc2a500c20b8431282db00da01bc16b88ef0a3e032a312c023002e04aa1f4c2ff07d1147e10080610552189c312851f0c4f146c292882e8c4b0184154820110450b3633682cc854b1dbc3da870d0c4e189437f86fd058e1a847cc846300c210ec3bb8413100e0a9439746278e1a1ed403680691f3210ec313462580de01a43128e6e8f6b1dbc3c882b3102e1ffa3b7c06100da01a4170822a8e1b1e04386876d80c2333c49282e10bf21dba386c06d00d208aa319c92500d6008c00b812f0c662c3a382c43b183917d62dc85f48a3f147c40e46998a4a14644194647814a191a319c1211ad1161e34c8e90885701ac03484650a5903262e982dc80c3161c382842b00c2032405c806d00d22434319470580c21c143e585d3018d1c1621587c70e1a1f0403080c9017201bc03680690c6608ac0f182af03fa1ef423d861d0e0a18944e7470d88561f1c03080c9017201bc03680690a2a18cc2a6822b050a0abc18d81f90f7a1db438687ca8edb1b3c063470d8a4a2bda319c0610d69173e2a18c98819701ac6db40618b9e0184319876d0f961ed43e086330ade032c06485690e191ed62b780cb019201ac27885550a3e15ac6e6476d8ade161c06580c900de01b4367845d0f8215ac2aa8e591c1e13dc73340618c6615bc2c380cb019201bc03587b50f961b3c3b687c10ad610cc03047b588821ee23b6c6330b0e1b3c3e08d3f0e420b1c17287b9162e1db23a0c4c10a32137a319c7c70857173c31987cb089618cc3e58e6f0dfe0b1c2c3806f00d21ee420987410eda04841c8831908551d067e485c10f8a33143da87410f7918ce2c3806908ba21022e7c00709261f4431941b18362173a3a8cfef0ea233d24cbc3311175201e08f8806917b15c42bb8e268fb322f457f87d9160d26560448af0931f124c24a8970931315147db4981860e0e2405f8eb092d70e6c0be495d87b20efc2038f6f013125362a18584928b105c4fe441f8baa16c420f841d006920666918819078234921eac54907a924ee1ef85750819249e25e8199096924567388af5087a2b1a0b4c3f10765044e0b4841f02251e8604587a09217020433a48c1877a14da458c0651b4d2246034804d11212286485800c913b245448c85191225226e225844714b51b1617086c490c306741f78ef700623c9a427c5a30b5a143a425c3d11fd60f32424c0bf019e06e206dc0db1e763d8a420c06f0726161a0fdc1f103f600d20ecc1d9058205523b5c76b023e04744b747df8b7216ec49847bf9a9a3b4a3adc5190fbd1d461b589448c7f0f7c31f46a7805e1a9a121c4db0485046e26d811a87c30f847d342fd87060bf201bc509006d1cae2a083cc8d9b227445040d78072035a365c3f10f55048e2218122847b0af411e423187be08c2353c01b0ea1069e15b81a68bcf16ec42543c780361b3219ec40b07a1073e0e7822a80af015c18483c706790e061c0836913a50e066798375070233a21f5c3eb127516d63b2800a87d7179c4c0844707d6265c35386cb0b6a25721f5c6a7132a179c4c083eb080225721f5c3eb082625aa1f5c5bd0bce26042498ecd0d0a249c35d8f4f1de20fac4304711854e06c417d45b58b6a2654388872a8d4f1efc2a685e71302210443086a7092627243ad47bf90921efc4c448498d4e210443085e7130206942db85e70e7a2602420c15d0bce002c49347898b863edc1098f808de30e5437883928e57))) (q (q (ReplayFast.packedGroup 6 0xb842318ee70b42041c12d86f501a626d41d7848884b706ac37a410785c20aec083825a869b034c2ef834d06fd041e17082b908c612741008f17020e13ca12dc2e10576096a1bfc7a50a95096e1708db6816b0ae448183a50396040c7fb80b4820f15cc6da40b5816a0e9417081071e2e0dfc0b741078572096c05a8903074a072c17081f904020f1c1538295043e17042318fe907721c5c2458103020e122443c85f10a59122e7f484631d8212740ed89dd0ee2226a05ac2b9043e03241c982b9091602d46c54573892617bc28c878089e715cc6da448b85c20ae448183a508c63c5c0e58103020e07e410083c706fe3a547ef848b1b6e08446da84f30bdd0e9615c81ff11e10ae61d282b88d270b8417a42b985c20bd406482e105aa1a4c2e082db0b52168c2d682b91206224437c8ee708c63fa40ed87d88fb7158c7338c8500851be61a7894c8d270b8411680c905c20b5448182950d2620bc26985a31dce0d3c23183928d27032417082d50b463b9c44284630729197e630807b009a0b6a19dc33b05c514ae3ed8aba89cb244c293891889a70b5411482b9041d0dfe75a86f486771a4c19f432f88de33da17dcd9b027a35b2171c93b06fe1b12151c5d50df107de19c88ae82af264462b8d88824f00c419f4125919e2522064c12505c2032417d82da824b0b8406482a3024e3de4441807a81930a8c064812505c62ee4230412588ca032641b82a3124a0cec17080c9065e23cc0fb40c985c20aec2b38125124a1704151833b05c23b6422482bb00ba0cfc1848307061603242968183091238ec0ab85b50e6d055e24e8cf902ae14ac2b9412585460cec17082db024a134c47984e489a72494170889708e20cfc349873686772494151845f01920b8476c889706762c940b044d189da197c26984d1004524961518ed9124a0a8c22f85c10b6a1b1439b492585463b6422f80c9115f1b140ed81608d8b25141bb892481930a8c36288370546009c457845f06720ee406448af915e0a8c362c6c508c122be151883705c2057476c800b115e1cda44dce5f1cca14cc70e415782ae33e41b78e308893112444d493b889224ea4a6c21911dd0bee10f88cf05f513ce27984f509ee38d2279cdff09e638221fece69153e0ff457a49499ef20b6a4a2ce4d070633b234dc05b0f790a8e1d282a288b700cc75842a38d362524151894d08ca116c4a2494d85c23b9c69985a3036e318416a49498d360b84151894d08ca25224a6c69b0eaa0b847738f170942168c16a82d703fe04ac018833f06b21d444d749499c76116e0ed845a928b0b8471d493b9c9a24961bc8cfa86770cec349c3070d251fb6018801f02551e763ce82da837702f406681ba8ea31fb43a848bd84262bba457c8af07060ddc67048af99ce0de4716415782ae149c43fc49515b1055e24a8ae48013071400481568e8f22f473385751c491a6e34d843b106e117a34dc2e10d36119415d8db28d370b8c15d869b0e8e3c5c2b18a651b711d1e17182bb2002128477385a305aa0b5c0ff812b006227041ac8db71b5e0d946d8469b8d3621fc5238f2d023e1a7c311814503461bd234dc2e305761a6c80085631e6222ba34dc9251e5a1a6c30e82e309423b9c2d1875505aa078c3a389d4924b0b8c15d90010ac634ac6dc4573892a15ca45fce351c1213dc71f47d9808622fa22dca6d160e1f64290845b1605243602d89c111e300c409546db8db623da442c8f105b5191e6dc85751b5511fe39184a70abe2212063c647018e09dc23f40cb8ef63f8408a80ca8f0b105c3c2490988262512395c0bf0de11a66019829f03f6150c39543f98d320fe245fc5631c7920e649381b887a71d8c1e946278a7e20e431341979e9a08240cb84b882b304e47a6810b02b120ce38d84b882cb00a40b241c7838e20ca3e0c0e9127508d601582348f330d7c45f46a781ce1e62272c27309c91a6601886a684e713443e041c38bb609d40e18272847b00ac11e4235803a1a62072c0e5046922fe1c188be90e7112c43940ab81da02aa3c2c5bb0f091e661ed879883ef07dc41748f79c5a0d84719445b85c2133c100845b04d623c602d879c8577099409c82bb05ad23762a4809d135121b643685148d6b150476486b48143028402f489783fe016c16d4841887612f47f4474b8e9611c232cc8f1072118de14a87a683c3082c0f040cb8632032a222c77b16c20d74768423b9e9a065c17b41e184760782101c2030cb11106222844112c9147e1f2826e82cf059c28f84870b5e131228fc16709110596018801b0c6e147c11c816501a520f602784868bdf12542f7445788ae146c4e34113857e044a413c82f03fe07cc41348338ab6200a417c2d505b6049c2fc4827804617e416b4823865620761a78390902f3fa43d14807856e11c43ffcb4705d51bde15c86f68fdb23dc1b5837719d11f9e10089888fbb04b400647db863a2a523e8c2c912911f3e0da800a8f9714ec28747c7817e0aba3e0c32f11751ef6082812a8f77133c7c0830715dd1b9e1cb86e68f73312410284ec8f6b175c16e47a18bae03223c8c6a1044d1e0624a8ac88eef02ec3f643b7858e0eda395c23b04dd03f62a080fd0e551ad625a86b509791dbe02e8ed68edb129c25c4767853e25320dbc1b711051d5615b8ebf05c21d2e0ff874985da1fd439cc1030255) (ReplayFast.packedGroup 6 0xd3c175805b09f2042421d811303b6048c4fd8a15145e0bb420b839b098605342ae817d055d044e052832b07a904260898109136e001c25d4123957a2b6443f812280b7076c2318fe9093a1dc46e34037814e07e40a882b7017200dc176873900ee016c1c841138a2a086c1c940b189ae078201bc0a703f2054408a8075056e175c00881db05ca17040e58113042e00dc285850302aa1a6c3de841100a609d42a48a0905da02c40f98705096907ce2318fe913f60c8c4054113802201d417281db039602e41a880a703f20adc47382eb022610ec1c58387044e0a4412e83d5141227ec51782ed12b605344b58a14822702e405381f9056e044c0a841cb957a17d4455411385da1ce403b805b0729029e00881db00ea0b944d58075047a0b3c109822103fe07cc16980b905ca004447382ed05f630c43ff80cd1aba14541a781cb0226129c0af85151d8202f40ed8763014e0b641c383cf05c50b6625d81bd102d08f6008807505ca076c11e89aa84af01dc113423d802201d417282d10172095c11e843b02350b460ed8a24847b0adc0a8800b09f205841688079047a14546ae8835097508f647381510d060adc1a78351004612ec262823c85a3004415b815109f2089c0958393097602441a884a684af0adc0b081510172094e3cb82ed0e7201dc0f3822682c3159417540c78896094a05cc011017201d41728381056e076c021856303d60bb46188dcc8173058403a82e501723ddc11182210436031c0ed825703260b640d985a30b5a01ec00f8aee84af3ddc026807b136e145412b86bf08be11941e7874714de2a7c22c8ac6818f004403a82e5017208840ed80c702a226aa063c01100ea0b9405c82210436076c7bb804d05a201ec05e80bb017e26dc1cc8515018e2374399844d05c720644fd40c78a2a076c4d582eb08b6090205cc5c101720b8c19d81f906fe054416c85af0b52168c063833886ff0cec0fc82e3017217044e083390066152405281c30bbd0cee05c801100ea0b9419d8380869b1254091433b8022076c03a82e508be046c51242e385c601d217dc0d10f4d056e105822681730bec008807505ca056c05c42fb80ea0b9417d815103fe004405c846506750bee03a890d05c7004417280b903ef1194171416180ea0b940b0846703d611243ed416180ea0b9400881f70446088410d82fb02c23ddc1a682d9109e064c0848812869b013403d846903b626dc1a642fb802201d417281f7044205840ad873682c3170415b8151009a0bb439c85b502c2076c1fe42db85f633520fbc07505ca00441c0807505ca3fa423481f70022170415b85b505b60b4c0de84691fd20bb461887a285b701d417280111fd211a40fb85c10b6a054448686c503b627b216bcc670af909ae028863d00f5069e1c681c882b7219c4cf811f04d501d62e0807505b60dfc16b82b7115a0bb440381a702b6058c068876c86ff0dfc16b82b700ea02d43f082ed100e200c0ad80d1094e36d42b185e11b710dfe03a890106fe239c15b84710fea209c3f0826509f2201c05e820d1aba14541a7846518c214b216dc07505ae0adc3f0800a826704cc29542d78022076c4d58e9b1dce10ec2d182db05ad0dfe00881db120226aa170c03d0e5d0b6e08a872d133d0b5600f8033011a107c1d142b9898a1292157c551158d09ae4d189ab133e0abc2948321085e190c38385c8824b04941358abc855f26ac229899e839308b40e4822884d70c741908a96824b0c7c1908a7c80eb0dfc03a81250ba600441c041b7907212f2092c12503fe0e940db80111d3610ec433862b133d06de09281f90402118c1358fe91b65049603a82db05aa1e7403b8011037a099415c852c80eb0b841578125097a0abc32f801100ea0e943ce8201017e11944808ee70b460b5c3f689c106b606dc4cd43a5856e1d22157c37f055d0d2e08182ec817302e44f642af86960b5c15786a90acd0d2e008834b09420e060ed89aa86971fb415789c11d361cdc17182af855e0b6c16b85af0b52168c2d6834b08c90abe232890104ca128400882af13350b86170837f856e1d2a170c46105c10d367f4874713bd0b8600881db1d3626aa157c2af1b6d0aee06887c6855f269428e89a2854316dc7b8416181720582135c3c7027106de4d289a30a3a23da095c0cd01760aba05acc3105d900461708f2105c202d40db80c90b82004413587a905b60b5c48181ff0b5217e45dc80a710620cac1e783a9036e0bd46c58295035e034a008c2e1016a2ee415d82e10022087c17a40118eaa0b8417a82bb016a240c0648011096a0a546c584750855004615d81ff016a080417082a10192174c2e2812b0b82076c26c85630086004408242a1857602d4064843b12060b842e98295022a06dc6c581af01a60d441c8831903b60a844e142bb816a032417085c11d7e16a42d185ad17721ef403b82bb05c208b215dc2e1016a23a406485c11d7e16b42d185a917721ef403b82950d3606dc17b81af01a60aec1a884d285770e4406440b585c202d415d82d70b463b9c7f484631b650ae62d18ee708c502d61708f210169096e0ed8770816b02d434941ab80f20e52083c323158d02d615c81f9016a002c48182b9016a0e0406482a7052a087c10081f905c2170415d81070fee3fa41dc852d03560d32083c903057202d41c082a7052a)) (q (ReplayFast.packedGroup 6 0x1a3c7ba8355097d03de00087d71bfa0f040478c2b185202fc70384d7050a15dc0d0838b19ba03dc01c84b3093e0d0c1ef8e011c120fb423e84fe83431c6c3fd843d0a0a160a01cc4d701aa381c06b8577188500060008e05095a377c07880f50455000670280011bfe13cc69e84eb1bbe03c401c81a11c0100e60788cdd00720f7426b8753017e0eec1e08c3d1bf913ae03f806709ae072c2758cdd01e637ec27cc5771c0d13ce07780eb045513ae1aa813d1af50d5605d80498732368a000ce0507ba135c0008d3d01d603bc6fd835519ba018c1ee80d50d1a242c6d18c311ba100066d18e0507ba135c06a80bf017a02dc0008ddf01e2012466e8dfb007201cc303861306ab276c70341a199ba00e41ee84d71149000603f8e0507ba135c05e84eb06aa018c0008cdd01e637ec2798e0103420924128824d1bca2d1c6fc44f380c6337403c840a89d7135c06a80bf0d1a101c1e083bf1bfa3804514840b1c060e240a18cdc89af02fc1af84d71c060dd41b48dfd0e1637fa26ccd7b09a6380226bc0bf09ae381c1bb8a291bf9135e6ff836b1c0d134e0ba81791ba2040c7ee44d19b4604f47e18d7a897f03646bd44bb974e2e942ef44aba0022aba253c5631c7d1296287851307ea1eaa250c5c308c9122e20884890e1d11fe3f9899888f7175c2c48ef688eb1c54156879e88e311c45d08ac088e300444c944698aa22a42233c1db0ed5116e00883ea876312041d842d1930614644be42af8b6e0b4214bc29713190246157809088b3076c297445383b6183c29744518ae21022226c46b0939112e54d8d3f153d10f621e870c8893105c24a88c8887b10f452384490886048415987830c3e05140d182f713d5112617389ea888f133c2e188bc887b00444a741098032042220fc6d703250ff643d81a514310f8e43e81a514390ba600882e887ab002c3fc41d183a2004410343c78c8216942754325887a124c2098324877307a443443af8dfa3ac21d4c5bb14cd0e961b088ea8657064c1958190824f006c093407d86b60d6405f807c872b00bc00d820686ff18542aa84a286970fcc25c433b8baa0f8a195c19513c90c7e0a8865312210bee1f6842707990b962ac871c85c7123c2f942dd9daa1dea16cc24f1c210b462dc85bb12cd0b3e31283d0857b2c7c39e42af801a22841288d7c85432ad40d28894852f266428c899284d712fc19c875084af124c3ad4253930a11444b7402b805600d211ec321063e27ba102c103040908062ce89b283ff040420c41f985da0afc20c41f38ce61b420f0c9310b1a23420ecc4c103d20a82015c02b0d31071e26b81c680c3007403041d780220762009c0110025075600881d48397039c25541c7857a0782030c02b00c1068606e895c82fb06d47a041618b7e20aa0aac22f0a9d054622388f8824b024c47f405580aa3bca091c26b044d044e23a86f0821302dc03d41078b722802034c12500d103160838a9e8173110c55e40b191fe29f40498894814f1d1455e4091914235ca03ac6a1097d00561fb84b88023004403a801505ca0e02011c2230b09005601180150bae173a011c2b711ce005404880230402189a011c0150122002c2e08023056e175c03a82e500220b4416e843b014e06841fb84b4814f005404885c10bae002c008807505ca0b4416e843b11ce117c2c1875d072612d449383f30d4102460118091056e068406882fb0ffe1bda048c075002a02d403a80150eba008c15b88e70dee046417d80910f21008e2eb80150b823eec0118015056e239c0b0800b014e15842af82eb0d162d1c12086770066071c23f40a7802a008c15b816111ce1454053890506a2211439180d2814f005415b8161004601d417280b500161e8428a8733056e239c0a8868309f2143c23285a1096e14f423f4023802a1d9c0118015056e058405885610abe0bac5a380a68163005403a80b1016b08742c140b18046005415b81610a2a0d44053c151056e239c37b82ed01221ce43508256804700542eb85c10046029c0fc829f0a8609d40a88f7700a6089c28385010f79029e15b8015004615841758b470dee0902011c0150b8222b400882b702c2145403a80b505ca008c232845f05a608843ff87630f45024606687a680470adc0a886f70fda0bec758401580ea0b9400881db146200440ed807505ca26ac0088075056e005410081db05ca28bc2a88023145613240538a09016227b442889fb05da02440a68821142902c600882e51412239c15b845501620c645d886e101223b7c36e40b184021342053c01103b601d41728023002a08040a882b7014e27b4058811904a502c61008151056e239c2a3834b052d029e00881db00ea0b9451780231456132400a820102a2045415b852105d608bc19b86e10c421a1c7e5836d06d2051a011c01100ea0b940ed80150402054415b802309f22824401834d1429008e00a831b056e058410089c50fce0544129844d02a10056008807505ca076c4d5801103b601d41728a31002201d41728023002a092415b81db0086076c5178a2b144a1f243e68519014e1c8439286c30dbe17dc23d8ddd018a15e2053cbb11a7e1b7c375805b8faa15e200ac1db14620b440ed8a2b145e005446b403783ae21b2011c01100ea0b941c080a703f2004405c807505ca239c15b81510a4602c401b80910046) (q (ReplayFast.packedGroup 6 0x98431685d50bae02940bf8247001e03441d1417f84c23c1c33e40c1810a01fc041802104c23e7c5b38c4b1f3a218425c4021802206c2001c02101821fdc22e80c9000606d40738085010606c42eb85d504c20e9c1da81718b66075a001c02101821fdc22e80c902fe0204001874f0df5000e3fb845d019210ec001408182e20982001c5bd000621c4040807f02422e6c748873f0d3e18c45b5417f804203043fb845d0192020403f877902fe1cea0d8c0030df5030606088290b7e06c4040808510e2203412a864b16ad09560608829013a20fc41d808501061b945dd40c1836220ec59c86e5100203043a68081010a01fc317864b16d62c443c987c3101903060108fa105361da40108fa1050a021403f8083055220fc12a86510c322eec41d4021856a030400882b9010a008215cc77d17421faa15ac0c1103620143fb843b01021b22060c0c10b7a21c40d8c011000503063d7883b00220ad43a6881b010202140058163031606c415c883f115a20f42cd8be7098a0fbc06042b982c6020403f856f0aa210043f480a500d60bbc3658d30856b0ad40088792856b0eb440042ad8022246a14bcb8f0aea2ea213ec1db00d109ee01a855b111509e6233825f97222e4c2ef425d83b62462129c13b041212da0b5c29d02d5067e1ac835b0066067a11fc01101b204840ed889e8467149423841078b6e041a112c38306ee33320a8c1210cd104c609886b902a105660ac8185109105ee267817a840f09cc3d641f399a60ee20eec6430bc905660ca815883af175423d41c786160cfa0e0c1f1038d018601780608343076c4cc41778a16075a053c9c7014d055603c872a8197279c5218715055a00443e84017926a005c4c1815d02ed005e1f5893502ee005c4be80cb130a0c6c15a815512fd032e0bb801712fa24d414d82b503fa1fba00bc1db130a068400b80cb12ad068626d856f126a0b44800897e819702f40bb833b12e2110c2d380bd02ee0b1c0658f2d10b5005e05e84c3126a005c33f40cb858e1abc065417b8b861eec276417782da02f4005817682f3105c34441778bea216a057cf4f00d6058c5f080af05dd05b6008892302d72e8405e405b8e821b0c37586c11cee155402d8d3e82cf2d3464f836719290586461812111fd05660c283d282a721ac429414183b611c2010c0210e2504de2dd8608821b11743fb40fb8aa20faa07cc49514a503de0088950813b14fc2c2809d043a087c0b98cc481470bcc174409d8a7e0582045c1db0f61013e06780bb019a06643778fde8057027401585d50a82326402784810bbe01d62cd82f08057150404e802b0baa12042ef85c1009d00ae2a0809d0756022c4de802b093601d2015c02b013a15044de827d0756077415c409d8a8217542ef854107a2166429e802b0a822eac425402b8a8200ac0518167053e03dc13a826f013a001c2c040f7814615042ea85df02d6097c1e840a3805615042ea848117c900ae07b87d31e36120c20e88df014600aa07bc011009d0106132804102b103ce3b587dc81db09ec2bd856881d7012c20f40e79eee107a070c4cf09d228a43c440cb882a032a06ec033003e081a06cc591052d03560708233007a193205fc5c3111a3cfa05ec0bd156202fc06a8ab313fe16ec2f684ab0c7237744dd822f17de0baa06ac9ff0d5a02f205fc01112c902f60ed8ab4812f30c41048096816f00043bf88be812f0104242406787960ce2026c44104a500e6080804d009100066d180010276377a002c0dd0b1500066d18c31007233741328d7b027e380c10480010272006c03d838b1bfe019c1ed80e71c0e0d7c0188029005e025c6fe8dd11af603ec0bb8e05095a001469e80811d2e269c6fd8df904ee097446d8633047d025e1c68051044a087c2114049802204ba01cc13d1af609946d140058782251c32a4001800216b42d180bb185230ac09b8da28003000466e80051c06368c0a08d7b01760e62000c0051c06000426b80d5017603ac0788d3d1bbe12bc01c8dfd078201240ba817b02f235ec6e884d302da380423583d903e60c02024c0eb1a7a00e46fe83c1000a380c0788ddf095e03cc6fd84d701aa1954308861309f2103a01cc039130237fa01cc0eb1a7a01fc0788ddf000a380c00080d5007237f402483bb077e3804184884d076211ac6e88179012e054c07c8fbf1b45025e1ed810c809303c46ef80eb1a7a001470180bb0d4e1a3c7ba80d9009235ea01cc0f11bbe03ac69e80d50782011435386910d1e19e47ba8327012e368c6bd81750381001600080d501ee37fc0768d3d007203cc0788dfb1bbe00146fe83c1008a381c2bb83a50d1e155c7ba82790629001601c80ed1a7a01441c6800507760efc5fe8e00800b00e40768d3d01ee37fc00080f11bbe0f6c26b80d501761ddc35984a908d6101c3478f290aae3dd418a83e101b200147008d7b0902134c0a98dd0807303b469e80f71bfe0f6c00080bf017a02dc66e81a11bbe10ac6fd8039077600040768d3d077e38041e088111bf90c5606a80bb01b2025c1f084d881db000407580ed1bbe06862688cdc81ef03dc2798d3c81ef02fc0008e070fae37f426b80d5078203dc6fd80f503420d0c704831507da38043ac856f1d290d0e1ef8450862b37f41e0800109ae03546148c2b09fe0c5470083d9080e12a43bb41a19bbe) (ReplayFast.packedGroup 6 0x32a03ac0dd00e9032e06e81aa80d3037403480758432085c59b406981ee00042df85bd0bba01a4111807505ae07ac641407581ee032c00080270b7e16f403a81eb12ea0a7c2388529121d01d60d4806983b603dc06e80010b7a1774238806905f601d207bc5970b26143c07b829880d3037400085bf0b7a01a207bc5dd000203742df85bd043208445a88b4d164e076c07b833d00d30ce40348b3a81ef076c06e800108162d042df85bd11463d8459d8b2f09ba14cc57f40dd81ba00042ee840b01ee075c19e40f78b7e000419c816681bb000401385bd01ba327c1b8814281bb000401385bd070a0dcc2328c9a8197000401385bf0b2e164c2e082490196037410f888704222bbc1ac80f683c30dec2328b4482cf000401385bd08be1194648837d196503de0b380f71fae2cf207bc36506e62cea065c0cb01ee09240008027037e257c00080270b7a228c0fb41bf8002177402581bf0816075e45183cc837f088c63982230002009c1b58c8281ef000401385bf0bba03dc5b68339067a0f445b8830906da0cfc0288b1481ef0004013837716f5032e065808f0492000401385bf0bba03dc0df80f9067a0ce40eb837707062cea0ebc5bf000217740478249019603dc0df80f9067a0ce4013822306ee31c207cc0270b7e17741bb8383191603e459e41bf81ee023c00080270b7e16f42ee8c9f067a0ce464a83750287119465940f78002009c0a1837306ce03dc64a4143828606ae5a681a98446320a0a1c001020f0dac01340f98672049c11a814281ef09dc00082350481032e0478001004e16fc2ee80cb0672049c19e80f701f20dcc11a8107028701441674107965e093c59340cb811e000401385dd0196041c19e80f706ca03e2083c0010b7e16f413e40f9983e093c62740f7982a093c62340cb9826093c62240018002166c70c85bd011500062de85c10002028c11180cb025a119c5c28b19028603dc5ce8463041212e2065c0a3044603e40658c311639032e051822301f200040c680cb163903e600080f9020e032c5d74107831a30c45d740f9800204f407c818d18622e0207cc0010146050c06f821d06be16f40658bcd1766118c4d684a90c06183406f81750351032e2e08c3103fd028e07c8041178100062cb859301ea028c641810703b6032c00084f106a231cc2898299042208641f88c0f166e0b8463b400181ea028c2de81071906076c06583d706be11c40eb8001042208646078b3703c20aa40df84a905fa038c58681aa83c316fc2de85dd047e097c1ce8bc083af13dc27a8c7307ea321a065c63b0196034a083c5990332065463f848501f206b408340a38b7a028a0d5c5bd0b7e1704206856f01b22e8436641078b7a096a07cc5bd0bba1704096827881ef16f42e084671701032e2cd85bd04ee0bac4d540c9969a009c46586e906f2325203acb2b167a13ec5a84027802201d4013892c80eb009c015cba100d5009e015843d004e40041738a650ac601d2040c4130bcd01d611d8db880571ab4013c1db13da03244a8802711da2202013ca6d01922544013843d0056296c63c8721157100ae4d88fa1036a0a9c14d8295097a00ac394817c805710ec0a6816314a603e435e402781ee0274065802714a6292420a890714d9009e07b810711c206ac01380cb03d226c40b1802b00d20ce40eb808100e9075e22f87b4804f009c0d5c1ab0b7e14fc7a789b08357220408388e101962d3c524410782ba27b2057c3ef01fd025e17c82f70e6a18ea037ccc90bc2331a035c2e30b7a00443ef8931056601bc5038a050aa2267c38e88a7092a045443580af13f9016e02d8a030d9e00442a98931017a10ec0b582d110ea267c0b1880300d60bbc2d782bf0e122ed420c87770be1016e0088931056601bc50385551402146426081070f6e06ac05e845d00b61d6c2f589090862025c6e4405b868a0044498806f140e280428c87b703b2016c18c838e8357155428c891104ae1c941a481d90bee1014102857880df06ac00887df00de280c1728a04835706ac24980bc83571d9c04e8a0111a2004449881e903ae28240378a030982309433586650f0a18744fe83b90eea267c18c89e31a5211742d188030355075e0088a0100de280c28d81e080df0b8c18085530b8634a421d8011140a24c4037823d12620acc69489e3013a280446388d103d2075a11ec9310566278c2de809d140227bc11e847313fa175416181e91f762342037c2b313c6027450084e111a2330c463854d13de0ce411e806f1b7a025c4fe43018022267c1858a010786078c3b3800b060224c2185c76711a2002c49881e9060321ac1d442e383b62822169c21b02f50b463ef89fd12120b8a0d5c1ab036d0ae655385511551000e0018ec6856b000c43b41cb8006072a118c00304610986001853484ab000c33a42478006186a102c0031e09075e1bb82c283632e84555417f8d6e002a0b8c1211131030612682511bcd02ce059824f04a230fa059cc09049a3032053c6ed05a6106a049c91508ae029c28c8470810b15c42bb8e20810702f453884011551016e001805a810302cc609407f92c2219404988c280430f2c0c782050325000e0ed800300fe0204010407f80fe000e00187cc80ff000c041807f00161e52041c0c100ff0084042807f0106175c2ea826102fe2d9c0b88b7482ff))))) (q (q (q (ReplayFast.packedGroup 6 0x17042df85bd01b21b3401e803f02e2187a006c0050146086c02281db0b2e164c2de85dd09762e741c5838d0cb201d423840078876011400280010b7a17742e0802504ea0034096841f00f23fa42e581ad0166001c25a400d8bba000401282750b7a00342e540258b7a076c2df805100c601940128b8709ba02e2012c5c1004a00f2032c0050bba12ec01c8bd080a316f42ee85c100a212ec012884080c700145ca80391789014600280a3043610ec02281db000216fc2cb85930b7a17742e083890b0a144c0498471097a009403a400d80022e1c5c7825100190116028802703b6028c00280010b7e16f42ee85c104423ddc07382750ed602540798b87171e094410d80450976048c272405183b6028c00280010b7a17742e080f104423de403d8f77003a014413a804502c2132c05940458bba000413a85bf0b7a12ec5c38b8f172a003426e8251122500fe00283fb000a068c03880010b7e165c2c985bd0bba0e2c2c28659047e052a01ec099014500ee65a8cb30866327a002c00500022332002c065000a00fc01d803d0aee01a201ec065007e03542ee85c10aee12ec624810117a100ee01f80650aea15dc0228001000a038c06d803d044e17742e08cbd00c617f406b807316f600ec01284ba80c7018c05382b51969029e2ee819907ee029c25d803b00e6181433085bf0b820a1c12483951f7e2f42053c0010b7e16f42ee85c1025a029c0c48eb904e209fc14982e880cb000401e822b00ca0266371800105f1019600280e301b600fc04c82490b7e1704146865d0c0226b406b8073007601945c38395026a2e0204cc0e3051e197430080d700e600ec032813b170101962e0812d073a06245aa4045800200f4115400581d216f400280c71689001606d803d1656019401f8099167603a40928b190b8204b40028b4902ea2cdc00085bf0b7a089c23180a7095212cc12480e5164500160ba83dd03962c8c0c48b15078201140024125824a03a6074803e8007071403285bf0b7a17040018959022f076c26640038242045c0014099807e0264074c5771699026601f80d500ba04f458a81a901d2036c2df82890cc6184c0a781f101320eec1df81cd0cda2d0204cc0010bba04f406d803f01d2035458a805d035200f459582890cb63dd43318613029e09c41b180990c7e0f6475d8b51168213c47fa414f8b7a17042df814f11fa24641dd8ea5081d06a62df8249049a0744597413d969a04f445c8b4107b2035401f803d165603a406d85bf0aee0d8c14483bb0cba25dc7ad8307167a13dc416413d81aa16fc2e08249072a00fc2e08c4916322d342bb812583b6236207bc00704dd036e01e8001044e0d7c2df80db01ee2cec4438307167a0dac5a640f781b60ddc5a640db8f32035601e80f680a716fc19c85dd00a502562e0812c807f000459980e3007e17f40318001177a0ad41048c64807f00042df85c1007e316404a89ad01ae01cc6068b6900762e3c62a80a71a7204b40528f64812b000401f8c590b7e17741af836d0672316c029c8a3067900f604a80db007a0f9405980c901aa16fc2de85c1047e2e1c029812f02022eca06ac00103b616f42df85c101b207a458085770ae231b4140820f005e00042df85bd0b8208fc0ef8b8e819300046348c1f0496313a01ec09507ca036c00080d501c602542ee826f024a31a460f8c4f007a0d7c46580c9184e32f43698caa807b000404a85dd01b609bc092803d01a904962df85bd0233076c44e403d800231a460f803d0ac632f206dc213012a00042cd85bd02320bd41c040d581aa084c59b40d5812a2d340ed85bd0b7e00045998577160217042ee8b270a3e144204ac095169a000406a8125012a13c42ee80db197a142464f88cb0352320c109813c81b7165c2c9854d01b6143206ac125012a06ac06a8509197a036e06d8c1f0426320a06dc5750b7e00f41af8379192a0ce445183bb01b62dea01ec03d0b7a17042ba81a10b7e191431a81e90c0e2c0455d86130b2a1f0206ac0010356038c1058125012a13c42df85c1193e0a6446581a907b6153418c875713ae307c01e86350bfa17fc792860b105a32ac45c8565189e0d5c06a8c1103dd06ae04a8b4c8353232c1c88026827b09d460f88b9007a18d46558b0b1831049604a800118d1025604a8001027a084c62a4095812a000409e8b33070613c460682fd08a6181204ac001027a2ccc1c1802701c613c42de85dd0ae231b42848c5b07220e4c1ed843b0352084c4eb8c0d05fa00f42fe85ff13b23c947ba860b18be1a7445c830516d209d42b280b303de07b404c80950a4a1ff409241a98002315409ec57709e204f40b3835f01c61164340865d0519059e1c18026827b16fc2bb813d004e0ddc1b58b3b167a0ce445186bf07762c5402e80db164d04f62bb84f102ce076c5a2835f0aee00042df85bd0bba17042978b010daa3c9459b8213164e04f4288838704ea2cf445c882d1681059e2de80c682871464119413d964e137459d40b3800202cc5b48b5f04962d9207cc5bd08c503de000822681bb25d44c340cb89ee11c203acb9709ee2e2a034c13d1801000600085bd01ba03dc01380cb00ea01a41fa870b03c22cea07bc069000201d456b801f0dfd01d603a80cb01ba00042df85970b2616f428981eb053e03dc59e821f037e03e207bc001020e) (ReplayFast.packedGroup 6 0x57407140f7800e038a076c1db00220fac47688b281c7076c4ee801103b6038c45987cf07d603b400181370c96350c08a8329031903b60ed80e3116603a43e783f881d3076c1218a390191039628e802681c723b41f540d38316034a06fc0fb034103762e3800281b7120c00140a7804e176c0da800501ce029a06bc31d004d035614d8fa0819710fc01340c9802226345d08abc818f3e3400140a789720d7c05387510022031c38c40a786be3efc01880a6818f34e411282da810b1dbc11381c7010902e666c846f19d5017619c805d024e152416740b38ea2009a053c7190ea1028e0f481f2800300041894099800203b204ac001075d024e00082d4810b00040ea408380021ed203dc0011f7501d6000817680e700043e240138002004a034c001061901960008e7c80c70004082405b8002074a029c001115901460008f4e809700041e2403b8002177a010c0010b61003600085b4800b00042ef81b50041000e01d800d000a000c04e80271416100c509400d80760034002809d1426000c01383ff13e215140258207141d012e01d8003004e012c484806b08760d1c21c86a30cce0b2400889328097003401d8003004e12d42a98a0f0e36094c393400580762834035800514261d9c46980110006009c22a803b0ec224ca002c0010006009c01d8a0d000a0ffc4f88129134100ee0068005074200ea024c6db004d00f61cf859d0ba100ee00687f708c2000e006800300761b1c3fb845d013a00f402383250105011e05e8011008b2e8400b403f882616e40ee8b16807b027401e8acf0aa22b3201ec00d0fee10ec04e8493007a1a8c34282c70d7612c40d180830dea2c5c4bc840112a900f6249809d007a00fc2aa8ee1155100fe7708aa4807b1534006809d1aa20d1421a82b88077000c035803b14160c9404e8a130aa2284201dc00d000601ac04e8a130d9e1174507855504a6110c2b18dca8007003400185d3001a000c22e87f70d9e00f4129803f124e2d8c01d8112807f283c50985550a32158c6e640038022000401e800d000a00fc3fb843b0006005c4c789630826248421b81290d460edc4aa4003807e00f4159800d0fee10ec2db8003092e113c58b812108261e0c34a861f0ce217a40a2814705be131c26080df048d000e24e8003001900fe0068a0b1266124c7bf805a807b003450687f708ba2b2455180111c3625ca01dc46d0eb900e62908026801b076c01e803b15b2003426e801112f60544555400d80722a1c01d8ad9001a0c8c555400d8076003456c403d80221e2c4bd403b878e273401d82b7036225ea01dc005142a002c3e78fa10c6e007400080051f4200e42eb85df04d2064c176815f009100e64e68001000a04a451c8ad8804b0ffc01340238642009a006c5cd15c5001e0008764800b00142dd800708ea2222003cba1000b004442c85f512c5000e173823b1b6900060038025001a10ec2de85c1000204b475c838f00060d44011884107923fa2001c025001a10ec0038001071e170469c85bd1fd21c7c25a4001800a001c00180010b7a17742c0800d018e0a5c398843b1fd212d44938079004a16fc1c783f301a6008c11f8cbd0aea31a2012c005000e000c1c48299000217742bf800d0b7a031c43980dd043602146414007804a000c00285970b2600e4003821b0a1d00e600180010bba1604013800d0b7e16f414c81eb06d2327a012c027001a0094639836f19050096013800d00a631c41bd8c82801b000c00085dd0afe003400180050b7e165c2c985bd004a00ec659803918f62e7410d850f047d00ee002803d044200ea01ec003000a0e2c14c85bf0b7a1774641823f0072097a01dc00507160e341af8003007a00ec65e403d800600141c58299071a00042df85bd047e086c01c80dd052e2e1c1458b948077001464f8c95183e086c1f48c36804b16f42328003000a16fc2cb85930b7a32cc0f5850f043631ea006c00d1799008e00185970b260aaa006c00d01f212a45e8802300022ef2011c00517822f1c10d8303176d003600285bd07161192003c053004e000c00085dd0b0216fc2de81eb184e32f46348c95079a15d40994003800a028c1108045000a003400085dd0b0a0e341c580a3000e076c2df85970b2616f42e08659047e31a460f800302c203247fa8251079a012c5bd4003808a001400680010bba161400385bf0b7a028c2cb838d0b260e2c32c823f043630dc64f8c9505fe011c0ed8c1f0b821dac1af826f1f563fd400183bd19550036003804503b6001400085bf0b7a17742e0800d004600941c48c1f192a10944b78abd03d23fa447f8079096a249c07b4025800e008c006804503b6001400085bf0b7a17742e0876b1fd204fc221896f157a01e460f803b180207a40d680f702c1008e659800d800e003405180010b7e165c2c985bd0bba16140118513047d008e10d8004801b001c02281db000a0e240068025000217742c285bd084a008c56385771819009600085dd0b0a076c62c857711b1008e2df85bd084a137455e400d800217742c285bf0b7a318c0128c1a800f01140ed80a3000a00042df85bd0bba001c10d800d18c6306c659802307121614012cc910aee13745804023986632cc2cb85930b7a326c28980ca801b001c006800500722f442cb80a3000e164c0028045071a0e2c32c85dd0046)) (q (ReplayFast.packedGroup 6 0xa04bcf17000502466fa80271bed023e2058eb1011600c4047405b8b56016a045c08b0122059c0e880b88123059c0e88cee811707840e9806c8103109c040809f02ce38ca040c09f19c5016600881bd07c604b46b7404d933e219c462811f012100f60c181bc80573a6c00140078be2033477540038056004400a8007000615bc3af80171dc6124c39080df0bc5001e04080a300560054003803c8007020402c8007020201340908002809b020402c8007002204d2001c0110ebe000c0408d430c12190c00b8133009a3a74217818b198a01cc08b4059802204b4008846700b2000c04084631fd22e7c03940598102016404b84631fd235c4396816080b300ac001815d00b2068c00880810ebe022c008802b00060574040846701e63fa43c380b081030054015400588860b740c34003800a0414001813d0bea03b2002c01101da001406480c502a20682002c0e30022068407685b90c12190c2ec866f0e2a00ac0408141015a078c15982cb0136041400280068103132404040ad81da00ac4e2831908263e6c21680051229029e0b182ee80570044015813681472e8405e829d01ed027e08381d519cd026e07681770599023e0ca88468117005c026873c8007000c074405382c60bb2003c00b0007000c0b1841700a603540018163029a04a4064808b05d60ac400380e30b6e130c34486b11cf6051a045c00302c605342eb807b0252032411780e30986001c04586e50c72192c3928e7b08d20512001c5d700f604a406485b700060bbc176822f0562038c2618065011605e4370408b8a7232fc0f5400380a63534045818f05de0bb411c85af079206a4001408b80a6353404f809b011606a40cc80d281170374001819304f5014e029816300a20bbc17682630b5e063c0d880af0005014e02980e3001a028c04581290192130c2db8843011d028e006808b02520324071855101460a9409f40a381c604a406484c30b6e2fcc2b7841701861c8436f86f303020cda045c14d00a6022c091800d027e038c24a8476811f05141cd8448811704a40648941011623d4071408b8922014c0a6800d01861c04772407f82c606c40b18bda8087058c0df403d820204843a1816c802b00f400a807f0022010c0ed407f807a004402180f8802b3e84008803d05360a9c045801500862ee4056807f01e5010e0028d42802b0aa40218295042e0bcc39a8015019e15a4021821705e61cd400a808b054e0a6c01e8011109e12e40ce84c502fa02b40798101174201fa00ac63b002a0d2c28a408b8116023c0d7829505361efc0ce84b8811f00f40028011011d022e01e808b014e12d4021863b01460d4423240a3852a004401e808b014e0a6c3f280430c76001404780a30356036c2d085af05d6079412040a78086004401e808b0c760a5414d800507ee0fcc0d480a31772085c28a40a3811e1efc423802f057e079a047cd430269022e6a6808a8087028c047803d0552158c02180a6814700f4008808f02820aa42a280e30086132405181350202044c61181510c722302051c03d02820044047875f01b2028c09980e30992055a051c14101c6132415480430a8a00443af80050f360acc33586650bd218e473b84110a6e0e5c05180db082a245c0a740a38bb6123405140d9802200f415480051a860682053c03b0b4a3f6464440a38282038c26482a9008616ec002839f02ea1e6c159866b0cca17a431c8537122e0e5c0d4819902e2022431d408f807a0a6c1548285002203240a08005014e046406c814303d2274405180c50cd60c6411b863904b2023c1e786e701c5029e32480e71926029a073c0c903b2049412e85550f1a15e2053c825034100f6086900105ce004400280a70ba2167c016812d0f721c4401e810302f9029e356810d05ce004407781b501aa039c0b9803b014e152a077c10d20020b9c0088005025a00b66c281d11b02109c0838d82800b0014008846705ce3c84002801108ce400425182e7005a0dfc30a8039094d025e0088466805b0044002810d08cd00160da84b9022a06d40c680d5005a06740088bb905f2025c173822301de3b641f9846503da0e440028c8083db218400741eb8aa205120f0ccfd065e336a0adc1f502b5077e008893883bb11942508ee6822f045c06441db8bea04ca0ebc35f0811009e1b0802683ab0db401341d386f2009a0e8c377004d07361a380268397149c01341c788d610820e2c46b1de9000e2428002837f121c00141b18912000a0d5c3ab000506a624c80028333126c001416382c6000a0c9c41d0005062e2ea800282fb03540be418984d6009a049c3170125055e2098c231d0a18e41588bf5066d030e0a28ab901c503060c480c11a8a092c6a740c181820b62043c09102ae0cb200cc019018604bc04341899bce34dc1268dee8253151c02840e381c604a2064c1db019101fe0ed807e8163076c05840f383b603ca0bbc1db08fd05d60ed844a82e3076c245416183b60a82062c1db0189010e0ed8042829f076c53e414783b627ea0a2c1db153d04fe0ed8a8e827b076c45a413783b624fa09ac1db125504ce0ed896e8253076c517412583b623fa091c1db15e9044e0ed89b8820b076c4ef410183b6270a07cc1db10c903de0ed889481db076c56340e383b627740ed80f7153a038c07680d515e603e42008b0681f3) (ReplayFast.packedGroup 6 0x4ec00882af0246002c1d982c1004203fc0e381bf007a061402a805e800700ec008813b00020abc082812f1de606540c28143024a000c2c1800b000a0e440548733044e01560f18011103222a404d4005802201a41a040038a96000600380c9020a133c008831b000204644cb820301da048c07085db022e000c3dc8ef3000a06540924005800e080c04e80c502b611e440e80348007018c0878ef28003027406484cf020a01542598001027e01fc6e94001800e03240828055000615142ed80b1013a065c18d8011099e10ec000807115de05142b289c5014e0c640558809082e001464688fd152623ea038c54506360044082801f1a723bcc0a6816300e2271438180611f7101c600384cf020a084c28780618a9a195a015c4290d3e188c0a5802b03a63632002c8e302c20012001c0bf04e6000a000c00700aa018418d8245036602e405881970bb600040ac80b3042602ac02c4001800e176c030831b048a00440588105000205144e28c4100b320240944055800e0c6c00884cf013a032408280ed024603842ed800b012a374a015c1670295009e08680bc800f009c04e809700aa037c0158071000e04e409d82650412043404b801100aa016424a80dd0946051c6b7405980aa00ac038800702723d3406780bb0276082408680970876378c069814702ca046a02ac007027200bc04b8f4d019a083c067803102de15b405b4049881628a401fc08b037d009e0038139021600c40178f4d019e033461880d9020a083c2b5816f05da02dc0694007800e167c06c4007800e0124013803f013a025c2b1802b087601640bf8055022a1cb405740558022001c04e8027007e07f403880491176025c2b1805907aa015403c881502aa06540a181ce80f301e410f821501d60a0c09186ee80b3004402c812d01da205410f86468093001c01f84e7009100fe01f8071804e1184015403f800e025c04e802700560044428803f0a8e03642cf84ed066a0e3411681c9025609a40a1851702a20f9a01fc007012e00ac27181a709dd001e0138097002201ac01f8e1b092604c40a78db501ee1134003403f802e040c07984c1007d012610080d8805b0124200802d01350126074802d9c3601aa013c15d002200ac013812d021a00b4019c153023e01aa013c02701020574015810d004e00cc024810d106500ce013802b036606b4259815d021a036405985a10b46102c1ac835b033e0444019803101a2108c114808b038a014417582670481009e015810d1eee004401383fb083d009e015810d02ba01f47bb8011083e06cc013807082bb00ac08681dc804f009c0e88e3280e301c4015810d02ba041c7164161916e04844714081805604340ee808082bb38a44a58ce28223102c38d80da821f0444087802082b304147c0406183ea0182099c10503c9035e057802302650136035802301ae03e200ac0150099054e00a815282af00540ef4155802a207a0a8c0150655053e00a82ac80071eb40014149802a0562070c0e1000502fe05f8002828f00541fe4145888e000a0a1c01513c904ae00a812a828300544ce413f802a212209ec0151d3104de36c8002826b00543b14133802a268a094c0151189049600a8812824700547b6411d9a52000a08cc6cf0005045e00a8cae82270054610410d88ba000a082c5c30005040e00a8a188203005451140f9802a27d207bc01510a503ce00a8a1681df00540dc40ed802a06f2074c0151279039e00a893681c7005451640df802a288206ccee70005035600a88d481a700544d240c98aa6000a062c0030b86085c10e831b1f0227140618387069e1a92061c015057502e6001822105a502c60018217043a05ea057c015133d00f600a803c815b005448d40a3802a24c2003c77702c6001c0fc409f879600ea04dc015125d01ae00a806a811f000c00a845d0d9e05540db407f8e16102c758801f06223abc04780da80b3005430a8058802b000c173800301361fdc21d8a55002a02f403f80af013e026c2dd80a311ca223a051c011013e005479080bd00fe04b4057809b023a06946c28d6f1d6a06ec2b585711b0d01fe0018f21002a027c04d87f7087601fc05e89e1112501fe03f809b002a05aa03fc09f0136048400a87430a61001e003844d00fd027e590809f0f9e0bda04fc00305ee06d404d85bb0fee10ec15e816c80c308d4030409b8006004404f809b0146043400b895302622154192849308261dcc3fb843b1d9a24741ef86a30d561a1416386af0c461aec0a4825504c21a3431481d7088a3a44258835d0ae2058c0208d92813f000c04f84130b720044051810d002e124c3f1409f8006027c00880a3021a005c4b3809d080225b204fc0030022028c08680170fee10ec2db809f092610044b6815d137e215c005891e813f000c3fb843b0d2d026e00187f7013e000c04d8011021a00345e789290006004408680170d8e0abc5d683ea8137026c05180b1066202b2058c0030022043400b896702622172057d001000502b600185d10b3e22ea04dcbcf00060044051810d002e026c4b6813110c5026e05180ad0136000c78b8011025a043400b80af10be14646c2837f064902be0018011025a043400b81a5023e35bc09d8d68815b000c051801110ae0b9c0018011021a005c78b831f12d1028e00187f7013f0054230409b85ce))) (q (q (ReplayFast.packedGroup 5 0x1d9c00c8f77026e086c11182211d5e09b400f84a50b56002420581690a2900260038f7703223abc111822104da006c10d87671f560924259800f00220abc0d681970876068c06d81c504720f2401083f5003a024402680131ab600247114021800e088c10d843b009a00747298e23116208c200ec01d01f200940088abb1742262a00ec011039601ac0748415024200aa00cc00501920414001811d0966003400781ad032e02cc205803f029a060c0c280210382057c00c83531d5607ec02f4019820a0474059840b0042010c3458291041a08e40308282800b03240828003023a12cc0068197000a006400e803f030a00861e788190281007600380190006001400681ad019212cc082811d002200047bb81370436088c1108eaf079e007400d801f048a2bbc2d580db038a035c0368087015a04840574019800e000c002800d020a04742058133016600dc7bb82230442006408383570251006606081288027382c0838e0c800b001c0068003020a0474002840b0166086c28a851311de016a002c00d0192000c2598105023a010c00980051d5e022a009c007000601440648105023a12cc006800f0002060c0c2815f079e152c42283c90abe1d742c180b5042e017c3e5400f81120234084803e801b000c082811d000200344a1833900ca029402e81c2801b04140018001023a0ce4007800d013d003e0078105000604740008127128603241fd81ad1dee004c2b2824104ee0212009c007020a000c000811d0672049c0d68ef700e6032402581970966004c10b80c301321eca009c01112861d5c18c843b0026010c02c4013858a01aa007c1050006000408e8011101e003c0338190801f00ec0c8800d80ae003a001c00308c20322005c1491eee012405940058cf6022a001c003000a002c2a1807b053e0a8a005c003000a0084023400580160192001c003000a002c0394005800e0324008800d024603fc002800b00020abc0aa843b020a068c09e8569004e3ba400980190052374c28783870716084c1058075006a10440508115183a01aa014c5d90cde14ec19980770722140c11381e300520acc0a7402980223e8c0564013891e0372002c007020a13541a780048017001c09181050b4a003c7e3830f000b144c10d88228007048c08280030b52003c0498fc68007000c018801b005200bc008800101920abc091843b034603fc31980dd10de05b2001c0110002032415781230876068c00185ab09aa002c1d980ff02da21bc06d4003819210ec082800306320e1c28685130016004c2088c8d015d000e0018077000204140024027802201140134021802200b2002c01f003a) (ReplayFast.packedGroup 3 0x55c17680530006053432b4009888601aa003cd430022161c051400589e2000c01c81cd1b9a319c6e040038006156422d4003800615642aa811301c601ec06a40038f1e156408085550ab2027407140018192000c09a80ed020a0474000800507f604fc259807f0012001c08280c9000603b4000811d000a0ce409f84b300fe04d410b80f50a2a144c07785690b56135402780fc801300440c48569025a00cc037816703aa363a002c007020a032400180ed023a04fc259807f026600440968135001602cc10d8223044203c428a88ef0dde15a40cd82f10ece0052001c0070002032408284f10006047400680051f56)) (q (ReplayFast.packedGroup 2 0x14004808f010602b2006c00b002e001c073806b00460c8c086809b0d6a0012005c00701ce01ac0058323013600142c7854d0649002e3f8806a800f0274002c011000a001c090806a800b001405180e9002e03ec1924005800e00cc056804101460454074800b023a00140ab8001069a031a005c1050b46) (q (ReplayFast.packedGroup 1 0x1ac5d0800500d60024065800d0016005c00380e70006055c000814f010603dc32785fa800713040728003039a137c30b84fc8013002c00b800701ce) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30708 : (runProg 6 (evenMask 217) (s30708,get4 s30708 0) p30708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h31 h40 h43 h46 h54 h61 h63 h64 h76 h84 h91 h94 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u27 Z1560 27) 31) 63)
  have u29 := (R u63 (R u31 (R u27 Z1566 27) 31) 63)
  have u23 := (R u63 (R u31 (R u27 Z1571 27) 31) 63)
  have u15 := (R u63 (R u31 (R u27 Z1572 27) 31) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4583 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z905 84),(R (R Z5611 u32 32) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 Z2044 40),(R Z6342 u116 116),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5000,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5727,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,(R Z6560 u28 28),Z2336,Z2336⟩,Z3651⟩,⟨⟨(R u65 Z415 65),Z5286,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1666 1),Z5860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,Z6885,Z2652,Z2652⟩,Z3860⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5399 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u40 Z1836 40),(R Z6102 u11 11),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7129 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4287⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4679 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1010 84),(R Z5638 u32 32),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6396 u116 116),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3434,(R Z7696 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z291,(R Z5038 u117 117),Z291,Z291⟩,⟨Z1222,(R Z5761 u106 106),Z1222,Z1222⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6648 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3716⟩,⟨⟨(R u12 Z456 12),(R Z5332 u29 29),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1726,Z5968,Z1726,Z1726⟩,⟨Z2672,(R Z6906 u11 11),Z2672,Z2672⟩,Z3882⟩,⟨⟨(R Z754 u95 95),(R (R Z5513 u29 29) u32 32),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1893,Z6158,Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R Z7207 u11 11),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4921,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),(R Z5665 u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u43 Z2245 43),Z6452,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3500,Z7799,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z324 71),(R Z5204 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1282 u91 91),(R Z5781 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2509 57),Z6713,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨(R u12 Z561 12),Z5352,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1763 u106 106),Z6006,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2812 126),(R Z6972 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4094⟩,⟨⟨(R Z810 u76 76),(R (R Z5548 u29 29) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u40 Z1937 40),(R (R Z6194 u11 11) u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7276 u11 11) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4450 u32 32)⟩⟩,⟨⟨⟨Z88,(R Z4948 u117 117),Z88,Z88⟩,⟨Z1109,Z5695,Z1109,Z1109⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6512,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3550,Z7839,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z340 7),Z5256,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1431 84),(R Z5832 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2582 u54 54),(R Z6840 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3805⟩,⟨⟨Z632,Z5371,Z632,Z632⟩,⟨(R u40 Z1819 40),Z6048,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2858,(R Z7025 u116 116),Z2858,Z2858⟩,(R Z4239 u117 117)⟩,⟨⟨Z859,(R Z5587 u32 32),Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z6256 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7428,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4634 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z5615 u32 32) u106 106),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u40 Z2053 40),Z6354,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5013 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1205 u20 20) u23 23),Z5732,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R Z2346 u110 110),(R Z6568 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3677⟩,⟨⟨(R u65 Z424 65),Z5290,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1692 65),Z5878,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6889,Z2658,Z2658⟩,Z3864⟩,⟨⟨Z689,(R Z5404 u117 117),Z689,Z689⟩,⟨Z1848,Z6116,Z1848,Z1848⟩,⟨(R u57 Z2936 57),Z7146,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4687,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5644 u32 32),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2159 u46 46),(R Z6410 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3446,(R Z7741 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z295,Z5044,Z295,Z295⟩,⟨(R u84 Z1226 84),(R Z5765 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2454,Z6664,Z2454,Z2454⟩,Z3722⟩,⟨⟨(R Z487 u76 76),(R Z5337 u29 29),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1736,Z5976,Z1736,Z1736⟩,⟨Z2680,Z6919,Z2680,Z2680⟩,Z3947⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z5518 u29 29) u32 32),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1898,Z6166,Z1898,Z1898⟩,⟨(R u121 Z2960 121),(R Z7227 u11 11),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4408 u29 29) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4931,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5670 u106 106),Z1076,Z1076⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6468,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3517,(R Z7806 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z328 71),(R Z5224 u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5817,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),Z6747,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3782⟩,⟨⟨(R (R u12 (R Z571 u11 11) 12) u28 28),Z5357,(R (R u12 (R Z571 u11 11) 12) u28 28),(R (R u12 (R Z571 u11 11) 12) u28 28)⟩,⟨(R u43 Z1782 43),Z6018,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u126 Z2818 126),Z6979,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z5562 u29 29) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1960,(R Z6208 u11 11),Z1960,Z1960⟩,⟨(R (R Z3092 u59 59) u64 64),(R (R Z7288 u11 11) u116 116),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩,(R Z4461 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4968 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,Z5700,Z1118,Z1118⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6526 u116 116),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3566⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5262,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5839 u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2607 u116 116),Z6856,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3823⟩,⟨⟨Z644,(R Z5377 u106 106),Z644,Z644⟩,⟨(R u40 Z1823 40),Z6058,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7043 u11 11) u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4247⟩,⟨⟨Z882,(R Z5592 u32 32),Z882,Z882⟩,⟨(R u7 Z1996 7),Z6272,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,Z7506,Z3319,Z3319⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4654,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),(R (R Z5628 u32 32) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2083,(R Z6364 u28 28),Z2083,Z2083⟩,⟨Z3380,Z7636,Z3380,Z3380⟩⟩,⟨⟨Z265,(R (R Z5017 u106 106) u117 117),Z265,Z265⟩,⟨(R u84 Z1209 84),Z5738,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u63 Z2404 63),Z6614,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3691⟩,⟨⟨(R u65 Z431 65),(R Z5299 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1700 65),Z5930,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z6894,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3874⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5409,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6130 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7167,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4699,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z5650 u32 32),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u43 Z2190 43),Z6428,(R u43 Z2190 43),(R u43 Z2190 43)⟩,⟨Z3458,(R Z7751 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z302 7),(R Z5051 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R (R Z5770 u106 106) u117 117),Z1235,Z1235⟩,⟨(R (R Z2477 u46 46) u64 64),Z6689,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R Z491 u106 106),(R (R Z5342 u32 32) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1750,Z5984,Z1750,Z1750⟩,⟨Z2731,Z6931,Z2731,Z2731⟩,Z4060⟩,⟨⟨Z798,(R Z5530 u29 29),Z798,Z798⟩,⟨Z1919,(R Z6176 u11 11),Z1919,Z1919⟩,⟨(R u121 Z2964 121),(R (R Z7250 u11 11) u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4416 u29 29)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4938 u29 29),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z5684,Z1088,Z1088⟩,⟨(R u12 Z2255 12),(R Z6488 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3527,(R Z7815 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5237 u32 32) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1317,Z5821,Z1317,Z1317⟩,⟨(R u121 Z2541 121),(R Z6760 u11 11),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩,⟨⟨(R (R Z620 u15 15) u29 29),Z5361,(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨Z1797,Z6026,Z1797,Z1797⟩,⟨(R u63 Z2827 63),Z6986,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4199 u29 29)⟩,⟨⟨(R u65 Z843 65),(R (R Z5568 u29 29) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6226 u11 11) u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7322 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4486⟩⟩,⟨⟨⟨Z141,(R (R Z4975 u29 29) u117 117),Z141,Z141⟩,⟨(R Z1126 u94 94),(R Z5709 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2313,(R Z6538 u28 28),Z2313,Z2313⟩,Z3574⟩,⟨⟨(R u71 Z365 71),Z5266,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1498 u94 94),(R Z5847 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2613,(R Z6861 u116 116),Z2613,Z2613⟩,Z3833⟩,⟨⟨Z650,Z5390,Z650,Z650⟩,⟨Z1827,Z6074,Z1827,Z1827⟩,⟨(R u40 Z2884 40),Z7078,(R u40 Z2884 40),(R u40 Z2884 40)⟩,Z4267⟩,⟨⟨(R u84 Z891 84),(R Z5600 u32 32),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2019 71),Z6296,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3328,(R Z7520 u116 116),Z3328,Z3328⟩,(R Z4563 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4666,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1002 84),(R Z5633 u32 32),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2100 57),Z6380,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3386,Z7675,Z3386,Z3386⟩⟩,⟨⟨Z270,(R Z5032 u117 117),Z270,Z270⟩,⟨Z1217,Z5744,Z1217,Z1217⟩,⟨Z2429,Z6632,Z2429,Z2429⟩,Z3710⟩,⟨⟨Z446,Z5310,Z446,Z446⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨Z2667,(R Z6899 u116 116),Z2667,Z2667⟩,Z3878⟩,⟨⟨(R u71 Z740 71),Z5415,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1876,Z6144,Z1876,Z1876⟩,⟨(R u121 Z2952 121),(R Z7199 u11 11),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4380 u29 29)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4711 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,(R Z5659 u117 117),Z1051,Z1051⟩,⟨(R (R u43 (R Z2213 u11 11) 43) u59 59),(R Z6444 u116 116),(R (R u43 (R Z2213 u11 11) 43) u59 59),(R (R u43 (R Z2213 u11 11) 43) u59 59)⟩,⟨Z3488,(R Z7763 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z319 71),(R Z5198 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),(R (R Z5775 u106 106) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6706,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3759⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5347 u32 32),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1759 u106 106),(R Z5992 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6953,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4082 u106 106)⟩,⟨⟨(R Z805 u76 76),(R Z5540 u29 29),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1923 u117 117),(R Z6184 u11 11),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7256 u11 11) u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4430 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4944,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5690,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2259,Z6502,Z2259,Z2259⟩,⟨Z3545,Z7829,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z336 7),Z5247,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1339 u94 94),Z5826,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2556 u117 117),Z6771,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3799⟩,⟨⟨Z626,Z5367,Z626,Z626⟩,⟨(R Z1815 u107 107),Z6040,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2836 63),Z7012,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4212⟩,⟨⟨(R u65 Z851 65),(R Z5578 u29 29),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6240,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7358 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4506⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4984 u32 32),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1161 71),(R (R Z5713 u106 106) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6548 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3635⟩,⟨⟨Z387,(R Z5272 u106 106),Z387,Z387⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5854,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2626,Z6878,Z2626,Z2626⟩,Z3840⟩,⟨⟨Z654,Z5394,Z654,Z654⟩,⟨(R u40 Z1831 40),Z6092,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7092,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4275 u106 106)⟩,⟨⟨(R u84 Z901 84),(R (R Z5604 u32 32) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z2024 u104 104),Z6320,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3337,(R Z7568 u28 28),Z3337,Z3337⟩,(R (R Z4574 u106 106) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4622,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R (R Z5612 u32 32) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z2047 40),(R Z6344 u116 116),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3355,(R Z7593 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5005,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1177 u95 95),(R Z5728 u117 117),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2342 u110 110),(R (R Z6562 u28 28) u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3661⟩,⟨⟨(R u65 Z418 65),Z5287,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1672 1),(R Z5864 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z6886,Z2655,Z2655⟩,Z3861⟩,⟨⟨Z679,Z5400,Z679,Z679⟩,⟨(R u40 Z1837 40),(R Z6104 u11 11),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7130 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4682,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1013 84),(R (R Z5639 u32 32) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2140,Z6400,Z2140,Z2140⟩,⟨Z3439,(R Z7710 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z292,Z5039,Z292,Z292⟩,⟨Z1223,(R Z5762 u106 106),Z1223,Z1223⟩,⟨(R Z2451 u127 127),Z6650,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3718⟩,⟨⟨Z459,(R Z5333 u29 29),Z459,Z459⟩,⟨Z1729,Z5970,Z1729,Z1729⟩,⟨Z2674,(R Z6909 u11 11),Z2674,Z2674⟩,Z3883⟩,⟨⟨Z758,(R (R Z5515 u29 29) u32 32),Z758,Z758⟩,⟨Z1894,Z6160,Z1894,Z1894⟩,⟨(R u121 Z2957 121),(R (R Z7217 u11 11) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4405 u29 29) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4926,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1073 u117 117),(R Z5666 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6456 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3501,Z7800,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z325 71),Z5206,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,(R (R Z5783 u106 106) u117 117),Z1288,Z1288⟩,⟨(R u57 Z2512 57),Z6719,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨(R u12 Z564 12),(R Z5353 u106 106),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1764 u106 106),Z6008,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2813 126),Z6974,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4098⟩,⟨⟨Z811,(R (R Z5549 u29 29) u106 106),Z811,Z811⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6196 u11 11) u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),(R Z7277 u11 11),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4455 u32 32) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,Z5696,Z1112,Z1112⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6518,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3551,(R Z7849 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5258 u106 106),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1433,(R Z5833 u117 117),Z1433,Z1433⟩,⟨(R Z2585 u54 54),(R Z6841 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3806⟩,⟨⟨Z635,(R Z5374 u106 106),Z635,Z635⟩,⟨Z1820,Z6052,Z1820,Z1820⟩,⟨(R (R Z2872 u117 117) u127 127),Z7026,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4240 u117 117)⟩,⟨⟨Z864,(R (R Z5588 u32 32) u106 106),Z864,Z864⟩,⟨(R u7 Z1992 7),Z6264,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z7450 u28 28),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R Z5625 u32 32),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u40 Z2054 40),Z6356,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3373,Z7605,Z3373,Z3373⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5014 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1206 u23 23) u32 32),(R Z5734 u117 117),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2347,Z6602,Z2347,Z2347⟩,Z3679⟩,⟨⟨(R u65 Z427 65),(R Z5294 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1694 65),Z5898,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6890,Z2659,Z2659⟩,Z3866⟩,⟨⟨(R Z700 u110 110),Z5405,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1853,Z6118,Z1853,Z1853⟩,⟨(R u57 Z2945 57),Z7149,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4694 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5645 u32 32),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2160,(R Z6412 u28 28),Z2160,Z2160⟩,⟨Z3454,(R Z7744 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z296,Z5045,Z296,Z296⟩,⟨(R u84 Z1227 84),(R Z5766 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u40 Z2459 40),(R Z6666 u116 116),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3724⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5338 u29 29),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1739,Z5978,Z1739,Z1739⟩,⟨Z2683,Z6920,Z2683,Z2683⟩,Z3951⟩,⟨⟨Z787,(R (R Z5519 u29 29) u32 32),Z787,Z787⟩,⟨Z1899,Z6168,Z1899,Z1899⟩,⟨(R u121 Z2961 121),(R (R Z7238 u11 11) u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4411 u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4932,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5680,Z1077,Z1077⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6472,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3519,Z7812,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z329 71),(R Z5227 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1312 u28 28),Z5818,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2524 57),(R (R Z6754 u11 11) u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3783⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5358,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1788,Z6020,Z1788,Z1788⟩,⟨(R Z2821 u117 117),(R Z6980 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4114⟩,⟨⟨(R u1 Z828 1),(R Z5563 u29 29),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1969,(R Z6212 u11 11),Z1969,Z1969⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7289 u11 11),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,(R Z4462 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4971 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R Z5702 u117 117),Z1121,Z1121⟩,⟨Z2295,(R Z6528 u116 116),Z2295,Z2295⟩,Z3568⟩,⟨⟨(R u71 Z361 71),Z5263,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5840,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2608 u116 116),Z6857,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3827⟩,⟨⟨Z646,(R (R Z5378 u106 106) u117 117),Z646,Z646⟩,⟨(R u40 Z1824 40),Z6060,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2876 u127 127),(R Z7049 u11 11),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4260 u29 29)⟩,⟨⟨Z884,(R Z5595 u32 32),Z884,Z884⟩,⟨(R u7 Z1997 7),Z6284,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,Z7509,Z3322,Z3322⟩,(R Z4559 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4658 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),(R Z5629 u32 32),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6370,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3382,(R Z7641 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z267,(R Z5018 u106 106),Z267,Z267⟩,⟨Z1210,(R Z5739 u117 117),Z1210,Z1210⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6620,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3696⟩,⟨⟨Z436,Z5301,Z436,Z436⟩,⟨(R u65 Z1701 65),Z5942,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),Z6895,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3875⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5410,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6132 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2949 121),(R (R Z7186 u11 11) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4702,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u23 23),(R Z5653 u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u43 Z2194 43),Z6434,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3469,(R (R Z7752 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z310 7),(R Z5052 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5771 u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2487,(R Z6694 u116 116),Z2487,Z2487⟩,Z3738⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z5344 u32 32),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1751,Z5986,Z1751,Z1751⟩,⟨Z2735,Z6934,Z2735,Z2735⟩,(R Z4067 u29 29)⟩,⟨⟨Z799,(R Z5534 u29 29),Z799,Z799⟩,⟨(R Z1920 u117 117),(R Z6178 u11 11),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2965,(R (R Z7253 u11 11) u28 28),Z2965,Z2965⟩,(R Z4422 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4939 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5685,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2256,Z6492,Z2256,Z2256⟩,⟨Z3531,(R Z7817 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z333 71),(R Z5239 u32 32),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1328,Z5823,Z1328,Z1328⟩,⟨(R u121 Z2542 121),(R Z6761 u11 11),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨(R Z621 u15 15),(R Z5363 u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1803,Z6028,Z1803,Z1803⟩,⟨Z2828,(R Z6990 u116 116),Z2828,Z2828⟩,(R Z4203 u32 32)⟩,⟨⟨(R u65 Z845 65),(R (R Z5573 u29 29) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1975 u110 110),(R (R Z6228 u11 11) u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7335,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4491⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4976 u29 29),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1127 u94 94),(R Z5710 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6542 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3613⟩,⟨⟨(R u71 Z366 71),(R Z5269 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1649,(R Z5848 u117 117),Z1649,Z1649⟩,⟨Z2619,Z6865,Z2619,Z2619⟩,Z3835⟩,⟨⟨Z651,Z5391,Z651,Z651⟩,⟨Z1828,Z6076,Z1828,Z1828⟩,⟨Z2885,Z7083,Z2885,Z2885⟩,Z4269⟩,⟨⟨(R u84 Z892 84),(R Z5601 u32 32),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2021 71),Z6300,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3331,(R (R Z7529 u28 28) u116 116),Z3331,Z3331⟩,(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4667,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R (R Z5634 u32 32) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2102 57),Z6386,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3388,(R Z7676 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z287,Z5034,Z287,Z287⟩,⟨(R u84 Z1219 84),Z5745,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2431,Z6638,Z2431,Z2431⟩,Z3712⟩,⟨⟨Z450,(R (R Z5327 u29 29) u32 32),Z450,Z450⟩,⟨Z1718,Z5960,Z1718,Z1718⟩,⟨Z2668,Z6900,Z2668,Z2668⟩,Z3879⟩,⟨⟨(R u71 Z742 71),(R (R Z5509 u29 29) u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z6148,Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R (R Z7200 u11 11) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4384 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4715 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,Z5660,Z1054,Z1054⟩,⟨Z2242,Z6446,Z2242,Z2242⟩,⟨Z3489,(R (R Z7764 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z320 71),Z5200,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1271 121),(R Z5776 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6708,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3760⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5348 u32 32) u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1760 u106 106),Z5998,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6957 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4083 u106 106)⟩,⟨⟨(R Z806 u76 76),(R (R Z5544 u29 29) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1924,(R Z6188 u11 11),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7266 u11 11),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4442 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4945,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,Z5691,Z1103,Z1103⟩,⟨(R u12 Z2261 12),Z6506,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3546,Z7831,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z337 7),(R Z5248 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1340 u94 94),(R Z5828 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2560,(R Z6777 u116 116),Z2560,Z2560⟩,Z3800⟩,⟨⟨Z628,Z5368,Z628,Z628⟩,⟨(R Z1816 u107 107),Z6042,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2837,(R Z7014 u116 116),Z2837,Z2837⟩,(R Z4215 u106 106)⟩,⟨⟨(R u65 Z853 65),(R (R Z5581 u29 29) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6244,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 Z3197 126),(R Z7375 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4524⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4986 u32 32),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1165 71),(R Z5714 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2321 u61 61),(R Z6554 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3642⟩,⟨⟨(R u1 Z392 1),(R (R Z5273 u106 106) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5855,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,(R Z6879 u116 116),Z2632,Z2632⟩,Z3854⟩,⟨⟨Z663,Z5395,Z663,Z663⟩,⟨Z1832,(R Z6094 u116 116),Z1832,Z1832⟩,⟨Z2908,(R Z7097 u28 28),Z2908,Z2908⟩,(R Z4276 u106 106)⟩,⟨⟨(R u84 Z902 84),(R Z5606 u32 32),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u40 Z2031 40),Z6324,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3341,(R Z7578 u28 28),Z3341,Z3341⟩,(R (R Z4575 u106 106) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4623,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,(R (R (R Z5613 u32 32) u106 106) u117 117),Z910,Z910⟩,⟨(R u40 Z2050 40),Z6348,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3357,(R Z7594 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5006,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z5729,Z1182,Z1182⟩,⟨(R Z2344 u110 110),(R (R Z6564 u28 28) u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3663⟩,⟨⟨(R u65 Z421 65),(R Z5288 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1674 1),Z5866,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2656,Z6887,Z2656,Z2656⟩,Z3862⟩,⟨⟨Z680,Z5401,Z680,Z680⟩,⟨Z1838,Z6110,Z1838,Z1838⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z7135 u28 28) u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5641 u32 32),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2151,Z6404,Z2151,Z2151⟩,⟨Z3443,(R Z7728 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z293,Z5040,Z293,Z293⟩,⟨Z1224,(R Z5763 u106 106),Z1224,Z1224⟩,⟨(R (R Z2452 u107 107) u127 127),Z6652,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3719⟩,⟨⟨Z472,(R Z5334 u29 29),Z472,Z472⟩,⟨Z1732,Z5972,Z1732,Z1732⟩,⟨Z2677,(R Z6911 u11 11),Z2677,Z2677⟩,Z3884⟩,⟨⟨(R u12 Z771 12),(R (R Z5516 u29 29) u32 32),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1895,(R Z6162 u116 116),Z1895,Z1895⟩,⟨(R u121 Z2958 121),(R Z7223 u11 11),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4406 u29 29) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4927 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u117 117),(R (R Z5668 u106 106) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u43 Z2248 43),Z6462,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3505,(R Z7801 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5222 u29 29) u32 32),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1296,(R (R Z5784 u106 106) u117 117),Z1296,Z1296⟩,⟨(R u57 Z2515 57),Z6725,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3778⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),Z5355,(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨(R u126 Z2815 126),Z6975,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4099⟩,⟨⟨(R u1 Z814 1),(R Z5559 u29 29),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1956,(R Z6202 u11 11),Z1956,Z1956⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7280 u11 11),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R Z4457 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5698 u117 117),Z1114,Z1114⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6522,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3563,Z7850,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z342 7),Z5260,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1435 84),Z5835,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2596,(R Z6844 u28 28),Z2596,Z2596⟩,Z3808⟩,⟨⟨Z637,(R Z5375 u106 106),Z637,Z637⟩,⟨Z1821,Z6054,Z1821,Z1821⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7039 u11 11),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4243⟩,⟨⟨Z869,(R Z5590 u32 32),Z869,Z869⟩,⟨(R u7 Z1993 7),Z6268,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,(R Z7491 u28 28),Z3317,Z3317⟩,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4643,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z950 84),(R Z5626 u32 32),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z2055 40),Z6358,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3375,(R Z7610 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5015 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),Z5735,(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨Z2401,Z6604,Z2401,Z2401⟩,Z3689⟩,⟨⟨(R u65 Z428 65),Z5296,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1695 65),Z5910,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R Z6891 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3868⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5406,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1859,Z6120,Z1859,Z1859⟩,⟨(R u57 Z2946 57),(R Z7150 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4695 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5647 u32 32) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2161 u46 46),Z6422,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3455,(R (R Z7746 u28 28) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z297,(R Z5047 u117 117),Z297,Z297⟩,⟨Z1228,(R Z5768 u106 106),Z1228,Z1228⟩,⟨(R u40 Z2463 40),(R Z6668 u116 116),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3733⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z5340 u32 32),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1741,Z5980,Z1741,Z1741⟩,⟨(R Z2689 u20 20),Z6925,(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z3959 u117 117)⟩,⟨⟨Z788,(R Z5524 u29 29),Z788,Z788⟩,⟨Z1902,(R Z6172 u11 11),Z1902,Z1902⟩,⟨(R u121 Z2962 121),(R Z7244 u11 11),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4412 u29 29)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4933 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,Z5682,Z1079,Z1079⟩,⟨Z2253,Z6484,Z2253,Z2253⟩,⟨Z3521,(R Z7813 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5231 u29 29) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5819 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2525 57),(R Z6756 u11 11),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3784⟩,⟨⟨Z599,(R Z5359 u117 117),Z599,Z599⟩,⟨Z1792,(R Z6022 u116 116),Z1792,Z1792⟩,⟨Z2825,Z6981,Z2825,Z2825⟩,Z4115⟩,⟨⟨(R u1 Z830 1),(R Z5564 u29 29),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6218 u11 11),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R Z7292 u11 11) u116 116),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,(R Z4463 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4972 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5703 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2308,Z6530,Z2308,Z2308⟩,Z3569⟩,⟨⟨(R u71 Z362 71),(R Z5264 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5841,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2610 u116 116),Z6859,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3829⟩,⟨⟨Z647,(R Z5379 u106 106),Z647,Z647⟩,⟨(R u40 Z1825 40),Z6070,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7051 u11 11) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4262 u32 32)⟩,⟨⟨(R Z885 u20 20),(R Z5596 u32 32),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2016 71),(R Z6288 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3323,(R Z7510 u116 116),Z3323,Z3323⟩,(R Z4561 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4659 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z999 84),(R Z5630 u32 32),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2089 57),Z6374,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,(R Z7648 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z268,(R Z5019 u106 106),Z268,Z268⟩,⟨(R u84 Z1213 84),Z5740,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6622 u116 116),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3707⟩,⟨⟨Z440,Z5305,Z440,Z440⟩,⟨(R u65 Z1703 65),Z5954,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),Z6897,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3876⟩,⟨⟨(R u71 Z733 71),(R Z5412 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6138,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2950 121),(R (R Z7192 u11 11) u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4371 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4703,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1047 u23 23) u29 29),Z5655,(R (R Z1047 u23 23) u29 29),(R (R Z1047 u23 23) u29 29)⟩,⟨(R (R u43 Z2210 43) u59 59),Z6440,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3471,(R Z7753 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),Z5054,(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R u57 Z1245 57),(R Z5772 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6702 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3739⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5345 u32 32),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1754,Z5988,Z1754,Z1754⟩,⟨Z2738,Z6947,Z2738,Z2738⟩,(R Z4068 u29 29)⟩,⟨⟨Z800,(R Z5537 u29 29),Z800,Z800⟩,⟨(R Z1921 u117 117),(R Z6180 u11 11),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7254 u11 11) u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4426 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4941,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5688,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u12 Z2257 12),(R Z6494 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3533,Z7827,Z3533,Z3533⟩⟩,⟨⟨Z334,(R (R Z5243 u32 32) u117 117),Z334,Z334⟩,⟨(R Z1336 u94 94),(R Z5824 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2547 121),(R (R Z6762 u11 11) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3793⟩,⟨⟨(R (R Z623 u15 15) u29 29),Z5365,(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨(R Z1813 u107 107),(R Z6034 u11 11),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 Z2830 63),(R Z6997 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4207⟩,⟨⟨(R u65 Z847 65),(R Z5574 u29 29),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6232 u11 11),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7336,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4981 u32 32) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1128 u94 94),(R Z5711 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6544 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R u71 Z368 71),(R Z5270 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5850,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2620,(R Z6867 u116 116),Z2620,Z2620⟩,Z3837⟩,⟨⟨Z652,Z5392,Z652,Z652⟩,⟨(R u40 Z1829 40),Z6080,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u40 Z2888 40),Z7084,(R u40 Z2888 40),(R u40 Z2888 40)⟩,Z4271⟩,⟨⟨(R u84 Z894 84),(R Z5602 u32 32),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2022 71),Z6304,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,(R Z7544 u116 116),Z3333,Z3333⟩,(R Z4567 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R Z5635 u32 32),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2126 121),Z6392,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7682,Z3390,Z3390⟩⟩,⟨⟨Z289,Z5036,Z289,Z289⟩,⟨(R u84 Z1220 84),(R Z5748 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6644,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3713⟩,⟨⟨(R u12 Z452 12),(R Z5329 u29 29),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1723,(R Z5962 u11 11),Z1723,Z1723⟩,⟨Z2669,(R Z6903 u11 11),Z2669,Z2669⟩,Z3880⟩,⟨⟨(R u71 Z746 71),(R (R Z5510 u29 29) u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1885,Z6154,Z1885,Z1885⟩,⟨(R u121 Z2954 121),(R Z7203 u11 11),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4392 u29 29)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1060,Z5661,Z1060,Z1060⟩,⟨(R u43 Z2243 43),Z6448,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3491,(R Z7765 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z321 71),Z5202,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z5777 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6710 u116 116),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3762⟩,⟨⟨(R u12 Z557 12),(R Z5349 u32 32),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1761,Z6002,Z1761,Z1761⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4084 u106 106)⟩,⟨⟨(R Z807 u76 76),(R (R Z5545 u29 29) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u40 Z1925 40),(R Z6190 u11 11),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7270 u11 11) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4446 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4946,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5693,Z1105,Z1105⟩,⟨Z2285,Z6508,Z2285,Z2285⟩,⟨Z3547,(R Z7832 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5250,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u31 (R u27 Z1352 27) 31),Z5829,(R u31 (R u27 Z1352 27) 31),(R u31 (R u27 Z1352 27) 31)⟩,⟨Z2576,(R Z6808 u28 28),Z2576,Z2576⟩,Z3801⟩,⟨⟨Z629,(R Z5369 u117 117),Z629,Z629⟩,⟨(R Z1817 u107 107),Z6044,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2839 63),Z7016,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4227⟩,⟨⟨(R u65 Z854 65),(R (R Z5582 u29 29) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6248,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 Z3204 126),Z7399,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4526⟩⟩,⟨⟨⟨Z194,(R Z4988 u32 32),Z194,Z194⟩,⟨(R u71 Z1167 71),(R Z5715 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2332,(R Z6556 u28 28),Z2332,Z2332⟩,Z3645⟩,⟨⟨(R u1 Z404 1),(R Z5274 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1659,(R Z5857 u117 117),Z1659,Z1659⟩,⟨(R Z2634 u59 59),(R Z6881 u116 116),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3858⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5397,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1834,(R Z6096 u116 116),Z1834,Z1834⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7107,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,Z4283⟩,⟨⟨(R u84 Z903 84),(R (R Z5609 u32 32) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u40 Z2041 40),Z6328,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3351,(R Z7589 u28 28),Z3351,Z3351⟩,(R Z4579 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4631,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z915,(R (R Z5614 u32 32) u106 106),Z915,Z915⟩,⟨(R u40 Z2052 40),Z6352,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3359,(R (R Z7595 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5008 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z5730,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨(R Z2345 u110 110),(R Z6566 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3675⟩,⟨⟨(R u65 Z422 65),Z5289,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1689 65),(R Z5869 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,Z6888,Z2657,Z2657⟩,Z3863⟩,⟨⟨Z683,Z5403,Z683,Z683⟩,⟨Z1846,Z6114,Z1846,Z1846⟩,⟨(R u57 Z2935 57),(R Z7136 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5643 u32 32) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2157 u46 46),Z6408,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3445,Z7729,Z3445,Z3445⟩⟩,⟨⟨Z294,(R Z5043 u117 117),Z294,Z294⟩,⟨(R u84 Z1225 84),(R (R Z5764 u106 106) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6661,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3721⟩,⟨⟨Z483,(R (R Z5336 u29 29) u117 117),Z483,Z483⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨Z2678,(R Z6913 u11 11),Z2678,Z2678⟩,Z3885⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5517 u29 29) u32 32) u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1897,(R Z6164 u116 116),Z1897,Z1897⟩,⟨(R u121 Z2959 121),(R (R Z7225 u11 11) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4407 u29 29) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4930,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u117 117),(R Z5669 u106 106),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6466,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3506,Z7804,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z327 71),(R Z5223 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5786 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2516 57),Z6745,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3780⟩,⟨⟨(R (R u12 (R Z570 u11 11) 12) u28 28),Z5356,(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R u12 (R Z570 u11 11) 12) u28 28)⟩,⟨(R u43 Z1773 43),Z6016,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2816 126),Z6976,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4106 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5561 u29 29),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R Z6206 u11 11),Z1957,Z1957⟩,⟨Z3071,(R Z7287 u11 11),Z3071,Z3071⟩,(R Z4458 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4966 u29 29) u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,Z5699,Z1115,Z1115⟩,⟨(R (R Z2293 u76 76) u107 107),Z6524,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3564,(R Z7851 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z5261,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u84 Z1438 84),Z5838,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2605,(R (R Z6846 u28 28) u116 116),Z2605,Z2605⟩,Z3809⟩,⟨⟨Z641,(R Z5376 u106 106),Z641,Z641⟩,⟨Z1822,Z6056,Z1822,Z1822⟩,⟨(R Z2874 u117 117),(R Z7040 u11 11),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4246⟩,⟨⟨Z881,(R Z5591 u32 32),Z881,Z881⟩,⟨(R u7 Z1995 7),Z6270,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,Z7505,Z3318,Z3318⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R Z5627 u32 32),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 Z2056 40),(R Z6362 u28 28),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z3378,Z7629,Z3378,Z3378⟩⟩,⟨⟨Z247,(R Z5016 u106 106),Z247,Z247⟩,⟨(R (R Z1208 u20 20) u32 32),Z5736,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u43 Z2402 43),Z6608,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3690⟩,⟨⟨(R u65 Z430 65),Z5298,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1698 65),Z5926,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z6893,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3873⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5408 u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6126,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2947 57),(R Z7156 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4698,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5648 u32 32) u117 117),Z1023,Z1023⟩,⟨(R Z2162 u46 46),Z6424,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3456,(R Z7750 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z298,Z5048,Z298,Z298⟩,⟨Z1232,(R Z5769 u106 106),Z1232,Z1232⟩,⟨(R u40 Z2472 40),Z6672,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3735⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5341 u32 32),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1744,Z5982,Z1744,Z1744⟩,⟨(R Z2691 u20 20),Z6926,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4058⟩,⟨⟨Z794,(R (R Z5528 u29 29) u117 117),Z794,Z794⟩,⟨Z1908,(R Z6174 u11 11),Z1908,Z1908⟩,⟨(R u121 Z2963 121),(R (R Z7249 u11 11) u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4415 u29 29)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4935,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5683 u117 117),Z1082,Z1082⟩,⟨Z2254,(R Z6486 u116 116),Z2254,Z2254⟩,⟨Z3524,Z7814,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z331 71),(R Z5236 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1316,Z5820,Z1316,Z1316⟩,⟨(R u121 Z2535 121),(R Z6757 u11 11),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3786⟩,⟨⟨Z606,Z5360,Z606,Z606⟩,⟨Z1794,(R Z6024 u116 116),Z1794,Z1794⟩,⟨Z2826,Z6985,Z2826,Z2826⟩,Z4191⟩,⟨⟨(R u65 Z840 65),(R Z5566 u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6224 u11 11),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7308,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4973 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u94 94),Z5705,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2310,Z6532,Z2310,Z2310⟩,Z3570⟩,⟨⟨(R u71 Z363 71),Z5265,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5845,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2612 u116 116),Z6860,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3830⟩,⟨⟨Z649,(R Z5380 u106 106),Z649,Z649⟩,⟨Z1826,Z6072,Z1826,Z1826⟩,⟨Z2878,(R Z7072 u28 28),Z2878,Z2878⟩,Z4266⟩,⟨⟨(R Z887 u20 20),(R (R Z5598 u32 32) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2018 71),Z6292,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,Z7515,Z3326,Z3326⟩,(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1001 84),(R Z5632 u32 32),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6376,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3385,Z7661,Z3385,Z3385⟩⟩,⟨⟨Z269,Z5030,Z269,Z269⟩,⟨(R u84 Z1215 84),Z5741,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6628,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z3708⟩,⟨⟨(R u12 Z443 12),(R Z5308 u117 117),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u65 Z1704 65),Z5956,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,Z3877⟩,⟨⟨(R u71 Z736 71),(R Z5413 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R Z7198 u11 11),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4372 u29 29) u32 32)⟩⟩,⟨⟨⟨Z35,(R Z4710 u117 117),Z35,Z35⟩,⟨(R (R Z1049 u23 23) u29 29),Z5656,(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨(R (R u43 (R Z2212 u11 11) 43) u59 59),(R Z6442 u116 116),(R (R u43 (R Z2212 u11 11) 43) u59 59),(R (R u43 (R Z2212 u11 11) 43) u59 59)⟩,⟨Z3472,(R Z7755 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z318 71),Z5197,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1268 121),(R Z5774 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6704 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3756⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5346 u32 32),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1757,(R Z5990 u28 28),Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),Z6952,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4074⟩,⟨⟨Z804,(R (R Z5538 u29 29) u117 117),Z804,Z804⟩,⟨(R Z1922 u117 117),(R Z6182 u11 11),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z7255 u11 11) u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4429 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4942 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5689 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u12 Z2258 12),(R Z6496 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3534,(R Z7828 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z335 7),(R Z5245 u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1337 u94 94),Z5825,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2548 121),Z6767,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3795⟩,⟨⟨(R (R Z625 u15 15) u29 29),Z5366,(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨Z1814,(R Z6036 u11 11),Z1814,Z1814⟩,⟨(R u63 Z2833 63),Z7010,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4210⟩,⟨⟨(R u65 Z849 65),(R (R Z5577 u29 29) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z6236,Z1977,Z1977⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7337,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4499 u117 117)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4983 u32 32),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1158 71),(R Z5712 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6546 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3632⟩,⟨⟨(R Z386 u104 104),(R Z5271 u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5853 u117 117),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2623,(R Z6872 u116 116),Z2623,Z2623⟩,Z3839⟩,⟨⟨Z653,(R Z5393 u117 117),Z653,Z653⟩,⟨(R u40 Z1830 40),Z6090,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u40 Z2897 40),Z7088,(R u40 Z2897 40),(R u40 Z2897 40)⟩,(R Z4274 u106 106)⟩,⟨⟨Z899,(R Z5603 u32 32),Z899,Z899⟩,⟨(R u71 Z2023 71),Z6308,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,(R Z7550 u116 116),Z3335,Z3335⟩,(R Z4571 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),(R Z5636 u32 32),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2128 121),(R Z6394 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3433,(R Z7693 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z290,Z5037,Z290,Z290⟩,⟨(R u84 Z1221 84),Z5750,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2449 u107 107),(R Z6646 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3715⟩,⟨⟨(R u12 Z453 12),(R (R Z5330 u29 29) u106 106),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1724,(R Z5964 u11 11),Z1724,Z1724⟩,⟨Z2671,(R Z6905 u11 11),Z2671,Z2671⟩,Z3881⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5511 u29 29) u32 32) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1888,Z6156,Z1888,Z1888⟩,⟨(R u121 Z2955 121),(R Z7204 u11 11),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4396 u29 29)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4723,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R Z5664 u106 106),Z1070,Z1070⟩,⟨(R u43 Z2244 43),Z6450,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3498,(R (R Z7768 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z322 71),Z5203,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z5780 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,(R Z6712 u116 116),Z2507,Z2507⟩,Z3763⟩,⟨⟨(R u12 Z559 12),(R Z5350 u32 32),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1762 u106 106),Z6004,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2809 126),Z6965,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4091⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5547 u29 29) u106 106) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u40 Z1928 40),(R Z6192 u11 11),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7274 u11 11),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4447 u32 32)⟩⟩,⟨⟨⟨Z87,Z4947,Z87,Z87⟩,⟨Z1108,(R Z5694 u117 117),Z1108,Z1108⟩,⟨(R (R Z2289 u106 106) u107 107),Z6510,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3548,Z7837,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z339 7),(R Z5254 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z5830,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩,⟨(R Z2581 u54 54),Z6823,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3803⟩,⟨⟨Z631,Z5370,Z631,Z631⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨Z2857,Z7024,Z2857,Z2857⟩,Z4231⟩,⟨⟨(R u65 Z856 65),(R Z5584 u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6252,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7413 u28 28),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4999,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z5725,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2334,(R Z6558 u28 28),Z2334,Z2334⟩,Z3649⟩,⟨⟨(R u1 Z405 1),(R Z5275 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1663 1),(R Z5858 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,(R Z6884 u11 11),Z2651,Z2651⟩,Z3859⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5398,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u40 Z1835 40),Z6100,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7112,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4286⟩,⟨⟨(R u84 Z904 84),(R (R Z5610 u32 32) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u40 Z2042 40),Z6340,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩,(R Z4582 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30708 ok30708)
